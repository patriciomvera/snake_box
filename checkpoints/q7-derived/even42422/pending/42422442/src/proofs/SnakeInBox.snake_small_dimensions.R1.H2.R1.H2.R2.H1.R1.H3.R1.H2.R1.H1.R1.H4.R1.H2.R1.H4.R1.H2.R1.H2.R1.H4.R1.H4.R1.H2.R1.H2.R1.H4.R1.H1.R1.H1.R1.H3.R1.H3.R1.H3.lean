import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s41981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099734106302) (lf 1130512371275055172) (lf 57349)) (node (lf 126456052433064) (lf 16913031292) (lf 126456052433064) (lf 126456052433064)) (node (lf 12027736550504384708614) (lf 116559507521576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 827459) (lf 8855337969871575646252) (lf 827459) (lf 827459))) (node (node (lf 9740205152082650513412) (lf 3408159) (lf 1130537662861443182) (lf 9740205152082650513412)) (node (lf 4362461225) (lf 918841538044854318) (lf 4362461225) (lf 4362461225)) (node (lf 1663175) (lf 117661166649416) (lf 1663175) (lf 1663175)) (node (lf 108807751488355205487591464) (lf 1080969471739166784) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 9076861016248450646038) (lf 6420178585566483398790)) (node (lf 65424633258007) (lf 100065222246416) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 1080959575597105180) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058031) (lf 140747891343368) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253979) (lf 9663963152) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 810727105817378832) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 7895990182247599030312) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 1130522263658627092) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1597575) (lf 1157564759124213952) (lf 140754334285892) (lf 1597575)) (node (lf 11342749833) (lf 13087211548) (lf 11342749833) (lf 11342749833)) (node (lf 12101532535098123534404) (lf 131952938975276) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1876069) (lf 1135001672419835948) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3391797) (lf 1153002877594271752) (lf 2885804043)) (node (lf 11215908652483279650832) (lf 1144021520621748288) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1974477) (lf 138552693194836) (lf 1974477) (lf 1974477)) (node (lf 16040960235) (lf 963882478497087564) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187977) (lf 3342691) (lf 9003083065844430651448) (lf 1187977)) (node (lf 135801968418967) (lf 954842291477118992) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 954875276826345500) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194665) (lf 972862741059141644) (lf 7584194665) (lf 7584194665))) (node (node (lf 14966579343) (lf 918841536031588368) (lf 14966579343) (lf 14966579343)) (node (lf 17114341567) (lf 954842293893496848) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 8265042157312772997160) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365750) (lf 1130512368188047382) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 1044953871208480856) (lf 9463472261)) (node (lf 11745452171) (lf 1134993975838007326) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 100067638165556) (lf 14564270217) (lf 14564270217)) (node (lf 15906676933) (lf 7379517383576880857140) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3506497) (lf 7969633027961332547596) (lf 95117487743109)) (node (lf 1482805) (lf 1144026463994478659) (lf 1482805) (lf 1482805)) (node (lf 16175079569) (lf 139654889193596) (lf 16175079569) (lf 16175079569)) (node (lf 139104127639757) (lf 1135039055815180400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 3285391) (lf 1153049062452035672) (lf 46732801187861)) (node (lf 101717107974313) (lf 7084306408210998558736) (lf 101717107974313) (lf 101717107974313)) (node (lf 8191327264458147414166) (lf 139646433427484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 738675560569667598) (lf 16577896691) (lf 16577896691))) (node (node (lf 29140078370853) (lf 11543273516) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 12885426204) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 9371909852132142661672) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466164280) (lf 1130512369127571492) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 1130537662458789992) (lf 4764852231)) (node (lf 129753983303820) (lf 783720897659125804) (lf 129753983303820) (lf 129753983303820)) (node (lf 59928551710733) (lf 123157516910646) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908967) (lf 1008905280631341108) (lf 1908967) (lf 1908967))) (node (node (lf 9961448974183116652550) (lf 3457353) (lf 1153052355886694412) (lf 9961448974183116652550)) (node (lf 134702591025331) (lf 1135039055815114819) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135158293) (lf 1080956277062172700) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298226494919463764140) (lf 882790748243132424) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044238822162438) (lf 3375485) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564827) (lf 9297933711458680799248) (lf 1564827) (lf 1564827)) (node (lf 103972048137830297584173128) (lf 6715389554328785485864) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 139104664576213) (lf 1098963530759962638) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 810742502202318980) (lf 13690830883) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111478853765) (lf 109961766567966) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 783720901215895596) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224653533) (lf 1130511270958104632) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 155655) (lf 141304359002353) (lf 1130531062973005892) (lf 155655)) (node (lf 1384489) (lf 86865915133980) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 11275272232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 8265060173910305767468) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3195173) (lf 140754334629998) (lf 92918464454789)) (node (lf 7583834159) (lf 1135014320159031342) (lf 7583834159) (lf 7583834159)) (node (lf 1958087) (lf 139651399532616) (lf 1958087) (lf 1958087)) (node (lf 132506789388457) (lf 8855392028460266979400) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973577) (lf 3318163) (lf 1153030367264423972) (lf 1140973577)) (node (lf 11437512781245968695318) (lf 116557896908816) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134705007206549) (lf 864791188308672540) (lf 134705007206549) (lf 134705007206549)) (node (lf 17114718443) (lf 698139315498287116) (lf 17114718443) (lf 17114718443))) (node (node (lf 10478164980977407000588) (lf 107212047613968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 7822239221555506102288) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 7527082322370501181480) (lf 1827027) (lf 1827027)) (node (lf 69826975162423) (lf 1130533258775068692) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 873778601320824964) (lf 3162371) (lf 1130531063107223622) (lf 873778601320824964)) (node (lf 15637749897) (lf 139651063988252) (lf 15637749897) (lf 15637749897)) (node (lf 14564270279) (lf 98967723868206) (lf 14564270279) (lf 14564270279)) (node (lf 7047258149) (lf 7527082325669036064814) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3424567) (lf 7305793433487435923464) (lf 1155085)) (node (lf 11216124835161132302352) (lf 1080973874818842696) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1646737) (lf 14362280022) (lf 1646737) (lf 1646737)) (node (lf 9224444023324234301610) (lf 9298122900026426048596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3260777) (lf 1153030369411907652) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1134986279256293392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1135019264605519900) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194349) (lf 1130531059214909452) (lf 16175194349) (lf 16175194349))) (node (node (lf 15101075615) (lf 1080971122617221136) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 9298167898639304491024) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 9371846801737359360040) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 1062934734277804054) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 1071975468972752984) (lf 10000375941)) (node (lf 1417261) (lf 878296496611885096) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 116560312827956) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 7822320306140008218676) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3195205) (lf 1153022669072302092) (lf 774698310208405636)) (node (lf 64324987412501) (lf 116556286296131) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933395) (lf 918821190502694940) (lf 5704933395) (lf 5704933395)) (node (lf 132507057823917) (lf 698134917183275016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 98966046916740) (lf 3195253) (lf 1153052360986968152) (lf 98966046916740)) (node (lf 101717040857256) (lf 756683910288834576) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076798001593970114710) (lf 7379454321087469649950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 882790748645785614) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274414891845003001860) (lf 13087653934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 14362001436) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 9371954888128416448552) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 1130531060825522212) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1122439) (lf 3195157) (lf 140754334580840) (lf 1122439)) (node (lf 3154468879) (lf 918828887084204067) (lf 3154468879) (lf 3154468879)) (node (lf 12249124496039062568972) (lf 139650191573046) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781959) (lf 1144013269855305780) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3440973) (lf 1153040261392826382) (lf 9731956875)) (node (lf 134702591025317) (lf 138546787582019) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 783720896249823260) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574767) (lf 972862740790706184) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145171) (lf 3473789) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 7084333429808762830864) (lf 2056371) (lf 2056371)) (node (lf 119311441764553) (lf 7822194198753371848744) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461493) (lf 140747891392526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049348) (lf 14228676692) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 123155906297886) (lf 125908377182341) (lf 125908377182341)) (node (lf 193520556802136) (lf 7527082324569524437036) (lf 193520556802136) (lf 193520556802136)) (node (lf 1153060609606910172) (lf 1044936279022436408) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 286731) (lf 141304358904001) (lf 1130534361507938372) (lf 286731)) (node (lf 31338833158153) (lf 107214061027356) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 98967589650476) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 8855392013067104190508) (lf 1876163) (lf 1876163))) (node (node (lf 756683911430455428) (lf 3326245) (lf 140753998405750) (lf 756683911430455428)) (node (lf 7583670313) (lf 878307492667850806) (lf 7583670313) (lf 7583670313)) (node (lf 1958031) (lf 131955086458956) (lf 1958031) (lf 1958031)) (node (lf 1080992019110461608) (lf 1008916275747618888) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956877) (lf 3473761) (lf 8560181064089500958776) (lf 9731956877)) (node (lf 135802102669491) (lf 9664659472) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 1135007169977434140) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452463) (lf 738675560435449868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 774698305241579536) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 7379562399781945344016) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 9297969753449839362088) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1130538756333289492) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 1130534361642156102) (lf 2483101701)) (node (lf 128105521160329) (lf 900806791725080606) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 112161863598126) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852564549) (lf 7896107279136445759534) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957888517) (lf 3391803) (lf 7969885227341442498568) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 1144024264971190339) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101173961) (lf 15033368672) (lf 15101173961) (lf 15101173961)) (node (lf 68727060930637) (lf 1144030862041350228) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3178861) (lf 1153049061109858372) (lf 14161207443)) (node (lf 35737953558569) (lf 7379409277394614468624) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 1144030862041055260) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 1098963530625744908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15033958558) (lf 1143993478645571600) (lf 15033958558) (lf 15033958558)) (node (lf 4362592313) (lf 1143993478646005776) (lf 4362592313) (lf 4362592313)) (node (lf 8389369885) (lf 8265096200508301541416) (lf 8389369885) (lf 8389369885)) (node (lf 66528440295513) (lf 1107970730551590934) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 140751985139800) (lf 13221666949)) (node (lf 59926403915789) (lf 918841537642201128) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 12080578612) (lf 1679563) (lf 1679563)) (node (lf 7986815079) (lf 9371846808334429126708) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 3342661) (lf 8560181039900245147660) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1080981571400237142) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 1144001175226662940) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 698139315229851656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087049461892) (lf 3252619) (lf 9076861061328427384936) (lf 954862087049461892)) (node (lf 1007677) (lf 7084324422609508073488) (lf 1007677) (lf 1007677)) (node (lf 66526426882133) (lf 9297933719155262193694) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159669) (lf 972862741193359374) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 125905692598437) (lf 12214362166) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 16912449564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827031) (lf 9372080988917983051816) (lf 1827031) (lf 1827031)) (node (lf 2089211) (lf 1130534359360454692) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1237127) (lf 3277079) (lf 1130537662727225452) (lf 1237127)) (node (lf 131403384971407) (lf 1008913530458210348) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906480331) (lf 117660629778496) (lf 15906480331) (lf 15906480331)) (node (lf 66528037642313) (lf 8855337975369133785142) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745239183) (lf 3342675) (lf 1153030366190682132) (lf 11745239183)) (node (lf 1098979476296319140) (lf 1144052852273938499) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134704738771155) (lf 918828887084204060) (lf 134704738771155) (lf 134704738771155)) (node (lf 13503521126143666995246) (lf 1062934733338279944) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 819742003734659206) (lf 3383707) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 8855220860888101011472) (lf 4362575925) (lf 4362575925)) (node (lf 123159866671304) (lf 774711502937882664) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980596) (lf 1130493676355878932) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282306695) (lf 15033172035) (lf 12282306695) (lf 12282306695)) (node (lf 8412670170696942895236) (lf 139648580960286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248821469) (lf 9297969755648862617644) (lf 17248821469) (lf 17248821469)) (node (lf 14093884496544902529086) (lf 1071957876786708536) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204357) (lf 141304224555201) (lf 1130538759554515012) (lf 1204357)) (node (lf 7046897705) (lf 116561319460892) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745221) (lf 112161729380396) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 9298122878036193493036) (lf 1990891) (lf 1990891))) (node (node (lf 900812294115631238) (lf 3244337) (lf 1152998479547695112) (lf 900812294115631238)) (node (lf 4362412049) (lf 954868679756505152) (lf 4362412049) (lf 4362412049)) (node (lf 16040648847) (lf 117661971955796) (lf 16040648847) (lf 16040648847)) (node (lf 1080992018976014504) (lf 1144024264971583560) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1187983) (lf 3162467) (lf 9076770962947600744504) (lf 1187983)) (node (lf 16577405111) (lf 783705503086903312) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 1080973869248479260) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 882790748511567884) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399822) (lf 864770297789153296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 7822338300747308433424) (lf 8523341855) (lf 8523341855)) (node (lf 1663131) (lf 9297978760649094119464) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 1130504671606538262) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1130538759688732742) (lf 4630618117)) (node (lf 7181033515) (lf 954870333990141982) (lf 7181033515) (lf 7181033515)) (node (lf 13490495625) (lf 131953073193006) (lf 13490495625) (lf 13490495625)) (node (lf 16443580645) (lf 8855401021365870575662) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 1153040260990173192) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1080976073842098252) (lf 12282388627) (lf 12282388627)) (node (lf 16174915729) (lf 138554572243056) (lf 16174915729) (lf 16174915729)) (node (lf 68726792233005) (lf 1135024762164019286) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465171) (lf 3342701) (lf 1153040265150922822) (lf 29139004465171)) (node (lf 66524279119913) (lf 9371657637358869921808) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116164759) (lf 1080987063388209180) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153054011731837160) (lf 140746884603916) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 303139) (lf 10603749406) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 11543085084) (lf 17248559289) (lf 17248559289)) (node (lf 16980353237) (lf 8265105207707556298792) (lf 16980353237) (lf 16980353237)) (node (lf 66528306077753) (lf 1130504672546062372) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 1130533264412213352) (lf 1006706695)) (node (lf 130303739125901) (lf 107213658980392) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 109963377180726) (lf 1663115) (lf 1663115)) (node (lf 7986798663) (lf 8855401024664405458996) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 3260743) (lf 1153040261258608652) (lf 25840603750411)) (node (lf 93091568025198314593337364) (lf 1080987068958376032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929188018558074372242) (lf 918826688060915740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167116) (lf 738675560167014408) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47830836371475) (lf 3449251) (lf 1153056760375722092) (lf 47830836371475)) (node (lf 417835) (lf 7895981161854204739600) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 9372026940224896368670) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306044981) (lf 1062934733740933134) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 95668115193886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 7527055302971760164908) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675216444) (lf 1130538757407031332) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 40134926016521) (lf 3473693) (lf 1130538762238869612) (lf 40134926016521)) (node (lf 3154485289) (lf 1144021519279570988) (lf 3154485289) (lf 3154485289)) (node (lf 15906480269) (lf 138551351017536) (lf 15906480269) (lf 15906480269)) (node (lf 108807751488355205487820872) (lf 9371909859828724056118) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 96217938911367) (lf 3424599) (lf 9076861015148939018260) (lf 96217938911367)) (node (lf 1499191) (lf 92368640737296) (lf 1499191) (lf 1499191)) (node (lf 121510599237829) (lf 94566053412892) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194347) (lf 1098963530357309448) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851398) (lf 3539327) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 6715425569931664982032) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 7084333443002902364200) (lf 778315) (lf 778315)) (node (lf 1135041811574325428) (lf 1130511268542185492) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15503646895) (lf 983107) (lf 15503646895) (lf 15503646895)) (node (lf 12027736550504451858498) (lf 100066832859176) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2105569) (lf 9297978762848117375020) (lf 2105569) (lf 2105569)) (node (lf 141304358953199) (lf 1107986673805738040) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 90117) (lf 9445881521099733975230) (lf 972885282054144068) (lf 90117)) (node (lf 126455515512966) (lf 17046683683) (lf 126455515512966) (lf 126455515512966)) (node (lf 14430052551) (lf 117659019165736) (lf 14430052551) (lf 14430052551)) (node (lf 876647) (lf 900814491527741484) (lf 876647) (lf 876647))) (node (node (lf 9740205152083120300038) (lf 3440927) (lf 1108016360619688046) (lf 9740205152083120300038)) (node (lf 3154452497) (lf 1080959575597105187) (lf 3154452497) (lf 3154452497)) (node (lf 1958091) (lf 131954818023496) (lf 1958091) (lf 1958091)) (node (lf 108807751488355205353373736) (lf 8855355999663247949896) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187857) (lf 3391835) (lf 1153056754604359702) (lf 1187857)) (node (lf 11437260579666835947542) (lf 105562780467216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 134704738771093) (lf 900818886352863260) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114734831) (lf 140754333794312) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302683) (lf 9664225296) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 9297969740255699828752) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 8855220874082240544808) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 1044920335634071572) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1204363) (lf 9482770506746634698944) (lf 972886381565771846) (lf 1204363)) (node (lf 15637749925) (lf 138546787147804) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 11543707692) (lf 13490512069) (lf 13490512069)) (node (lf 7315726437) (lf 1144008871808794668) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3424565) (lf 1153011673687425032) (lf 9597722763)) (node (lf 11216124835161132335144) (lf 918844288233209928) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1679505) (lf 139652204838996) (lf 1679505) (lf 1679505)) (node (lf 15906726091) (lf 9371909871923351961676) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3178857) (lf 9076897063737167347768) (lf 1543675923)) (node (lf 12819292311) (lf 1008885487810871312) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038939215151174) (lf 963882476215304220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662171752) (lf 972854493581082636) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 8191210140077751713934) (lf 954870333050617872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 9298113855443775946768) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 8855337967672552390696) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280234678) (lf 1130522263792844822) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 1130531064315183192) (lf 10000343173)) (node (lf 15772016811) (lf 1135014319085289502) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 105565196386356) (lf 15638012041) (lf 15638012041)) (node (lf 15906676901) (lf 7896026217641687826484) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3522881) (lf 1152999579327774732) (lf 112709673787525)) (node (lf 31339638579237) (lf 1144026468625399884) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069563076752) (lf 756691601501437980) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 139104127639725) (lf 9372081028500401651824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10182981059645083369476) (lf 3309935) (lf 9003074076237361938520) (lf 10182981059645083369476)) (node (lf 106115288719529) (lf 7379454313390888255504) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061571222) (lf 1144052852273938460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662547) (lf 1130493675953225742) (lf 16443662547) (lf 16443662547))) (node (node (lf 88253503491431971867082756) (lf 13087637548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 13422362652) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 8855446054063609479208) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466033208) (lf 972867689868099620) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4764917767) (lf 3326223) (lf 1108013062084804712) (lf 4764917767)) (node (lf 1062944631225090188) (lf 878297596391964716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 131953610063926) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 9298167918430513791028) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448981879765196810) (lf 3162443) (lf 1153056753933271052) (lf 9961448981879765196810)) (node (lf 99517816152213) (lf 1135039060579942512) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 92367030124572) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007367613317292) (lf 1130511267736879112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056383) (lf 9371720687753653223440) (lf 2056383) (lf 2056383)) (node (lf 12691900403601495457864) (lf 7084324435803647606824) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664576181) (lf 1130537656418992142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682631073957) (lf 13690830915) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907571875973) (lf 112160789856286) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457348696) (lf 9297942734051098345516) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527069) (lf 891813891691561016) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286727) (lf 141304359002337) (lf 1062957274601717828) (lf 286727)) (node (lf 3825541157) (lf 107212987154460) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 138549740404776) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 8855355984270085161004) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3227941) (lf 1130538762775740532) (lf 110510650499205)) (node (lf 7583686673) (lf 918841538447507508) (lf 7583686673) (lf 7583686673)) (node (lf 1630351) (lf 116561923440716) (lf 1630351) (lf 1630351)) (node (lf 128108474212521) (lf 954873080219074632) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957193) (lf 3375457) (lf 1153040262869221412) (lf 1140957193)) (node (lf 11437512784544570728470) (lf 117657408552976) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134704470204565) (lf 918834384642424860) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485231) (lf 1130484879725854732) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10478164998020038606868) (lf 711647910458277904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 819734305072136208) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 7822230227550390878248) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 1071941933398343700) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1062958374113345606) (lf 1089541)) (node (lf 101716168319113) (lf 878296495940796446) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012103) (lf 100067235512366) (lf 15638012103) (lf 15638012103)) (node (lf 7852630117) (lf 7822230230848925761582) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3211577) (lf 7969876220142187741192) (lf 24740957921293)) (node (lf 11216124835160998084624) (lf 109964249989192) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1974497) (lf 138552827412566) (lf 1974497) (lf 1974497)) (node (lf 1941613) (lf 9371909876321398472788) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3309929) (lf 8560262135479863541828) (lf 12013707411)) (node (lf 1515577) (lf 1143993478645252112) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1144026463994478620) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 1062934733606715404) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15101075601) (lf 107212048367632) (lf 15101075601) (lf 15101075601)) (node (lf 17114325167) (lf 1080943083460100112) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 8855355982071061905448) (lf 6241820701) (lf 6241820701)) (node (lf 66528440393833) (lf 1130533258909286422) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 1130534362850115672) (lf 11074117765)) (node (lf 3020201997) (lf 819747494782369827) (lf 3020201997) (lf 3020201997)) (node (lf 7181279307) (lf 117659824472116) (lf 7181279307) (lf 7181279307)) (node (lf 9003074085041038983332) (lf 7896107282434980642868) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918813498284261508) (lf 3227973) (lf 7969876222341210996748) (lf 918813498284261508)) (node (lf 33538930286629) (lf 116561319755860) (lf 33538930286629) (lf 33538930286629)) (node (lf 102158438002440724053245970) (lf 954849988058529820) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091597) (lf 1130480481410842632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 116558232961156) (lf 3277173) (lf 9076897081329353392216) (lf 116558232961156)) (node (lf 105565532897448) (lf 9371702673355143708688) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777753) (lf 756691606870229022) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 1130511268139532302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88255274414894044026257412) (lf 12080144436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 15033171996) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 1080956277599633448) (lf 8523603999) (lf 8523603999)) (node (lf 1040507) (lf 1062939682415673380) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 1071986464089030764) (lf 13355786375)) (node (lf 7449468971) (lf 918828887084392492) (lf 7449468971) (lf 7449468971)) (node (lf 12249124504285601153036) (lf 109964048269376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023655) (lf 9372080995515052818484) (lf 2023655) (lf 2023655))) (node (node (lf 96216999387271) (lf 3457357) (lf 9076861011850404134926) (lf 96216999387271)) (node (lf 134702591025301) (lf 138551552344184) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 810742494416699420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 1130522262853320712) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488007) (lf 3506557) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 7379481334988652527632) (lf 1400987) (lf 1400987)) (node (lf 1008925627905638600) (lf 7895981175048344272936) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664330421) (lf 140754333843470) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282355881) (lf 14362001443) (lf 12282355881) (lf 12282355881)) (node (lf 8412670172896167502018) (lf 131951999451166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 7822230229749414133804) (lf 1843423) (lf 1843423)) (node (lf 1139548161054703836) (lf 1130531062167699512) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 1098986071620747332) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 109964249595932) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 100067101294636) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925351) (lf 9298113870836938735660) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3391789) (lf 140754334695542) (lf 900799099506311300)) (node (lf 4362444817) (lf 1135014320695902262) (lf 4362444817) (lf 4362444817)) (node (lf 16040681671) (lf 13691191372) (lf 16040681671) (lf 16040681671)) (node (lf 8855486620552901755048) (lf 1080973869785677896) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3490145) (lf 1153030368606601272) (lf 9731956877)) (node (lf 12819308727) (lf 138548129792016) (lf 12819308727) (lf 12819308727)) (node (lf 9002984002601856041108) (lf 1144014369366392860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16040911023) (lf 1130493675819008012) (lf 16040911023) (lf 16040911023))) (node (node (lf 10551816850382935736334) (lf 878296495001272336) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341879) (lf 7822284257551779889168) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 9371756729744811786280) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 140754333892628) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3260675) (lf 1098987171132375110) (lf 4630585349)) (node (lf 1044936279962452104) (lf 900827138461597726) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 116559910174766) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 8855337970971087274030) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932933) (lf 3440955) (lf 8560181037701221892104) (lf 42333143932933)) (node (lf 12282405043) (lf 1144024269602144328) (lf 12282405043) (lf 12282405043)) (node (lf 16174915785) (lf 138553498501216) (lf 16174915785) (lf 16174915785)) (node (lf 68727060930605) (lf 9372081013107238862932) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161436819) (lf 3195245) (lf 9076861041537218084932) (lf 14161436819)) (node (lf 66524816023607) (lf 7822131135164449013776) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 1080981565829988380) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 1130537656284774412) (lf 16175177961) (lf 16175177961))) (node (node (lf 123158188507280) (lf 1144021517400522768) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 9372080975723843518480) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305045) (lf 8855392010868080934952) (lf 15101305045) (lf 15101305045)) (node (lf 66528440295481) (lf 1130538756467507222) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 140751984877656) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 1008913530189774888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 138550545711156) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 8265060178308352278580) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891648401540) (lf 3162439) (lf 1153030365653811212) (lf 918828891648401540)) (node (lf 64324987297813) (lf 117655797940291) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 774711497837576220) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 1130484879457419272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116560313360516) (lf 3277175) (lf 9076870070726705397868) (lf 116560313360516)) (node (lf 516147) (lf 7379472327789397770256) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 9371765731446508404766) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 1130522263255973902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99517145063557) (lf 13087719478) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926090784102505085681668) (lf 17046683676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587351) (lf 6641611587432091074604) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 1098968479434702884) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3375389) (lf 1108015258624950299) (lf 13355901063)) (node (lf 16040583343) (lf 1080971124496269356) (lf 16040583343) (lf 16040583343)) (node (lf 14832738501) (lf 123158187999296) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642281) (lf 900819989085880374) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911371) (lf 3391829) (lf 9002983966861419020308) (lf 96217938911371)) (node (lf 1098979476296319124) (lf 1144052856904466556) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307530389) (lf 954857684640038940) (lf 119311307530389) (lf 119311307530389)) (node (lf 13503584177088541573166) (lf 1130533257969762312) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 963857191810515078) (lf 3408255) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 783705508053106704) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 9297933724652820332584) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 828747553519894548) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 15503646889) (lf 15033983072) (lf 15503646889) (lf 15503646889)) (node (lf 8412670172895966150788) (lf 94569274638376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821465) (lf 9371756731943835041836) (lf 17248821465) (lf 17248821465)) (node (lf 14093884496544902398014) (lf 1130534360702631992) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 141303419248833) (lf 140750642249755) (lf 1597573)) (node (lf 7046766601) (lf 123158389325852) (lf 7046766601) (lf 7046766601)) (node (lf 48933166948361) (lf 116559775957036) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 8855446056262632734764) (lf 1925315) (lf 1925315))) (node (node (lf 900812294115631236) (lf 3309873) (lf 7969633025762309292040) (lf 900812294115631236)) (node (lf 7583834153) (lf 963875879145463872) (lf 7583834153) (lf 7583834153)) (node (lf 1071978770662473870) (lf 123159530176596) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449976939) (lf 7896161338824648720460) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940489) (lf 3195235) (lf 8707908139066776682552) (lf 9731940489)) (node (lf 135802102669463) (lf 819734300642738192) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 109959216431132) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 1130511268005314572) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546511) (lf 900799095143424016) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 8855355968876922372112) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 9371765736944066543656) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 882790749182656534) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 140750777180230) (lf 2483200005)) (node (lf 11745468587) (lf 1080950779504255006) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 11677925422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 9371909855430677545006) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3375425) (lf 8707908112678497615880) (lf 95117487743115)) (node (lf 16308953267) (lf 112163273244748) (lf 16308953267) (lf 16308953267)) (node (lf 16175079625) (lf 139654083887216) (lf 16175079625) (lf 16175079625)) (node (lf 110016382146554406048989228) (lf 1144031961552978006) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190509587) (lf 3162479) (lf 1153049061244076102) (lf 46731190509587)) (node (lf 94300641436780481776877608) (lf 6346436645261274316816) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 122609976533143) (lf 123153356161052) (lf 122609976533143) (lf 122609976533143)) (node (lf 1990771) (lf 140754333827084) (lf 1990771) (lf 1990771))) (node (node (lf 352291) (lf 13087522846) (lf 352291) (lf 352291)) (node (lf 140750441922744) (lf 11677319196) (lf 140750441922744) (lf 140750441922744)) (node (lf 16980353229) (lf 8855401018067335692328) (lf 16980353229) (lf 16980353229)) (node (lf 66528305946681) (lf 882795697320525860) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 1071984265065775208) (lf 1543577607)) (node (lf 130303739076749) (lf 1135014319756378152) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 963869284357554228) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750407) (lf 3293511) (lf 1153049057351761932) (lf 25840603750407)) (node (lf 93091568025198314593222676) (lf 1135030264486920288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 954855485616750620) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 1130493675550572552) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 30238650327047) (lf 3539321) (lf 30238650327047) (lf 30238650327047)) (node (lf 94905178124558540946620442) (lf 8264916043329066860560) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526963769429) (lf 9372080983420424912926) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305913909) (lf 1130533258372415502) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125906229502117) (lf 13422362659) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 98966650126366) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 7822203208151649861676) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050138345532) (lf 140748495478820) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9740061023700435124228) (lf 3490077) (lf 140753327317100) (lf 9740061023700435124228)) (node (lf 4362461229) (lf 900827139535339566) (lf 4362461229) (lf 4362461229)) (node (lf 121509793800333) (lf 139650862661696) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205487820840) (lf 9371954895824997842998) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10671480967) (lf 3211609) (lf 1153052356423565332) (lf 10671480967)) (node (lf 31339772796951) (lf 94567664025616) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007239381) (lf 1135001672419213340) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192090799) (lf 1130537656016338952) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 1597475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 7084360451406527102992) (lf 4094074909) (lf 4094074909)) (node (lf 680011) (lf 7379481348182792060968) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 891797948303196180) (lf 2023543) (lf 2023543))) (node (node (lf 15503581319) (lf 1597560) (lf 15503581319) (lf 15503581319)) (node (lf 12027664485213765386246) (lf 105564391079976) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843877) (lf 9371765739143089799212) (lf 843877) (lf 843877)) (node (lf 141304358953183) (lf 1130538758749208632) (lf 141304358953183) (lf 141304358953183)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099197104318) (lf 1130522266879852612) (lf 155653)) (node (lf 126456052383878) (lf 17046683715) (lf 126456052383878) (lf 126456052383878)) (node (lf 15503909063) (lf 123156577386536) (lf 15503909063) (lf 15503909063)) (node (lf 942183) (lf 9371846803936382615596) (lf 942183) (lf 942183))) (node (node (lf 9740205152083120300036) (lf 3490079) (lf 1130538762373087342) (lf 9740205152083120300036)) (node (lf 7583686697) (lf 1080959575597277230) (lf 7583686697) (lf 7583686697)) (node (lf 1663119) (lf 13422755912) (lf 1663119) (lf 1663119)) (node (lf 132506789404841) (lf 9298077857433082495048) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9346855575561) (lf 3473755) (lf 9002839860469435924516) (lf 9346855575561)) (node (lf 11437512784544570728498) (lf 109960827043856) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134705007206597) (lf 1008905279020367900) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735727) (lf 639588114712608780) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269907) (lf 13087408144) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 9371756716550672252944) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 9297942731852075089960) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 1130531059751780372) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1597579) (lf 1157564758318907584) (lf 1130522267014070342) (lf 1597579)) (node (lf 12416524425) (lf 138551552344092) (lf 12416524425) (lf 12416524425)) (node (lf 119310502125765) (lf 138550008840236) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 9372080991117006307372) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3359031) (lf 7969822176946659196936) (lf 11476787339)) (node (lf 11216124825265393434640) (lf 954873085252239432) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1843401) (lf 123159664394326) (lf 1843401) (lf 1843401)) (node (lf 15906726059) (lf 8855401042256591503444) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3211625) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 16577454263) (lf 1080943082922541072) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038939215151126) (lf 1008918473160097820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 1130522263121756172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12953313425) (lf 1008913528579162128) (lf 12953313425) (lf 12953313425)) (node (lf 12819292319) (lf 9371900831738748370960) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 900812292504485928) (lf 6510321693) (lf 6510321693)) (node (lf 1112522164304265398) (lf 1044920335768289302) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1062968269717995608) (lf 11074084997)) (node (lf 15771984011) (lf 1144001175226966046) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906121) (lf 109963242962996) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 8264961099116549947444) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3547567) (lf 7969660049559096819724) (lf 112711552868493)) (node (lf 31339638579221) (lf 963886874261880899) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 810734797835190300) (lf 1728595) (lf 1728595)) (node (lf 130307900154029) (lf 85221278965768) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283283) (lf 3457393) (lf 9076861052532334362712) (lf 117110136283283)) (node (lf 106115288703145) (lf 7822176171160722800656) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076770979996205891734) (lf 6346436652957855711262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443662515) (lf 828747553117241358) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044227608610) (lf 11677319203) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 680003) (lf 13690830876) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 1008898683561574440) (lf 6510338079) (lf 6510338079)) (node (lf 13872496543862660726840) (lf 1130522264732368932) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 9597689991) (lf 3457297) (lf 1130538761970434152) (lf 9597689991)) (node (lf 129753983254668) (lf 810742495423397932) (lf 129753983254668) (lf 129753983254668)) (node (lf 12249124504285601153092) (lf 12214796342) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911047) (lf 9371954894725486215220) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879765196806) (lf 3375437) (lf 1153002877996924942) (lf 9961448981879765196806)) (node (lf 134702322573477) (lf 1144046255204073539) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 1134999473395925020) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 891797947497889800) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 6641611572038928285712) (lf 1466539) (lf 1466539)) (node (lf 12691900407449987481672) (lf 7379472340983537303592) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 134706483601589) (lf 1107970730014720014) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1026915284316102788) (lf 13691805772) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 125908377247941) (lf 116558836432926) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556818524) (lf 9371729710346070769708) (lf 193520556818524) (lf 193520556818524)) (node (lf 1153060609606975724) (lf 1130512370469748792) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548871) (lf 141304359002305) (lf 1130533261996294212) (lf 548871)) (node (lf 2751766537) (lf 107213658325020) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 139649252048936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 918828890037256236) (lf 1925349) (lf 1925349))) (node (node (lf 110512261111941) (lf 3260709) (lf 140753864188020) (lf 110512261111941)) (node (lf 4362444841) (lf 1008913530995081268) (lf 4362444841) (lf 4362444841)) (node (lf 1958111) (lf 117661435084876) (lf 1958111) (lf 1958111)) (node (lf 132506789159081) (lf 8855401035659521736776) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1224988445433233416) (lf 3408225) (lf 9076861023945032040484) (lf 1224988445433233416)) (node (lf 11437512784544503578646) (lf 123154966773776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406084) (lf 1008906378532012060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040943791) (lf 698140415009931276) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164998020038606860) (lf 878288798419763216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 9297978747454954586128) (lf 8523358271) (lf 8523358271)) (node (lf 2056415) (lf 8264952085320225423400) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 1130537656821645332) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 872488965) (lf 3195139) (lf 1130533262130511942) (lf 872488965)) (node (lf 128105521160357) (lf 878297595452440606) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490512009) (lf 105564793733166) (lf 13490512009) (lf 13490512009)) (node (lf 7315693637) (lf 7896017207143898185774) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3277113) (lf 8560172030501967134728) (lf 42333143965709)) (node (lf 1466419) (lf 1135017065582231619) (lf 1466419) (lf 1466419)) (node (lf 1843345) (lf 139652339056726) (lf 1843345) (lf 1843345)) (node (lf 62129722712141) (lf 9298167936022699835476) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161191059) (lf 3342697) (lf 9076770969544670511172) (lf 14161191059)) (node (lf 35737953558581) (lf 6641539514444890226704) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 1080980466318344220) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 1130533258238197772) (lf 16175194345) (lf 16175194345))) (node (node (lf 12886196368) (lf 1134986279256612880) (lf 12886196368) (lf 12886196368)) (node (lf 17114325151) (lf 9298239956233342550032) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 918826691014000680) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393817) (lf 1071941933532561430) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 1130537661385048152) (lf 13221601413)) (node (lf 7315234853) (lf 900812289282998307) (lf 7315234853) (lf 7315234853)) (node (lf 5167996939) (lf 123157382692916) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 900818889574252596) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 8707745985290935238668) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 1144030866671910996) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1080950779503951900) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 698136016694919176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116560313360530) (lf 3309941) (lf 1153055659521900632) (lf 116560313360530)) (node (lf 516157) (lf 6420241635954756255760) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 7527046288075924013086) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 891797947900542990) (lf 2007157) (lf 2007157))) (node (node (lf 99517413531813) (lf 13087703092) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 16107044892) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1134999473396580392) (lf 1843423) (lf 1843423)) (node (lf 1007723) (lf 1130533259848810532) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 1130534364192292972) (lf 10134610055)) (node (lf 7449468943) (lf 918841537910636588) (lf 7449468943) (lf 7449468943)) (node (lf 12249124504285601103884) (lf 112163071557696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1892551) (lf 7527136373262611120182) (lf 1892551) (lf 1892551))) (node (node (lf 96217938927759) (lf 3490125) (lf 1153011674492731412) (lf 96217938927759)) (node (lf 134702322458773) (lf 139646433427523) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 819749693805658140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438291503) (lf 1044920334828765192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532423) (lf 3539325) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 7527055287578597376016) (lf 2056363) (lf 2056363)) (node (lf 123159866687700) (lf 8264916056523206393896) (lf 123159866687700) (lf 123159866687700)) (node (lf 134705544077493) (lf 1130485979774369812) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 11745435783) (lf 14362001475) (lf 11745435783) (lf 11745435783)) (node (lf 7822338331541218279556) (lf 10604183582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474265) (lf 8855247897879028072492) (lf 141302345474265) (lf 141302345474265)) (node (lf 2089087) (lf 1062950677531951160) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1106053) (lf 141304224686305) (lf 1130537660042870852) (lf 1106053)) (node (lf 57727112224777) (lf 112155286855708) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 105564659515436) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990887) (lf 9371900847131911159852) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3457325) (lf 7969624018563054534664) (lf 7379454313395251101828)) (node (lf 7583834157) (lf 900825483422752832) (lf 7583834157) (lf 7583834157)) (node (lf 13624729743) (lf 138552156323916) (lf 13624729743) (lf 13624729743)) (node (lf 1049465172316979368) (lf 9372026963314640552008) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956873) (lf 3514795) (lf 8560262128882793775160) (lf 9731956873)) (node (lf 135802505339063) (lf 139647641436176) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 954868679756480540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114718383) (lf 828747552983023628) (lf 17114718383) (lf 17114718383))) (node (node (lf 10551960965571011592206) (lf 783705504496336912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 864770301345923088) (lf 4228243487) (lf 4228243487)) (node (lf 1728667) (lf 7379517376979811090472) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 738675561106538518) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1130537660177088582) (lf 1409392645)) (node (lf 1400875) (lf 918821190502998046) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 117659421818926) (lf 14564270277) (lf 14564270277)) (node (lf 6778560549) (lf 7896125293534955274286) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3506491) (lf 1153030365385375752) (lf 42334217805837)) (node (lf 12148170899) (lf 954875284275494988) (lf 12148170899) (lf 12148170899)) (node (lf 13758963857) (lf 139653010145376) (lf 13758963857) (lf 13758963857)) (node (lf 62129722466349) (lf 1080981566367072342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 1153051260133146692) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 711647914015047696) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804250415255) (lf 117655797940252) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952557) (lf 1107970729880502284) (lf 17248952557) (lf 17248952557))) (node (node (lf 123158188507280) (lf 548892) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575609) (lf 10603446300) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 954855488033030184) (lf 16980386013) (lf 16980386013)) (node (lf 66528440164409) (lf 140754333909014) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 140754334449752) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1080971124227833896) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 139650057355316) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 954862085102796852) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3211591) (lf 8707836057283482812428) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 1144031961552699459) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 783718697226534940) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 698140414741495816) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3309943) (lf 9076897092324469669996) (lf 1237015)) (node (lf 516123) (lf 7527046280379342618640) (lf 516123) (lf 516123)) (node (lf 66526963769431) (lf 9298077834343338311710) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867093) (lf 1044920335231418382) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125906229469349) (lf 12885426211) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 92369580261406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967038111) (lf 6715398563727063498796) (lf 14967038111) (lf 14967038111)) (node (lf 2056427) (lf 1130537657895387172) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1630343) (lf 3391773) (lf 1108015261108060268) (lf 1630343)) (node (lf 16040452239) (lf 1135014320024813612) (lf 16040452239) (lf 16040452239)) (node (lf 15906480325) (lf 131954281152576) (lf 15906480325) (lf 15906480325)) (node (lf 62129453998121) (lf 7896125297933001785398) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10671480971) (lf 3539285) (lf 1153040261795479572) (lf 10671480971)) (node (lf 1098977826827436180) (lf 9663905808) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470319301) (lf 963864884028997660) (lf 134704470319301) (lf 134704470319301)) (node (lf 13503584177088541540398) (lf 1071941932593037320) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 963870386419851410) (lf 3441023) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 9297942718657935556624) (lf 4362575901) (lf 4362575901)) (node (lf 761931) (lf 9371720700947792756776) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 1130504671472320532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15503532167) (lf 16107044931) (lf 15503532167) (lf 15503532167)) (node (lf 1630279) (lf 95668786282536) (lf 1630279) (lf 1630279)) (node (lf 1843417) (lf 7379517379178834346028) (lf 1843417) (lf 1843417)) (node (lf 14093884496544365527102) (lf 1098979474550980664) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138823) (lf 1157564759124345056) (lf 140750642962500) (lf 1138823)) (node (lf 57728185999369) (lf 131948912074780) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 117659287601196) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 9298167914032467279916) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3195187) (lf 8559928836122088685576) (lf 1138699)) (node (lf 7583637521) (lf 1008913531800387648) (lf 7583637521) (lf 7583637521)) (node (lf 1679561) (lf 131955623329876) (lf 1679561) (lf 1679561)) (node (lf 7315742795) (lf 9298113888429124780108) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940489) (lf 3228003) (lf 9076861034940148318264) (lf 9731940489)) (node (lf 12282388631) (lf 864770297587531792) (lf 12282388631) (lf 12282388631)) (node (lf 48934106488855) (lf 1135017065582231580) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211053) (lf 891797947766325260) (lf 7584211053) (lf 7584211053))) (node (node (lf 14966579351) (lf 900827137522073616) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 9298077826646756917264) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 7822320299542938452008) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 1130511268676403222) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 140750776918086) (lf 4630683653)) (node (lf 11611234443) (lf 1080971123556745246) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 138550143057966) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 8855446057362144362542) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787531) (lf 3408193) (lf 1153049057083326472) (lf 112709673787531)) (node (lf 16308920467) (lf 1135019264605519939) (lf 16308920467) (lf 16308920467)) (node (lf 15101141137) (lf 16912449656) (lf 15101141137) (lf 15101141137)) (node (lf 139104396091627) (lf 9298240000213807661152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004465157) (lf 3211631) (lf 9076861042636729712710) (lf 29139004465157)) (node (lf 11511308765289750364200) (lf 6420223621556246741008) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804116066455) (lf 1144037459110920220) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 698139315632504846) (lf 7986913395) (lf 7986913395))) (node (node (lf 417827) (lf 13087604776) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 12080021532) (lf 1597507) (lf 1597507)) (node (lf 1135030266232471756) (lf 963862687287787560) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 66527500640313) (lf 1130511269615927332) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4764803079) (lf 3211535) (lf 1130534363923857512) (lf 4764803079)) (node (lf 95119165653132) (lf 1144021519011135528) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928551710789) (lf 116560447045686) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 9371909858729212428340) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 3342663) (lf 9076861010750892507148) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 131949449314339) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 963862685005709340) (lf 64327135158341) (lf 64327135158341)) (node (lf 8855504637150434525356) (lf 828747552714588168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47830836371463) (lf 3187075) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 8855211853688846254096) (lf 1564851) (lf 1564851)) (node (lf 66526426865737) (lf 6420241649148895789096) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727329169461) (lf 1071941932995690510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125905692565637) (lf 13422362691) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 100066161770526) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 7895990184446622285868) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 140754334023716) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9740205138888510980100) (lf 3522845) (lf 140754334613612) (lf 9740205138888510980100)) (node (lf 3154485265) (lf 918829986595848227) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 112163608428616) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 918839885153534016) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222791) (lf 3277145) (lf 1153055654958497812) (lf 11745222791)) (node (lf 65424767508531) (lf 95667175669776) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510599237781) (lf 1144008871808172060) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735783) (lf 1107970729612066824) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 107214463729699) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 7379508356586416799760) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608356753915930) (lf 7527055300772736909352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511255) (lf 1130512368053829652) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15503646855) (lf 16912449571) (lf 15503646855) (lf 15503646855)) (node (lf 12027736542807803314182) (lf 109962437656616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 876645) (lf 7527172396562072010796) (lf 876645) (lf 876645)) (node (lf 141304358887647) (lf 140754334187576) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 1044942876092203076) (lf 90119)) (node (lf 126456052433030) (lf 17047249022) (lf 126456052433030) (lf 126456052433030)) (node (lf 14430036103) (lf 131952670539816) (lf 14430036103) (lf 14430036103)) (node (lf 843811) (lf 7896125292435443646508) (lf 843811) (lf 843811))) (node (node (lf 110512261111943) (lf 3178789) (lf 140753461534830) (lf 110512261111943)) (node (lf 4362461201) (lf 107214061633582) (lf 4362461201) (lf 4362461201)) (node (lf 1827015) (lf 138551887888456) (lf 1827015) (lf 1827015)) (node (lf 128108608430249) (lf 7896161336625625464904) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140973581) (lf 3490139) (lf 1153029267752779812) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 112159850332176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 1080962874132037660) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194287) (lf 698136016963354636) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269899) (lf 79169333723152) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 7379517363785671557136) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 7379508369780556333096) (lf 1810587) (lf 1810587)) (node (lf 69826975162455) (lf 1062934734143586324) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597587) (lf 1157563658807279808) (lf 1044943975603830854) (lf 1597587)) (node (lf 15637881001) (lf 139646432993308) (lf 15637881001) (lf 15637881001)) (node (lf 128106595147973) (lf 139649520484396) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 7379508373079091216430) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3408183) (lf 1153022668803866632) (lf 7453250302387237781643)) (node (lf 11216124835161132335120) (lf 1080973869248479267) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1974473) (lf 131955757547606) (lf 1974473) (lf 1974473)) (node (lf 16040943787) (lf 963886876543598676) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570224147) (lf 3228009) (lf 8560181070686570725444) (lf 5570224147)) (node (lf 16577388695) (lf 79172890492944) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748167) (lf 112158239719452) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419363565) (lf 1044920335097200652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15100797073) (lf 1080943082922860560) (lf 15100797073) (lf 15100797073)) (node (lf 17114325175) (lf 963849493148254224) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 9298059825442386935848) (lf 6241820749) (lf 6241820749)) (node (lf 1144050110474928310) (lf 1130531059885998102) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 1130533263338471512) (lf 13221568645)) (node (lf 1053937981860438154) (lf 1144021518340046878) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262138234951729288) (lf 112162266251316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 819754096281436212) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3178821) (lf 1153002877862707212) (lf 112711552835717)) (node (lf 29140480991253) (lf 1008922877850550356) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 900806791724777500) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 630578716434595848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283269) (lf 3482023) (lf 1153051261475323992) (lf 117110136283269)) (node (lf 105565532897460) (lf 8855193839290336739344) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798002144061472918) (lf 6715371534432717832222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 1130504671069667342) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274378863047984037892) (lf 11677491246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 14227767324) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 9298167911833444024360) (lf 8523604055) (lf 8523604055)) (node (lf 13872496542763149099064) (lf 1044925283906158628) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 140753058881640) (lf 10134560903)) (node (lf 1433647) (lf 900827139401121836) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 138550679928886) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1958119) (lf 1080962874669400116) (lf 1958119) (lf 1958119))) (node (node (lf 96216999387275) (lf 3391821) (lf 1153022669206519822) (lf 96216999387275)) (node (lf 101716973625493) (lf 1144046259834699888) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1144006672784883740) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856929839) (lf 1130512367248523272) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 6715398548333900709904) (lf 1466523) (lf 1466523)) (node (lf 123709622509781) (lf 7527046293573482151976) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 140747018035214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1026919682362613892) (lf 14227767363) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 117658348077086) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556818520) (lf 7379508371979579588652) (lf 193520556818520) (lf 193520556818520)) (node (lf 1153060609606975708) (lf 1130522266074546232) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 155659) (lf 141304358904033) (lf 1071964473856475204) (lf 155659)) (node (lf 7046766629) (lf 107213926793244) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 95669054717996) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 9298077842039919706156) (lf 1990885) (lf 1990885))) (node (node (lf 110512261177481) (lf 3309861) (lf 140754334679156) (lf 110512261177481)) (node (lf 3020234769) (lf 1144021519816441908) (lf 3020234769) (lf 3020234769)) (node (lf 1826959) (lf 123158993305676) (lf 1826959) (lf 1826959)) (node (lf 1080992019110461640) (lf 963880279473832008) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 79724190736521) (lf 3440993) (lf 8560172056890246201400) (lf 79724190736521)) (node (lf 12416639155) (lf 131951059927056) (lf 12416639155) (lf 12416639155)) (node (lf 8117540287063797563540) (lf 100063611633692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718439) (lf 1130485979237498892) (lf 17114718439) (lf 17114718439))) (node (node (lf 85837127663780156267462668) (lf 878294295977984016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 9371765723749927010320) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 810740299956912168) (lf 1826971) (lf 1826971)) (node (lf 113039213249465437307715638) (lf 1107970730417373204) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1071965573368102982) (lf 1409359877)) (node (lf 128104447385737) (lf 878307491057238046) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 109962840309806) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693605) (lf 8855247898978539700270) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3359035) (lf 1153029265873731592) (lf 42334217707533)) (node (lf 3691421747) (lf 1135017070347386952) (lf 3691421747) (lf 3691421747)) (node (lf 1974417) (lf 131956428636256) (lf 1974417) (lf 1974417)) (node (lf 68726792478765) (lf 1080980466855444564) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 3359083) (lf 1153040265016705092) (lf 12013723795)) (node (lf 66524279136309) (lf 6715326490739862650896) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881943) (lf 1135023662652096540) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952559) (lf 1071941932861472780) (lf 17248952559) (lf 17248952559))) (node (node (lf 15033680016) (lf 1135014318145765392) (lf 15033680016) (lf 15033680016)) (node (lf 1581121) (lf 1134986279257047056) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 7896161319033439420456) (lf 6241755165) (lf 6241755165)) (node (lf 66528440393785) (lf 1130537656955863062) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074183301) (lf 3227913) (lf 1130538760896692312) (lf 11074183301)) (node (lf 7315234829) (lf 900827139132686376) (lf 7315234829) (lf 7315234829)) (node (lf 12175328511995280900106) (lf 131953475846196) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449944167) (lf 9298059832039456702516) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401546) (lf 3293509) (lf 1153029266142167052) (lf 918828891648401546)) (node (lf 64325255864357) (lf 1008923977362178134) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 1134993975837704220) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 1130481580922486792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087049461892) (lf 3162487) (lf 1153056759033544792) (lf 954862087049461892)) (node (lf 499739) (lf 6715389541134645952528) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 8855211861385427648542) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727597867123) (lf 1130512367651176462) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 95119098552453) (lf 12214255651) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 983068) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 1144006672785539112) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 1071946881670430756) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1171591) (lf 3211543) (lf 1099008061853302892) (lf 1171591)) (node (lf 16040452267) (lf 954870334929666092) (lf 16040452267) (lf 16040452267)) (node (lf 13758980293) (lf 116561118134336) (lf 13758980293) (lf 13758980293)) (node (lf 1908841) (lf 7896107283534492270646) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 3539277) (lf 1153029266679037972) (lf 10671497359)) (node (lf 828761849185206420) (lf 139651063988344) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311307530437) (lf 900814488306286620) (lf 119311307530437) (lf 119311307530437)) (node (lf 110621361578709332567834670) (lf 1130531058946473992) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004372394033306) (lf 7895990169053459496976) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123159866687688) (lf 8855211866882985787432) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980628) (lf 738675560972320788) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 15503581353) (lf 14362894422) (lf 15503581353) (lf 15503581353)) (node (lf 8412634141899923931268) (lf 138549069316126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843421) (lf 810742498980167724) (lf 1843421) (lf 1843421)) (node (lf 14093884496544902529118) (lf 1130533261190987832) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138821) (lf 141304224686273) (lf 1107993270875504708) (lf 1138821)) (node (lf 3825541129) (lf 112163272884252) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 109962706092076) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892547) (lf 8855401020266358947884) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3211569) (lf 8559919828922833928200) (lf 900812293645844612)) (node (lf 7583670289) (lf 900827140743299136) (lf 7583670289) (lf 7583670289)) (node (lf 14966907023) (lf 139651667968076) (lf 14966907023) (lf 14966907023)) (node (lf 1080992019110232232) (lf 1135017065582624840) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956873) (lf 3539297) (lf 9002983986652628320312) (lf 9731956873)) (node (lf 12416639127) (lf 774698303697944592) (lf 12416639127) (lf 12416639127)) (node (lf 9003002018649834291348) (lf 105561169854492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9372026984762366017710) (lf 1130504670935449612) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960982613777399830) (lf 878297594512916496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 7896107262643771342864) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 7896026211044618059816) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 1130493676490096662) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 1107994370387132486) (lf 2483134469)) (node (lf 3154485291) (lf 918841536971112478) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 123156980039726) (lf 15638012101) (lf 15638012101)) (node (lf 15906709733) (lf 8855355985369596788782) (lf 15906709733) (lf 15906709733))) (node (node (lf 80999653353768227677749252) (lf 3522875) (lf 8560262102494514708488) (lf 80999653353768227677749252)) (node (lf 16308936883) (lf 1008918479804039244) (lf 16308936883) (lf 16308936883)) (node (lf 16175079629) (lf 16107110512) (lf 16175079629) (lf 16175079629)) (node (lf 68726792429613) (lf 9372026971011221946454) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 3309933) (lf 8560262136579375169606) (lf 1220629)) (node (lf 66524816023605) (lf 9297870661063897497616) (lf 66524816023605) (lf 66524816023605)) (node (lf 118211661586583) (lf 1135024762163740700) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952553) (lf 140747891376140) (lf 17248952553) (lf 17248952553))) (node (node (lf 15033958544) (lf 1597468) (lf 15033958544) (lf 15033958544)) (node (lf 17248559295) (lf 11274616860) (lf 17248559295) (lf 17248559295)) (node (lf 14832804045) (lf 9371900844932887904296) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077785) (lf 828752501791981604) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1105927) (lf 3195149) (lf 1062977065811017832) (lf 1105927)) (node (lf 130303739125925) (lf 92367030124579) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 105565330604086) (lf 1925323) (lf 1925323)) (node (lf 7449927751) (lf 8265105214304626065460) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 3227975) (lf 9002983962463372509196) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 1144031966183538774) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309182611) (lf 819747494782369820) (lf 16309182611) (lf 16309182611)) (node (lf 139104127393965) (lf 1130485978969063432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 3424633) (lf 1153055660864077932) (lf 30238650327059)) (node (lf 1007679) (lf 7822194185559232315408) (lf 1007679) (lf 1007679)) (node (lf 66526426882121) (lf 9371909846634584522782) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867061) (lf 1130531059349127182) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125905424130181) (lf 12885450816) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 94568603549726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 7084333445201925619756) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 1107975678689460260) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1122313) (lf 3440925) (lf 1108015258960576620) (lf 1122313)) (node (lf 1071961176664260750) (lf 1144008871808360492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758931085) (lf 12885884992) (lf 13758931085) (lf 13758931085)) (node (lf 66527500509225) (lf 8855401025763917086774) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11745222795) (lf 3359063) (lf 1153049057888632852) (lf 11745222795)) (node (lf 1098979476296204436) (lf 86871082516496) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 1008900880973791260) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735787) (lf 1130534357481406472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870385950048390) (lf 3506559) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 9371729694952907980816) (lf 8389140541) (lf 8389140541)) (node (lf 778323) (lf 6641611585233067819048) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 882790749048438804) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282355847) (lf 16107724912) (lf 12282355847) (lf 12282355847)) (node (lf 56630687899719) (lf 98967321215016) (lf 56630687899719) (lf 56630687899719)) (node (lf 17248821465) (lf 7527091331768779194412) (lf 17248821465) (lf 17248821465)) (node (lf 115457101795695841518534718) (lf 1130537659237564472) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 1157564759124345024) (lf 140750642700356) (lf 1204359)) (node (lf 12416524453) (lf 131954482479132) (lf 12416524453) (lf 12416524453)) (node (lf 57730333745161) (lf 123156845821996) (lf 57730333745161) (lf 57730333745161)) (node (lf 1089999768121016514) (lf 1080958476622889004) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 1006739467) (lf 3277107) (lf 1152999579059339272) (lf 1006739467)) (node (lf 7583834129) (lf 1080969471201927232) (lf 7583834129) (lf 7583834129)) (node (lf 1843405) (lf 14228062292) (lf 1843405) (lf 1843405)) (node (lf 109412288176133265261412394) (lf 9371900864724097204300) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187981) (lf 3260771) (lf 1153051259327840312) (lf 1187981)) (node (lf 16577388723) (lf 918813493921284112) (lf 16577388723) (lf 16577388723)) (node (lf 65426915254295) (lf 1144024264971190300) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211049) (lf 1130512367516958732) (lf 7584211049) (lf 7584211049))) (node (node (lf 12819095695) (lf 918813493921603600) (lf 12819095695) (lf 12819095695)) (node (lf 12953575583) (lf 8855391997673941401616) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 7896107275837910876200) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365782) (lf 891797948437413910) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 140754334302278) (lf 4630814725)) (node (lf 15772000427) (lf 107212987891742) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 139649654702126) (lf 15638143177) (lf 15638143177)) (node (lf 16443613413) (lf 1080959576134516782) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3440961) (lf 9076861008551869251592) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 1135019269370642508) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16174882961) (lf 17046683768) (lf 16174882961) (lf 16174882961)) (node (lf 132507057873069) (lf 1135030259722158176) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190509573) (lf 3244399) (lf 9003056061838852423768) (lf 46731190509573)) (node (lf 106115288719541) (lf 6715371526736136437776) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 138546787581980) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896979) (lf 698140415144149006) (lf 7986896979) (lf 7986896979))) (node (node (lf 1351717) (lf 11543085091) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 12214255644) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 9298122875837170237480) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 891802896575283236) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 1099005862830047336) (lf 1543626759)) (node (lf 129753983303844) (lf 783720896249823267) (lf 129753983303844) (lf 129753983303844)) (node (lf 42336231399437) (lf 117659958689846) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 8855446060660679245876) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961376916589078724614) (lf 3424585) (lf 1153051256375050252) (lf 9961376916589078724614)) (node (lf 101716973740181) (lf 131954482544752) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 1008898681950502940) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368015970476) (lf 1130504670667014152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 774698308798349328) (lf 1564843) (lf 1564843)) (node (lf 66526963769417) (lf 6641602578033813061672) (lf 66526963769417) (lf 66526963769417)) (node (lf 112434528969722038816768052) (lf 1130534357884059662) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 125906229436549) (lf 13423370312) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 105563719991326) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 8855220876281263800364) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224719085) (lf 882806692436803640) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 1099009161364930670) (lf 79791760605864921497911300)) (node (lf 7583686701) (lf 918829986596020270) (lf 7583686701) (lf 7583686701)) (node (lf 8707854107422429315212) (lf 116561655005256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751456828358694338600) (lf 9298077853035035983936) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745353871) (lf 3293529) (lf 1153040261929697302) (lf 11745353871)) (node (lf 65424767508503) (lf 98965710602256) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771141) (lf 963865983540641820) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175194343) (lf 1130538755527983112) (lf 16175194343) (lf 16175194343))) (node (node (lf 237595) (lf 131954482479139) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 7822230214356251344912) (lf 4094009373) (lf 4094009373)) (node (lf 1827037) (lf 7822203205952626606120) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 972862741596012564) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100067236446342) (lf 16912449603) (lf 100067236446342) (lf 100067236446342)) (node (lf 98531217821732469624815622) (lf 112161460944936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942181) (lf 7896107278036934131756) (lf 942181) (lf 942181)) (node (lf 9445881521099734106334) (lf 891820488761327684) (lf 9445881521099734106334) (lf 9445881521099734106334)))))))
set_option maxRecDepth 524288 in
private def p41981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1e91d8922a58b1b6c961c6190edd4b061df863109c60f5a95fc853117223741fe454787820fea2a2c5450b12151a95ec4cd0a854aee3a086450c3d4ae627283d68bdb17b495bc571080615b2920c64509fe4902461c3c711854ad60198080a567012493052b18a3a3202957c6590a420ffa956d28f00ba4aae49592a981024a9e4848850a54b019c04b52a38cd201ac20452a18082043c93c529f8c721a52917c1b9245d4a7603586650a5a102294dc4fb0ae1217e4a8885ea53314cc2045297803200540b85295802a05ca438c94110e14a4e118844501314a460c087cb0b860e643f9915d032d46f62e884030a7d46ce03a91b28ef30eac8de4773886e18ec34741798b0a15fc1d3880282eb05e400f81748dc704a40a446df8ef2183c3b9460d8dc6183436f4895928e2252947c6530cfd4a3632481e889ef13dc2cd528b81460322944c7410ee14a1e3a083478c8a1dc218ac165025e0bd41a34311862a0c441b7528597be2f6c1968bdca50704a40b952818c16183438b4d25815e3492496c8b91259234e4ae88d307f9071e0dc803704a2071a93fc74124cd49f6094814ea4f7028c08052798146033293bc7d10f9e208293ac36f0f4f1d1c15f47a38f4618543d352738cd6081a938c39d238d49be4bc88b786b6231445b526d89aa175429f526b92ea22a64ac88a8a4d31e043be8c68a4cf198c3fc87a0a4cb097c132823d0195498e3d0879f064e1502930c0a30195497e0c380caa4bb133c3a5494991aa257c4a4524b85be05228a5c23d0051448e02e924a87fb0f041fe5119a2461ee43db9118a247448c3de914aa4b722344a5c94112954966159836ea4af0dac12e52558cce187a929c06524552e0e9298b830eaa2dfa929c7570eb62e8a928c07f11132224927c95f10994936493889992a22262925c3c107fa492603f924791a6257442552459fee0b347c652438eaa362a920c3c7087a011c1f8523f88761a3a4b1c65b0d2120fe4b1883f121a178a4abc9670f862106420895687ab0efc1ea523d87820fe291dc95d11a548e60dc81c6a46f19c4582523580ce024a919c23303da024a918c7d30e86166a917c2cd0c5200ec0e4522d8c4e106433f522b8476029408052298ed61f9a913c1290295034e2ed83ad1009033e067801701a548963e885d30f36200a911c7670ec2187a910c7cb0efa1fba90fc3810d721f6a3f4c913122a23022bac7d10742173c40988030cc616d43f486a102a511b62e7921e88d311a42ba846ca43f1f44409921d8742201290dc52511f2220a90cc5bb0fd1054e3e787e70fd21d0431f861e829b053400c81528137011432382e90456079a04cc09b002a026290bc05107d920be26a848b0a8120b6009882f105948562f287f5242725bc48552118756201a907c63d04461a4a906c317044e0812905c71f0c9e1a02904c629038d47ae1e491eaa40f0e9c40051e98a621022282c4f50a0a166a191c323063a0dba006c00d000247a2902c2bb06dd23f61e4842b0cbe1022455d1ef115520d641a88fd0ac5201e3e88806915b250445651ff878e47fa901c3c700a600a2900c4cd0b3547fe1f9849d07e147f62db859a90d308ec12e400980120004434494d8de2248c49dc95d127520e641c894ca3f7120424391f98a6e166a7afcf5f1eba166a8fbd1ef124947d6324805307dd47ce48488cea3e3066c0b88023020121a60a188690ac547be4af8888a3db1d043d251eb8a6610a4204489189ca31fa41ec83d1121029e0c380a6a3d3189c33f919907ad46a64a088fc90ff46a443f51e7839e00a28efc48b23bd47468e8887ea3cb1b9413b484990fe21248f1c90b0bc9478632186dca3bf122413b51dd8fa2081c333866b100d476e3358204a3b304bc0b851d788ea09828eac71523a703fc13b51d192e2242a8e7c1cf04b947361b787470f49472e38a91c981fe471e11d8276a38b16dc28751c3893a2f0a8e0c1a9176946fe8d585e4a37b1f442eb8715100946ee3368206a373133428a51a1919621664a8885890d72504435493592a224d2434d1a110d146de3e787e8a36b257c46451b38cda08128d8c93512a2232a8d7c90b11ef25c447b51ad90ea2432449c965112546ae8b0890ca35325c44b048f9908223e28d3c8cf1212223a8d2c5bb08fd468e2b188c92343257c47d519f9146256443b519d847645f2400c7d11001466e00680010c4e0f5433f91999192257c49251978eae0df43ec5195914625644b351938cba1a3a8c8c23b0daa074412f46998c161e8234bc6970c161a628c7c25d06de06fc15682d6a31b17a44b5518b81521aac8c349458cc61e82421c843128945be1bf916ea31325bc4b0518386f6460a8c3c23b04c146163e786d70fd524663e48918a3071f242d887570fb146068b383b2a2ff22f443ac96510e945f60e6825c91432594450517b87960f342cd51798aa2131c2765177898e14928bac3e7005145ce16e916aa2e304dc3a68510a2df16c435987daa2db0acc8b5c23b06dd45a60bf85b10315459e8b088bca2cb1e041578306923316c43ec48c38c8a0fc2423c847118520ae41589190c11458e2668510a2c325944b1515f92e221fa8aec977110b2454442496f92e225ba43dc0a904c121164b78971117517a6422887a8bcf05fc2d28375031515ce2f485730bcd456e354836b0b35) (q (ReplayFast.packedGroup 6 0x19e2461c50b1185498e2ed81a288ab1154053524b9f7e3f042cd523fa452189c01e8925236a0f5a640c555190148a6313867ca44319041f7521f85f21ea2904c667040547c64358012a38319b420451978cbe102218ac129062904c68bd8130a2df19ac931515b882e4ab2332c0490cc925c6311936a8a0f198c283496588764cc23c7c0630f1d1806031860092bf01b48f8495d8faa456a4acc3c72599254e0389368928f104c9a849418e3a4cba497c3c7257524861e092ae923f04ac925491d8372482248ac7c9243d15d63e7922888db15d423649138b8e4882484c63b247d241e8e08bc0831705fc0c541938302064a0ccc18103311f763e487dc838b06e40e241cb8372072a0e1c1b9038507260dc81c8831b05fc0c6418f82fe063a0c4c17f03110f4e1df83d287b30efc1ec41978302065a0cac18103290ffe1e083fe8fe31f2c3f847f78f961fda3f9c7cb0fe51fbe3e587ee920b1f248b749038f92465a3ecc7c90fb110061e084008fb71f243ed47f58f961fd2462c419253921f6462887c90cf231443348b3922a22ca476c915122522e648a88ec907722e441d48639172218a429c8b910a520de484883691ff242447f48db9212236a430c90910c123ae4a388ea91c3251c4704865928e219246fc95911bd228e4ac88a291632594458489d92ca2272473c96511cd1a7e4b8869e916b25c445a48a592e22292419c941106524064a089528563257c158485792be215a227c95d089d20a64ae88288d3f24bc34f460992421822478c91f0c11238e48e86088afb24142be48b5920215f2459c9070af922c6481857c899723c4265444f91c6113a1adc8b506b5227e459835a913b22c41ad42b1913a0ac2419c89f0561004e4198012906320c400948299052004a41bc837002520ee41d8012a58b1f7c31f92c4a5ef018497b533b80ce4c3a978c41525e149763e9925c838f18bc0e352198f9e4862917c213245d485e1e39216a43b1f4490e51eb80e647aa907c661241d04d60c281348e971f4c3a547ff8fa21ffa401c7d1100520163e8880487db0f1c1f643f3878e0fca354c7d50d511f9e3e787e68fcb1f3c3f244098792102226cc3cd09b1068e0c181a28fd71f3c3f54919870624621f7c3c707dd0fae1e383eaa3b701c48ed52118bae4842334c66926754836038920ca44b0e9c91240d38fa2034a8ddc075237547d61e391f4a30b16ec8c252cd88ee0fba1fcc65307824b341fc53758a12489a9b3c41926cd4d2e112934aa6e71c6c33c52b988324ae29b8c09f01c14a7601e92b88ccb052401180c88bdb10c403583c90cca4a7420485270926166c27d85eca54710c41e485312545232632088c8a2db0e8c8b6536982524da29b7c2c1029d4db6034822525d54dae10c9340a6d30c9c0bb430f861e0dba9acc66326b14d9e01e922d23324ae28edc32723b54d96964867ca6c720b446a53618b2215229afc31926bb19ac100535b921a23ce4b288f2a5730efc31392b8a69b0f049a64131a462166c09884d88a0f4b3c3cf44f78a0e13da1ebc3bf07ad4d663fc879ea6af041403f535580e20c9c93952e78c7e4b9a9a9c65307f94d4631287b7251d4d3e0178080a69b14741ff534b862e46ca9a4c6270c9e1c7c33e53478ca64b22975c66b25d54d1635087df0db124b6429892d0cf94d0e4968852a4231c5490853418e4219f299fd24f0101214603d824f10a20a94484889aa53301cc94c533d909601ea279c4f30b35125e24b859aa6770f24039853d08114ce6084807aa42b170c90a53378ab2327a99ac3af035924ce4af8932a66718c4274875ea663011c04b495181c2216e4ae885a927f254449f532f849e18b4231930ca65b010c04b52e18c764b82995c19b02e54ca60238092a64f03c404c52e18a024b82457c971115e0d6a992c4e70ac54c8e3a0879ea64318dc35087250db94c7e42988b911ba151a98ec0d722454c6e02180928a2f010c04845138a26160428b43f1878e0fc298cc3fd262f038442f88d68b1716442c5853ea62b1a4430f82430df609da989c4632623093c60c530f8082046c04852ff808223ee08d809290db257443648cf8b2214fa464c3c7009a4bfa300c6010bfe17ec29092af05fe236c467878c85bf0b7c1b74565919213944af88fb0ac94c3634d86baa6170bac0a653098e8e1e82983c12302c14a6632f83c9085e4a6223dc3c90c76013421383ef07e211ec01484d10b354c1630b8028a607017404053018cb20ff297fc47d07dd4bf602d8080a5f717442cd51e98792197421791e8a5f3195c37852f78cae0ff297ac04901954bce02e83fca5e3017496e52ef8e8a0dba192c5d7100d0c7e18f832506dd25562fd91229237257c48d86088f1f19641e092af0a42236c3c788cf9212255241cc839119d253e4ae894ea5db493c03e40858d421b72041c08300020212975c31904094ba61df803307ad4b861e392e0a5874b0c36c52e78e821f7c3b752e584860dba927d24f11914b8e01992c0a5c30144970520d8cc24832970c43b07e14b7e0249226a5bb0f0432c851b07fd0fee1e0851d07f54b6e2fb856ea5b30054010864509fe0fc296bd2bf01014b5600a801f0a02052a969c4db0ae14b468da88d4a4cf198c3fc9267259f186438b452f8c4619fa295c52f0a56166a966d2c70cfd4b2e33f92c987fa) (ReplayFast.packedGroup 6 0x834886806f27094f46016810525a1491e92383fca5a710c485f92d326a30834886530f886242fc205841127a14b4602c92d0a5a74c3c969911ca61f10c410b90bea5a7082421890bf20f241d410d91510c7a4e1433081e703ca01bc16e825506de0c4c100927106954b4697b9247a48e01f229bc069261d10c629b8431044a447229bc537088217b294dc82910aa02e22f6c121013111162fa856e886314dc22284310a6e41e483a91510f7245548ac9241226611042f9929b227a103c2f6806121d615bc2b884fb090a4bea94dc069086245448ac85370be611043dc915520f241d48e085270a5a120494d859a8bdb01a4218915122b214dc2f984410f724554920913327ba08642f68121263643e401e92d125a648fa968c71926a2130c89e845b07fa4b441ea53e387aa466433e45ed886214dc83c907527c645443dc864f0ca645548ac91530bda44f29f1c537088b111411486970e6e45629f0c037049648e29efc03d059a07229eec5370c4e1894899924122a910c629b844108614b1e2078063259510c62188221221a4b1c16690f9279b01a49dc52c7a79a454410c92c700d24f660908092886310c4034932d21f24f6416882cd22aa443402293db8c8e079a9ecc069279a454410c8097258f011c0229133258e44329e6c43100d214dc83c9075088a08a49e68661265a443494f90f9041645541698d8e886314dc21893d922a211141148661253d4f6629b8431248244cc160806904324b1c9ed910ca58f189c01f843d039244f48f79351124a4b1c33d4431858201a4195915527ba443417b820b0c664f64114915108624ee6090931a887b00fc20781c923ee4a3a218c537081610c421e913d22664a3c01f93b912494f669ec932ca7bb01a49edc0450442025c9ecc4410a6d4f5e152924d0d054f560348096a79b08bc022806927094f1631e81e4a77b47bc492867c8a6f048429b52fb899a4bea2abc03f0c6a4f4c166853b91a220f40e44537a28a155c29b913d0a764ef488693c50056011c0218041226643e486e840d09ca092c9e453c5a28a155c29b913d277a4f149e69150a7a713941eb53cd80ce08a404853c5a21a14ec32984130c524f349e2911d0f7a19fc4928923236a47bc91d922f21f204a49b7913327a60b04167814f0a1645529e9c1c900020ff29e6c02b008e010c020913321f24374272824b279d4f16112938ca77b155c0228221271914ee104853b221a465e022938c8a77083c1059151241a447229bc55700ce45149de802b008e011402180412266443487c90dd04ca139412593cd279e45448cb85370a764f4c125863520f241d49e49239278a222c44790eb113247cc2408489020e0f642cd915316ae116c13685b3054a1c6426153cf841e10649e453cd881610cc9e4820f22a14ef62ab842d24694d4638f93bca58f193c9de4557a58e44f421692c7227a01ac2ab93c121b94b1e88093cd21d6017c2ab90dd0082451428e93cf00d24d4404a91510412089411086530826447488683ff0f7a18a496353d3841202629e8d1330c7625629e7c40b22021474875805f0886454432983ff11b624ac46a91b500d210e489988c521f2145c1048225245a1ef488e53cd8aae43740208065012244048a28209044244349e6840b044a08a488e91510f7a18a4216913d00c6147432983ff258f4b1c94753cd8aae437403293c18082024a2abd1450aae43ac9e08065279a4ca489953cd8132019405493c5279a092c110910ca79b024c60b93cb808a09929e4c6352472469c1eb53c5881a4ed29e0d1452202155c8758065278a102c21693c10886145c89e913322a243e4031851d0072194c95d92b8a78b102c8809145278a10b42218439227a15148a8913300c6147432980390c4e0ffc46a91b507aa02b45e453c5815208849e253858cc218f4102820303ce45b40f245578aae041c8809145085a44f42a29384a78f19240f34557820e02a48a285570a8a01ac0498045278b4434132824b15f5155e5828b0b0aae2c429e1c27b15f54f06023843901294efe32481e4906b20d446c53bd8912454a9ddc5d10a7d4ee68f781c8a76f0114048488d80ca024a435c86b11194ed6245913ca54300fc314867d124a46d48f783d52472116c12492a0a70348e41ea824927014dbe01f83d70392136c9b753b384ea4826333820689fb09d490444f389fa13ca9d8c4db058205329a6c06326994ebe335832723d94eb61cd83baa757178c458890c8bfb17f49ce531780c24bdc1369316a7530acc17753a78cd6080a9d2c2bb24b94e8e121861ea743114422c80ca81cb466434140e381ca001c071539f924a19e29cec26d0de14b2e329862725954e6e2ec81a2a733466433c5397996e155465351a18c5a027c01c824f017246841ea53958bba06c29c9c65b0c6e1c943485391874e0dba9c7c5dd035d4e360338090a717190436c53898c820fca9c3c2eb0a1915962b288c4a70b147458553838aaa2c2a9acc74126b14e0622d80cc925f1a84497537f828a04d29bec6250f7219fa9bdc63107ad4de628083f0a6ef17641d281a2906320c4070536b85660bc29b4c3fd258e1a0a5cbcb8702be2e5a9b1c4e5247d4d46114806901294cbe32e9322a59b17ec1ea483190be20c295dd2d107fd1a0e34185fb0d014abe9b183fca55b027c416529d9246))) (q (ReplayFast.packedGroup 6 0xc4969c62912b1454e01691228d03091c1b744878d4e091a17dc4892279003e8a992d3001e454417d90dd090e1a0488693578c52193c38f93bd27c14c3e016805926ad1a068a9800f22a21c7c34048d382520b9c0a746818d0245149c092a712564c3a340c8d327024a9c495848722a6003c8a8864f25a648a433e86812266188431287bd00a6455488e82e9043e079a9c0c48705f643749698431217e4cfe0858082a67b14cc21291c0a61f121c8a9800f22a2193c969867d24521884312913322aa10d427f907780a60fc2839c3fd22792566496807e8a5b46641ea4487801e45444ac9101090e4434314852c890f10c485f840b001e454420b913d083e451420e913320f241d432491f500a611bc23983f109de121c2cd4959801e454421890bf082e44f420f914510d719b48f5452d85f643740079151086242fc20b913d10d600b4969805b00f610c485f800f22a21074899841f228a105c89e840b05f6437401692d320f241d442691ef039201d429689590a4f1204293495988e613e41f592170c8a43e416991548a5b10c485f800f22a2105c89e840b2381149e29685270b3521ae21890bf020a4f9217dc00f22a24b4c21890bf05f6102c20b841f083a44f48a29133009a11dc4a891f507da18843058645221a136c28091eb22aa00c487c910105a6048c43581c88bfb116c1ea453b80924b7c37184db058214ec1eb42fb92b24b4c21890bf05f643ac02c808105f643ac8a9800f22a2193c969884b254e24ec495871f0bfa19f217dc2fb2769256617d913d086242fc0188033221a44cc324895188461bca47ec92b254e020a301c2e702910bee8a9800f22a2193c9698431217e017417d810307fa448c46d802b1256180a17dc431217e01748a9800f22a2193c96982fb009a44cc313936511a7003c8a8871f22a50bee21890bf00ba454c96982fb21d64bdc46e88db10a624ac0408603801e45449698431217e00c4019802f221a44cc87c864908ee1bcc1f984350a1645144a3915485f7028c21890bf05f600cc899847701950bee0079151086242fc02e91530c9e4b4c96b400fa5a610c485f800f05f6040c08590dd0916028c89e847b2266180c21f914511a6127406548d3886242fc019930f00960124469910d21f218d49e94603886242fc17d810b21ba11ec8998033001e122c89e930f25a6180c0258049221a43e431a88d327a60f5c8a284db0bea15c2469c431217e00cc987805d267d180e21890bf05f6042c86e847b226600cc007848b227a4c3c02e92d30c060202461c5f50ad5224e46988868c0710c485f82fb0216437423d91330066003c245913d261e028c08192d320f241d442691b523de01bc165910d0c6a4e0223dc63b086e1bca17dc00f25a610c485f907920ea11ec89e805d0c06102c9878415082243748a29133005a4b8487c88c3109a47bc330806f1126443412593e1038618cc166915505f64472461c431217e4374016807a8c07180c899915308f644f432b8431217e003c969907920ea01bc449910d0062448a449c05305951bd602888c28de701344ac4603a2a611ec89e8657086242fc96985ff8066448a24bc46b092b23ac2be447b8916003a17dc227253d0b2e11193848553125424b409d82224a2a007d153086242fc875805904da0424007911d059648ec42d8661044e038404e809f21ba0aa489e80752366080c189827704760bec02483b1823e032217dd0eb001e447421890bf22a60b2c113923b10b60164084826d01c2027c86e82a9227a46cc17c8075241a440443690f90246058428c88fc8597003c88e82c3086242fc084805925a64cf2161c431217e00ac018802f221a43e4116c22d0c7a0ac617381e6801f10c485f810925a6454c9e890dd001e00ac001803100664434899863d0562212c041840b12b10ac621890bf021209b402c8950801f4f4486e8431217e04248a9826d00b24b4c9fd884d109647bc91d893b0cc20aa489e842b001e180c38c920f221a0044050915485534c3c97b40a1859e4fda008c6390d1d003e8a9907720e64b4c1368431217e04249e8805927f62134425893b109e226442d80e301c2004400780a105521c64215809d23de437483c90750b960e643f9897300ea483c8868487090211ec899863503920b2c161889c855347bc15282a90c060dcc1d885cb0fe625cc4bb8893113a221412982c3032e072417d85ff0561180e37986030de94f4621890bf0212454c136805925a600b404f93d127f710c403d90bea7f318d41ea53f78c6607229fac65727e710441fe53ed88a61aa29f4c2b3065122ae455833c90d721ac0a153e789ca4f22987c431217e4c3c208804d22654d4632f8427253d4b4e21890bf25a64f9c8a893e927da43740259350a7e318f434a53ef883645129f6d3e722a200ac00a8209086242fc10b820d021644748868661241a013c31e8205220243e417c805b024601f4425886d02c2146447e913d0a3a451421f8694a7d710fc34b53e5891643aa217c65f085e1a529e8c95110954b4e8a98431217e4b4c86e93d127ca4fa69f4910d0c7a102c10486610d294fa6218820d217d4f4621890bf27a244f49f28431217e4d44104907920ea01d49c253e78862086c85f53dd8cda080a9e8c431217e4f4487593dd27cb086c8a853dd841210c485f907920ea) (q (ReplayFast.packedGroup 6 0x194c955867ca98f0dac1308f2b030a061c79794c700520824107861103ca3c42531c185030e298c01454c78c9e188c38c8185030e00a41e383c91e323c74207867d124648eca6894c729ab093478854d1830a061ca68820904363b2402294d3805218440f254d1830e06149018f190c9e533c01483c90c223c740f2840f04424bcc76454cf830e06149018f1900560114764841d0cfa533649592a7299702048ac805d1e0e53262458f1ca98f0f2478e840f094e299a2bac5b90ae920d628d883525b9078e17481e2a98b02d40c654c3879a0f242a054c18c8218fc28648bf870e0c0c1d988a9117d52fe0b3816d005152f62e187cb02fe169445854bb8a8a15242668570a97313342b4850ea96f090413b54b58d8e1af430f54b38ec61da430f54b18b86504ca57d2130bc552b630a860b0ee952ae365847ea9531694a4c54138726504aa53c5a5293252968d685e2a9471694a4c94a1a35a1792433c867122d527e0cc949da3a2178aa4dc96f22be0e64a4381990dca035424d53618ba24d8424d5291899a17442018569237a15043bd8155252152661bf80ab031902163948084a8ab1f24a2a54978b5a25a4a36549581e21c1c13b49158b4220fc48a480f901e524e3829490a8ab51543ed549187562012a3fc5b528fd523e2d18902a91b135409a548b80de07faa44c6e9290f0e642e587f4a90b19cc3e354838ba6487216dc37903820ce416d548188b2029aa1cc137287141e640c87e7236e18fc83c86dca8ff20648db52cf8c2a4b3aa3ec5ad0fb551ee1758770a4df1f2c3bf82af24de1fcaa3cc1ed03ee0d224abc957123151de06a91e4a8eb175c90e54738c86078a44fc8a9113d1fc637487f0a8e3167c2ad85dea827170ca09546f87ea126aa36c6b90b5a1f72a35c5ad122951a626385510a49519e35587ea81d3116407480a6a8cb1b2435f861ea893171ca245463871a1fcaa30c96d2839517e1be875d0fb1515e0609456a8b708ec078871528b5517611d945b875609daa2cc6e90fe9515e05d8028a8ab22cc4b554538b96505245cc8b908c949ae93587f2910722a444148158b6a2052a28c6670401513e38283ab00de09da896c77f0fe644b43e0544d92de1fd2a25c4d1026923d643e88f492b7211c4ad4815902a50d2a24c77d0fe5511e12e864303cd51160e6944128871f7c12f5441839a0bc2a1fc4cd0a8150f69358304a877156c3ad87c29a07240c68154398e9a0bcaa1bc06f005150d636691b6a8671b3c0628260a86303c4938542f8aaa15caa16c3990fe645740cc542b8d560982a14c77f0f163ad2a13c97322c2240aa12c36504bd508e1af825ea84316a43aa87d8a83f15e4235541d8eaa2462a0dd1890fb144b642089748a9f0f442a7912ca8330e7413b44f189e2166aa0bc78b0fe550561c994138efe1fca24ac49508c95046a0884668b4f0de42d380b5031f05040c7541191d621e245cc8b912d5503e32381e2a80f1d548a1496992d223ac235540384ba08fc36c522180a248829fdc63f0ee2186436c53ef8a061b7a0f0c04f03c14ec60aa877b06514dee31a93e0a347139401e91a307ad4dbe31e9339808a0792455c0a1059e22aa95cc6392219456602c9338a2ab4f7c4448082a2a300fc05091a7258144f69f0810b24a144ce03793b2a23b00c4085925127a1443632d872b0d2144063968692a1f300bc9a7924f257143ae274937a84e7040c891400f801e124413950dd8c9210d437944fd80de13f285fc2c1039141e630c8774a0ef0f5c9d881c8a0e711dc90b4431805e106c9e943fb859a070a17dc64920ed0b0e396877284e710c485f90eb00b2003c084915905f645441fd911d0586089ca07915504e643e448f910d0c7a258a48fc20d0c660b4ca01427385f645441fd911d086242fc116910d041a09ca116c04f045909ce17d915107f6447411382c322b210c485f90eb02120164139888f254e01fc205869684e7003c8ac82fb22a20fec88e940f22aa18cc161923927c2437402482fb22a20fec88e822722b2003c83c9075180e09fc5fa827304de247c1b743fb85f645448ac8431217e43ac084800f0cce016410b913d221a00c49fd884d236a47bc050915526de44041fd907322660b04166863521f24fbc0a6536f85f6454421890bf042e44f4886803121d6016408493fb109a47bc05091550c7246d48ac800f0cce41cc16082cd21f204a4347840b26de43749f08635086e44ca9b7d407009244cc8a2c63526dd44f617d915122b2003c31e822312c50fee21890bf042e18ec0848059006241cc16693fb059e43e4425915525c2142c028923b228a0fc4205842707f644f2a07c639044e258aa06c22303cd4fbe21890bf0066136c28193ef07ad502e1b794098e8a0afaa03c0490a160542839c431217e085c018810900b201ec42691ef01424554425923b039217ec31a9133002210c485f8059084e102c83953e5840645b410242fba7ca0bec21890bf043643ac0848af909522ff2a02c071062e08129f2c431217e105c9f2913ca8070724a00c88f254e01ea9fbc04f0c8e0bb40f342fb801e4fdc17d5379884a4de29ffc10922454ff608485fea7ef10c485f84170ca643ac02c8109257e08242188083217d4f96244800ea7a318a49f053b58c92014c1f95159801e1cbc8ac538584962cea9c0c653082e) (ReplayFast.packedGroup 6 0x21461b58361036609dc1338a6304c216640c28587030e480c23f885102163cbca6891df0d361c7478e865700ba1bc41fe88db128521460278187030a480c133802b1be637dc38e933510a25342a73cf9b1fbe535e18b9296a9a33c6420894c8a66b1c740c38185240601fc426884b109e46d491d8899054a093c78c8f090c5a10c48758f211e62534479382230cc24c4e21f929e9bef099c797900f049e118c6b381d303d6087c1118de91bee3fc482d832f0e4210749eb4df3830e0614901805d299253cc38e824f054a225c499894114cb122c7ff42ab805616642c785870b2a53547888fcf02161c74152889b254e539c03d41b3a6264cd40d982ab14ca3b641b5826114c6535c38e94d5030e060ca76884f113253dc6f98f40a93f1714a4f54ed821600ac2cc858f0b0e16548ac807b1e82539e02e848b2495533e9a1807e85573b64104821b040619847e341b3a66a06cc104820d041e080c3308eec8367299499a836b04c2298c98994d70e3a53540c38183038e222c44c94f7036637cc76641b394ca0dac1308a632626535ca6a871d038e222c44c94f702160aac08594d506d609840c3818329ce533c1d78183095e06cc2fc8f68a9cf2d741d78183095a06c26f9c1190201299699a836b04c2298c98994d70e3a53542c3858f0b3216544ae8f111d920834a73869b0e3a3c44317802b041a48e48f78925111e4a9c443886d0372006c1b394ed1e4e198411382071e2a299478c83bf1be620ac39d861f0c721a2479882f1059e37b26f9c6571e3a122c8ac8f0694cb3c5478881b900360d9c028863b1e120bbc30f82cd0e7629946e9882b0caa1bb479a87931be553b6327867d0816107420b841f1e323c747908051267a47048dd8f091e1a146417c805b260d539e1b58261030e060c6ae8d6f04da3c1ca67c4af02014cd61b5826114c64c4ca6b94d529ce3c4499a8209041e533c79353358c5e1c7401581832472222c44c94e31e0e09b415282a302064cd2a71c1870306538aa73c5870b32298c023847f06d6098498994d70e3a53540c3818329ce53b40e3888b126a22644a094f729c63d22a7bc26d020e0a92a76c047030e060c7dd84631bb2359c136808902023d02a73c0470e3a53b47dd84631bb2539c70554ed8412011c1078c1908c6533c80354d7a9aa16642c38f2f1f9e53b4a7b8ef5008e11fc80784631ace083ca6b54f7a9da3cbc015810b041a2cec0e3888f254e04648ac8f5ca9db3cbc0158209038e223c95394ed008e3bd408594f5841216642c785870b2a456403d8f5f00ba53ce245902ea9df02e4003807aa9db3cbc2cc858729d711fc80794c788c63062989c36b04c216640c28587030e480c23f94c7201e4c4c79754d7a0b6533e3308202a98f161c2cc8187030a480c23f8a63008a0dac130871d298e535c78c8ec90c5a080c32686611e4e086ca6754d78e3a093ca6b84631bb2382c6b394e7850612bc5aa54d7849e1c74770810b040619b43308fff200e105c10d8d651ade12fc59d54c7809e01140c38185240600ac0e994c729ae3b841048187030a480c10f82231fbe401c32794db12e253769a1933ea9b70d841b3840b082e107c7ff90032376470433691eb29b314c419454d7849e118c316894119e237a449b91f307aa0f640a08ed1044610747c154c784121c740c3818524063c6431682231e4e193ca674a6386d609842cc81850b0e061ca6c8a63037e480ca69802908fe535c1e48f2b20d6402c81586570072082411082231de2415c085841100ba01fc38f93432451298ea6c836b04c206141b0818729da5354a738a6304ee00a4a6d94dd1e5e1c7453994c71e4e1cdc79b54dd941e02b408c8992a9b753545078f2b1f9602b4059899329ba415c08b94db041a3bc2531d4d5030a061c0c18a6329d653bc8358fcb04da00dc7ac81010052040c30b94dd0406415c10494daa9df539c23194ef0b3206142c78187005253c61e4849aa9df06140c38183020212bc01483c714e61c7480754eb94c606140c381831e563cbc38e826d1e0e040401484af14e55356a7594d51e5553b62cc81850b0e061c23f83c7005153ae125824f1f9553661b5826129b1534e0c2818729a553a61c583b2a9cf06140c38a6d0051538e08b8100a9b316640c28587030e00a41e383c90c2211fca6c8f2b201640ac01c94e31f960794104822104463bc482b810b083a53963299122a9c70f1c80580390c22199c1258a6d141e02b4a6e90570e5a536c104820d0d26110c77854db878e402c31a824b00720f248158a4904523bc420894daa9bb264c1e4902b078e402c207820f123a299c524888f011e4a9c778805d00fd53662c38599078e11fc1e494d7049a18bc53694d91e323c7401f94dd1e4e1c84329840f29c3083ca6fd3bd123953762c38599078e11fc1268a6d29b23c6401f83c91e3a18bc30886670e5a29cc3588f3714ea1fac8868011041208a420592391d92223c02e92a8a9b30934317861107920f1c3338587006e118c7ff94d9200e1cb453986b1203a29d43f5910d00220824114840b1dc2536e02e913ca9b309341e3872114e61cbc80e54d78c220f241e394d7049e29b45078463015a3eec7ff899303ca08841118ee1200e105c3908a67097e29caa6bcf191e3a3c4431681e5041208841118ec91e4e00cc20e805d0e42)))) (q (q (ReplayFast.packedGroup 6 0x132653181b305560dac13093111261113e155836b04c2298c0d98e0d1d8a152c498824f005616640be85870306383c1e783bf0c5a118c23f8a6919e235342fa84911c123b342e285a50bc2027c083890b0172215442c848911963b941ec910d1052132445a869d089d383e1b5826114c606cc1558e0d1262093c01589431dc206fc0dc8051086a3b440e584891dca0f0488684911d9a027c0838e0ea21b01847c7c4911d993dce104820f1dda1cb49f541cb8c5e093c0e381cb0412083c16986671dda4a7c77c4e0f9da20d9c443888b1052216405b813b0272306c60884ff05e938360c18121127317d40d7493180563b24023804500863c64a6a8f1112623c9c49c865b08861cb400849399e123c4478c858706ce165479882f50a2a24e2498c62d0e42083c48e91ef124a122478e840f0ca619f2155c1b3055624c4532c4891e3924c615581b314c600ac2488f0702122564793865b1262299420884151e323c84396890894cb00ac08489591e4e017403f884d236a47bc706822314c93836788862f1c1929960158185030e480c0278f191e1218b421890eb1e424c4c79849319e4e298c00d836b04c20d84104820d042e3c4449882030c7a2992706d4d524723c42155c1b314c600ac08582ab1c1a383c4ac84911ea9256602e87210c46086c20b865312b1383e02e810b005624b4707900700a63f1c1069401038d383e085841110a124b639086230436105c329892d261d38360158489204e086c706884d092245647a64e0d8c4616640c2858f0b0e16540c391b523de071c92592031ffe118c20e83d4907b223c953933e85570aac106862f27c2223c95381b314c600ac244883d227a4c3c02e8b5989223d3241ec72d107a083431793e1111e4a9c32d810b00562d646f9c05d00f537ae2488f4896b3161c3f5820d0c5e4f8444791f3049e00ac1b5826120662d642cc8587121211fc7ff846307b238343aa8e0e96b340cc0df858706ce1654811841b1ffe014417a8f7b0a220b4c2738dea907b083431793e1111e4a9c44588590216093c01594ef005620f4161c65b058520f6231862f0cb61cb4008820d081610ac89e805d1ffd0aae12781b314c60dac1308599030a161c0c382ab042e20f45ac92030c7a11fc6b3910d08c640725acc65b0406099c10b832b0216093c1b394ed1fb6213c95c889905e235c415083371abd20f615581b30cb6042c1278a630056088c2488f41013e1cb441e884d10ae02e423187731f7520f610b802b22b10aae1558223044e3eda155c1b30cb6042c1278a6300360dac130836109fa080c41e863d0556299630c931490a3118c8d0483d86d609842c785951f6e48349758f951fae1cb49f58fc30a86147c60e42ab89fa196c00d8185030e480c31e925503c63d147ef84632342102c34a41e386ce165497581e28367298c00d836b04c216642c7858706ce16544ae82ab041220f4106821b042e24c40d98fcf20b621447f8493186ce16547888f271e2a214631e866125d637ca0d9c5870b32298c2c7859512ba0dac1b081b30556082441e820d0436085c428847f04ee00ac00d8261021624c45ac846314c92d6612780f116a924c649890070c5a25042318411126f24dc8f983d49263195c1e0824f0d3619845ac8fb71fbe18f4316894108c6187c4988a690e7620aa5acc66106ce165490692eb16b218f46f9c61f03c7078c3a54b598b1e0fd42ca85491f763e547eb84630a42381a428c01b06ce16540298fc716b23eda41ec2ab0412161c2c785990b2a2574531801b06ce20f442883cf1286083c1058eed1dba2d66330863b25d6187c3a58437253d214641e8ec906d6098453181b310a21c7434d82671dc22504498893b25f237ca41ec36b06c206cc13b811514c60114a6a85870b32011c23f836b04c20aac428858f0b2a20f44a18f19041e082c8038fdf26da483494990171f36400c2a1851f19ea381c0568b58907b0dac1b081b314c60114a6a85870b32011c23f80430e3a1a6c1558267005609842c78595107a3c444a0893112761bc432b91df249520f638e82090b0e0d9c2ca820f041620f42318f271e123c542218661253e4a4c798851105ea24e627482d31bd520f6316869b19e21aec4988937127224ec8f9883d0de20f640e5864d0caa05041028f7306323e3a428c5990b0e3cbc77a824f008e53aa155c1b314c600ac1558851128609343179239110e24ec99a8ef5008e403a99ac26706d60d8434d871d0de2195c6f9804723be3ffa6f9c36b06c2477c772485186d60984133885106c209dc2cc8587079e11fc6f993350d361c74a648ec9128224c48ef893b25f23b92a64c5870b320f3c23f810303060114a6a8f1108c6382c25581aea66b3bd40228fce9be718b4015824d2472221c445893b126a37cca638f2e9be71a6c38e86f11282195ca6448518056214438e8df31d92011c0228f1929aa3c4431682a5247237de8f788969be71c7412782a5112e24cc8f78941038e250e4a18053008e3b624a1cee1008a3eea428c5990b0e3cbc77a824f008e11fc80784631ace02245aa42ab86d60d840d9827704ce298c015885129aa0aac3179239110e222c49d889912860a9438c87210e3a416c7978661091640bc02e913d082a10448248909201d250e1b5836104ce042c79791df0d361c7437886571e39) (q (ReplayFast.packedGroup 6 0xb410d824b27a244749ab888b111e47bc003805d10b24a9c49280b90d06116c38c86dd266a1a84817483d8436152c045836b030a061c3de87b70f6241ec901825d1e6a20f47988ff51fa644749ab805920fe3d8418c93b29e6b086c79a8fd7223a4d5c02e8059210640dc24c8f64907b061c0c29203078e086c41e92e71e6e3f6c9ab91a0907b061c0c292030436423479b883d1fb542363ef8735211945d618d8170907b20f49e8508d878e06140c391750c1941ee2c385951fbe404c80e908d202d3e3e2a5808b079e3e3c3de87b70f624c0c10d907aa607161c2ca8edd1df23c0477e908d8c7e4b9c3a087df28f6143a83dc08b1f1e1ec43db87bd0a9600cc83d930b236a24949a493352606423481952f98cce19ac841508d8b1e1654817903720761fe43a0916ea0f700cc3d887b70c4e213495391b512560f5c9a484db0aa24c9c989865320f60f2497c87272122468484652f98066189c1eb84db20f60f2497c5313a54e24ac0198627109a46d41eb84db109648ec91493110e324c4c83d5327a106421c973907ea6270f24953892b269221348da862725f14c4602e83fe9f1f4c4c10d9311109a4a9c8da892b0d063e3c9165311a626086c9888627261646d449293491bb24a3c99393351e3a40bc81b930f063244cc7a653358912122c797930f1eb94c9e7f884891fc54c2e10d80330c4e23141eb92c109b64c2c78a810b261e01fc7a2805d09163f8a985d33f1e124c2c7985315830a013c0a55313a622189c7648edd00724c4c104820f1db24c5446292c11da24fdc77c5315a5d63bf432888c7236a48ec49286790e3e3bd433394051daa4d349825313a626193432786511dea3bf418c92eb040e44cc10f82671d9a3b64083824b27a24f5c44791f31f1d4c4e01c8627030a19fc9b389251da246d48f783d725824dec26d8ef91db20bac0278150a623189c0c28219262219fc9b38925125646d48f792a726263b24768803926f60f5c9608ed909b63be402782ed02a14c4610c864f0ca64c54426931126264c1298ac653043206140c391b523de23147c7868312564a9c9898ec91dca3b449bd8ed9009e0f24014531380664cfca6553119dea4cfc7974f8f8ca6194432786270cde1c647c792f91dea4c162448ee4a5f300cc97183d507ae116c26d907b25f2122483f52f98c7e468484193452121468631f874125ce421c886c6a124a941ee81b903b25ce40ca7c7c54b1c162aaa707c1af0bf20eea705c3c70792111a6f9c1850b0e16540a593870291376e32089089bb319443d8867e9a9b19b4101836b06c2477a534c185030614cc0b94a6383b20972498c641086a242623a83ee8d3b0174264c2110101113e0c28187260910ee25281ae838710fc0e142ab8c6e1ccc21f868e838718dc392868e836710ec34a408b94c600ac1b582610b32161c0458f2b036611fc80581c31de2011402194d51f963e1c155844f0886110482b904509ca4f3a227d02b008601142278f59022e13245a98cef015a37f2264cf871f960d9c206840f208a415c94982291fda0bbc10582cd1abd113e8158107089e072e20681ca889f04845a942ab89120aaa219c48b1eb10aae0458a6303863bc40228fcb06d609840d9900b1e5610cc9bd888b10b200aca6a80431f0e41ac15583610b0e165424591df1eb238341368cf10a1e0f446ed443386d60d84104820f20ae19841018433264e09da155d3c909ca072e70690448387022c1b5826114c606cc8058f2b0056042c15590570386072c20e82c3843653920e1c08b06d6098453181b3201600ac79581c31f96013c1559057083a086c7c3810b1eb2016498790f9254e4114495934920d60b0c244912320550b0e328865320ea40ac298842923810aae80581c31f9618f411186610d221cdc83d41c3841a4dec44792a7267e456420882aa83673cac0158053008e0144a6a8fcb1de23e1c106810b0366070c1619045084e3ea42279057267e105c99e902a889f00ac2138fa9253237cc815442780b601ea161d33f22b21054155cf590397122c81541c39e56083442691ef2472070c9e883fb0c4218cc16090571fda41bc1559045039640ac1139350855713fc1f594ad0dbe242439b92188397105460b41b3808e3bc408580531f96083401583e307c206cc426884b23de48ec91c81c327a218cc160905720de109c21d902b208a4bc43ba874120e906ce20580828117298c1b582610b32161c0d982ab1262113c0e5804708fe1324045808d0d3a250c8018443085a401c1618ffe8d3b093c2318b551ace0a0c14e8dd90e0e382a264c587008e166423f8931049e531c2ca8587008e010c287802b1286400c7bb81b9049e12247ff82c3200e1cb426481c704121a5a264c3c1110e222c42c812109223d2404f810700c202dc5ab813b10510b0e3178721041e194c209869c8397113c1b5826114c606cc155893100563ba426484891dca29a423189431dc218bc0288ed1039647bc49282c31dda1c841078653082619f2534c2ab0366298c1b582611262113c26484891dca3ba4127802b14d2250c77080511da2072c44588591f1e33c604f8107017129a62cc8587079e103423f8dfc8993298c0d982ab06d6098449885990b0e29a41e7846308fe1322534c40b12863b84317843708463bb47728721041e194c34ed3bd038d) (ReplayFast.packedGroup 6 0xd9c016810b054a02dc7e79049201e092c9e8864108ea48841f5888f1f1613fc953907f05ea53d4161c2d31abd02de245821b0e3e225c05b8fc305863d4244bc71f1f760b0c7a440b78e3e122c10d83670c8224c423a805107d613fc17a80b71ede3cf4161c24b27a237dca7b40b78e3e0dac1b0848b04ee042c016821b016e092c7a0809f00b209b452f80b51c52225c1614a5f963212bc6804897816a04e453e8a7f105902de38f810b005a086c44b885723de29947a0809f00b209b405b8a5f14c2374c09c882c912f042c016884d112e109ca7b933d1e7d0a96085802d043616642c785870b2a492c7ff902f2046092c31493d10c8211d41f5871f0c9e222c44791ef09fe2264953892520660a94213867b0f56099c7cf9355206d29a61b5883d04ba001c205808b06ce3b2477a8ed90e3e092c10793d111162264a7b8ecd09163b94209840f1dd23b84320893108ea01441f58ed109fe3be417a82d31e021cd46f6483d800e0dac0c28361030e480c41e8ec91dea3b8438f840f1dca122c7668277020e09b45348a8384124f72534c187030a0f240148a691b062dc468081cf1bbe02d42518e3694d3061c0c283c9005212bc2508b3d16322db40e7897d816a2d3241ec187030a480c1b583610436107420b8f19201e3ffc085871f079200a424582771e9220f413684af167a087ca6d483d809e3ddc085802d201e0dac1b082771e92027c02c826d150a360c6808a8303a638bc09c882d0587213403d4007800e20f410d8b53058600b4085897d14d253945c84a6992fa20f40038b530586061c0c2920316d60f24014804f0216086c1b583610916477c534884b254e21b44958f350852420c7ae80590cda47048f585191f59420e38f93491c6609b47a44fad9f163eb4091816105f2081a79ad0492692400a700c05900b63d448f58f3e94d300b4987807f1ea2016c5348f3e9723061c0c29203043640bc7ff94dd269125f641e800716a60b0c085802d030e0614901808b0c862dac10d86a117223f6c1df8627092212247a6809f00b24c3c426884b236a215c42d83d707aa038426d845b04ce1b7433382030492073c0e680b7005205447bd813b028225f44164b91907a001c5a982c302164b9a161c187030a480c7908f1917220b0c7974b91830e06149018f190066189c10d871f0c9e4d245c889231e3a346691d92f2858700cc1614b53907a346438f8b531e223cbc01882c389123c7470082c29e1b3c64741c6411e693806248907a96a7346438f883d0436001c016810b2606086c2cc858f0b0e1654700848916a63f3c88e805902323d7a68ccb6b107a086c003808b260a00b4085908d21063464700cf0d1f8534661b5825d091210a45a98d191c0202d42518e82a11b194c02e908d00fe3f0c953892b0cfa48a431086251f763f4c21a8475261713fc1f5530584363c84788862900622e4478e865300ba4d925c8c21b09123cbc5a9864f020619f49a18b90a6075394841c21b0cde16642c785870b2a492c88e935700b2016c8178f4d1f3e13f49d983170465405e7ff908d1f753c3610d911d26ae016482484991ea12e4603f805b14d23c325b5c719107a001c045872916d62e44841901720f5420e04587290e32086c2cc858f0b0e165484191a125ce492c9ab902ea5cf00b416151a19e223c74846c05d2701420e0458729043606140c3920321063c647978f1d00664d2402e94cea107061c0c292030e32086c846900f205e194c841508d830e061490187190436193c8418fff1f1e405c7a45083805a48a449592a7261e01fc02e90171e992e4610d8185030e3c848249023005a042c327935700ba3f0c03f9203254e400c495922896d7022c3948719107a086c0038185030e2dac79090490c9e4d5c7e19203200648a449592a7261e122c7a84b6b81161ca42578b53891610a41b5836106ce09dc83d8b4316d619b410391c123d614c4194821f068609745c8827b16a541ee084810b1e0d20f6003836b06c23b24774883d1dea41ec841901708523b3413b810704da12bc5b55083a0f620f477a871f000e3ba4214848b1dea0dac1b08ecd04ee09b4719507b907a3bd40038ee91d923b947c78ecd202f060c7fac11912713e3e04f8107262d20f6764883d0412086476e8667040613f4975940504ce3b3477e8ed5013e041c328805f09124c64772483d81163c0441e8ee11d9200e42448ee50ca63d947c78efc82e714640b94f8f8ca61c9c3508627092237ac76687ab00c23be41fe863f0fbe235436c91b50bf93d9639386a10cc61fe424887171d9a099c04f810700c24c626f5c491259601847664a65841e4f4241ecec901160dac0c281872406097476c820f26ae3bd4350883d0e4e3c0241ec64108ea1b72003c08b06d606140c38f8f000e3b2477086412406097476c820f27a24d5c8f78ef5124a1a8441e87b71df23c043ef87270db520f60c3818524063b641078629251e4c12003c21b107a001c78c8a652416403c80e8deb109648ec7b28fdb89123ffa7b2c65325e2251c9889017202614649ac4deba61e37aa532c21b29b9001e10d808b06d606140c3920304ba001c7888031299a29927b0c0510dc529960c3818524063c44314920b251e299479740078c82001c0c381852406190410d933f254e24ac9058fcf1e6b11d404240078216))) (q (ReplayFast.packedGroup 6 0x15940f681fb04ee336c39480e110be235c20085470ca6102c6eeceed1a9b18dc3494cdb8a3a3b241b58b6f84c23bc41278c1c90ab3a0c770840d1daa14742a5858f0b2a0fd42a08dff10aa4c84223485588b611d47708039081a33c442a88592476232c96683fe8acb163c1fa80d50b32126c00380711daa14742a5858f0b2a0fd42a0808916de15947768413095238c22b2c54b0b1e16541fa800700e2150476a851d19fe02245b78ec906d61cb425484a3241e38d412e80b51bb902260448565020e04247644565800e15940378f069287060c49c4603830a00bc5b886031e1115960448007021608ae0378ecc811f1ccc348408980d2001e00380890882022c4848565011e02341b583610b0e16540c181ad035e12ec25885f9077608ac6f9834504ba143c66d4089800e02240908df68113022c1b580071286011412e89090aca022402183610b0e16540c18e0d035a06bc2fc850f07760d142558cdba0f218325abccdb16ae103c20c902299b73ffc803841320052d5e83d902692874f6400349098c82011c21c89088acb15941b5800720fe011412e8b571286010c0158e0d0242336c7848f771efe092c53284191676334c44780ad23e64fe266dc5950b0e010c287804517e63c641258f2109ca30024a1c043008a01dc2c3859512863c447b78e0d02423f0c28784e51ad2336c0558b448acb001c83f8043008a2d5c82481830432083c7ae8fb71ede4bac7eb8d4d1c1a04847e181af0f6217742b24d4d9a9a41da83fc007012204840035077841e3d742078fbea0cf186c30884bf096a1b727b2c4b5131d2d5e0038f652092401c83390771e4e001c2488f55020e022c394836b030a161c2ca81871c1a048428b90410a1e3e0c2728b9f13460a440148b57008a097283dc40d208141de8248f27000e12447aa8107024241ea833d07720cd41ee8248f27000e0dac0c28187131e00a4022825d270a3f1a833c36b06c209dc8335077800e045c0c181af094a0262833c0070b32163ca7193dd09354126003808b0c6e1ccc22186610d253d76803820f1f753c667ae8f189fb716642c785870b2a3c74125924a9ecb06140c383c7008e00a27aec24b1f753cc678087df1df102de31b8725016d255603f884d236a25541ea4a83844e4e4a3b9c84d236a47bc83b443b8b9650b20b9c48b1ea9001e003843b1dda1dcc1b5817306c2122c13b8a831e4e3d5404f905b04da0164085802d01c2217c42791588ee7001c21d8eed1e4e042c016817320b6022c0c28187204e195c3b9905b204e195c776810b005a401c2088f309e7f085c7f44f3180ba491a71bd4d71f491dce1e38641240611d40148fc700a208343b98e2b208210548914e2b886a4c2a3b9cf831f8e0174085802d123e417a21dc43b02e616642c787730cbe126a3b9c43b06d605cc3b9825d01161ccc31b8dd3030a061c1e4842b0052073c3494b6b805a00cc78c443b86d61dcc12e808b0e66060c08c843b241d1dce3b98b6b1bef060c24f81ae9ba716642c7849a96d7128c3b9c08b0e6618dc36e86131bee022c399863703c6022c39985871ba6061c0c286370dba186c014877306ce165402a82f116d610fc286814c9c53195c8914df7844e1a426e9c08b0e6618dc36e86130d220d845b5808b0e6618343ef81831ba612f411383bb0361374e04587330c1a1f7c113836103060eec0d64b6b81161ccc31b86dd0c261a3a3b9c7330c6e11d436e86130ee52a161688e2a83c71984542417381161ca40b98b6b03c5360e205868e9a03340420a8411200534067ff841b20452dc6018802d1e212dae31b80850cb612743474a69841a4dea0f1c08b02e63a0c0038f271dda401c016810b03c629a47e3937b0c6a223c9538b53227a4c3c02e8b6a96a710446c14a699dda1ca43218a6916a6017402c8b6ba04e12647aa4b538c86021422d81e31d06401c03f884d236a0f542fd84892246409a0f1c6a10412083410b8fc71fd2199c32194d303c6006c30f417381161ca4003836b030a061c124825d0c86480c5348b5316d63c9c803802d021605cc8208b710412085c6808fe920c6199c27e8205280a3d5417c8fa500b2147c03e884d109646d443692c1260e417c9fb8f8296e30924394864314d205cc0c381852406401c1df810b005a374c244902700ba2dc403f82671096124442d93711ea9374e82090631722360e24490269723017492492f082e7061c0c29203200e199c244902700ba042c0168b9120c619640b9820909fa080c7aa8267013e4c620b9c65900ba06140c1807f109648ec490931102e63e925c8c489204e0efc3948d0117220ebc83387f90be62092680c209042e4bac7f44b9180ba042c016807f16e2213c133889905412dc6016805d00fe212c42d923b109a12447aa91230a8e027c06f8607105a4d540ac8fa496d7196c045872906d609743218a8496a7001c045836b04ba3bb432d86430e522a16111869094fb3bf47b28f0094d3061c0c292030816122453480b71dd929a62058a69082202dc8134a698816401c05bc65b0d1d001e045836b030a061c00380b7112e480c12e8e82912f122441e841d082e3f6a41ecee5081e3b8205bc0070816022c1b5883d04ba29a420f841d082e02dc7908f111e323c74018864108ea48841f5848b1e1213fc83d8f071e62016448f40b78436) (q (ReplayFast.packedGroup 6 0x9cc82b84431de210ac815805d0762402c019843f208a18f4205818720de4b8c46388d12476214c97890750cba1cb47c3934f00fa082408186910966032c044472d839610fc1d885950b0e143498a42738762072c2c3859504e63bc4220872d0a1a4c540e582731de21104822872d20de1edc1d8900b09c616542c3850d085a40ac3298627081606140c38f87007a4f4c463923b269a3ea40338acb00511cb60e582731de210b48158653088241141d8900b0c4e102c04d8fed0f7a1cb47c393672346082428d851d20ea476c7d4472d830a0bb40a442739b46086c0e580770cde0ec41fa84470ca6402c019840b04e6250a1d8c3b11e56047c5b743b1839610e4778843720ae086c0e584391de200b4211902b00ba10dc82b865308164b5a0e5c72d0396402c1d8805700de01d40348f5920563bc420b841520ae411423d863b0cc24b8496c8f2b1f0e41bc01681050366088c48f8fca8e5b0ec40c1872d107a3bc4037807500e23d648158fa91336040c08f8f2b005a4c3c04f884d109648ec5f083c100ae2cc4416860722452cc60ac854693370ec403a902b078201c47d4806f1eb220f4778872d0396402c02b818316de3cac0168105261e027c598899b168621340f8882d02ae2e1a41ec06907611cb6104872d0bda3bc2396c21b20ae072c80583b1002a11ec104836b04c208349e28fca83970ec402b8015039601bc0348f591de20424396821b041a085c82b8fcb1fda18f441e940c8e5b0ec40348ef1006601bc7ac810900ea40ac0e58057002a0dac0c3807f109a212c8da91ef24764bdc8358ddf0bf6194c1ea905708b61cb49078fcb04be48e406894d49bbf0ec403a902b00de3d640e5806927fa3bc26eec5412561072e0e58ef1082240ac1d88021002a21520e5c3b100d6072c81543b18762022a430c6451c550ec608f83b120ae2dbc805862710c240ac244906b1bba00ac020804b1de23f2c20e82151bbe0f5422d8a7c9bbf2dbc80591b5124a4d226eec8611b4740ac66dc3c910a92dbe026847724bd21861d8905714fa11dc805840f14fa11dc805845b0762415c43093c11de121863138653006621841ea4a7d86d6061c06580cf0096097a430c05d118e48ec9f943b181160ec4778886111350ec61d8836b06c2198410191df07621984045847b201640ac208811f14fa08349f88fca94fb0dac0c281871686293c014804b04be359406782970942368a1d8c08b08f6402c019820907623e1c1118fcb0c6a089c7f693df110e223c91d92a722b23d642458491205641ac02e93f487630dac0c280490762097c0e681488763061c1d8443188f6402c31a8033030e0324067804908b63e1c9fc8431082241148f4902a91370474020809490c30dac0c3822f000e097c08e8041019121560c2818700ea00a2428c635007e494491c483d806608b41748f8720de4bb4875478f843a020a39dc5cb0331117e2d883830fb50b0e0af878b1f610a9e20e841f20050a8603a93dc84574684793417d800e08ac003817d00ea3b920a1d1f1028507ee21587330d1d05f60be8209054209b477a81fb1dd20fd41e08ec9013e0224003801506d60d9c153821f04463b7477682c30c9224c421a83f125b2098428082f303d10b0e32983f51dc220f44288ef11bd61ecc53e42a78cce001c0388ed51d92015c00a859906d6161c1b3825d1db2092c01b82a71da20b0c76e823325c21cb421f8ee1002202dc77c82f11de211fc16784631bd10b0e1048185044e052c77684db0a0220f49e48ee0854f00dc12581b90412048c414888714ca0fec77682271db905f6150826d1dea001c0388ed503f63ba41e08ec9013e3b14044805706d605f40c182c304ba3b640dc824b006e3dcc2fa82a71ada2cec6698d451dc217142d285e126f6242c44384a31052359c093845f11690b0e150826d1dea099ca2882c31dda0be4333800700e23b540fd8ee907ea3b240448021054e3b8441e885510a23bc435086430e2e49543f6873b0f261e3c77e42c3800e00541b593c527260982153cec9000e00541b58367126210d496a92d904c23bc47688ef9049e4efc76c82f51ee60b0a150c00701123b240fd8ee905420a9c4a148559dc21ca43968ef11dda20f442842a783da01c476a83c1013e015c1b58361292a12a425180e110ba2154430882d02463b4496a82a727d63bb2430c03700723b648fa8ee090ab0fd430381b926323b648fa920f0c0320f47764565830606ba150c1fb1dd217d41fa80d50b32163c0c1894303620ebc24d800700ae0224764809f01c2218444d81fb1dd20054150893109520a9c05b8eec854f0fd4329883d26310a860448ec9054e0dac1308ef1049e377c150872109523dcc776920f1db10a9e38c8729054e093c77841fb800e01c476a851d0a96163c2ca83f50a823b241b581fb04ce09b477a8b6f000e01c4764805706d61ca42b286011dda088c12e8ed904962152300c2090d4201c476a851d00ae008420986530a8e235446d91ef125629944a38ed91df2190c10f92551dba1d043de8efd0c0219fa2b2c6670d421c5c0388ed50a3a015c01083670b2a514417c85650a8e235446c91ef10e24c1c76893931dda299476c864327ee49543c9874a8acb102c2098ddc83f7001c0388ed50a3a152c2c7859507ea1504764809f01aa022402b836b06c2) (ReplayFast.packedGroup 6 0x20c3ba86dd254e1d0438c892b206e1944914400381be000c081807d011608ac02e86530c0e11e41d880cf0056012c1248fcf11262472303c65300fa022c38f860708f2497c067802b009a012c1248fbb0c52537a303c65300ba01f49649348845701f4045902f08f20ec45b780cf0056012c7ff82491f7e4d248fb891c8007037c03e80030c0640bc327871f045623f49a4422b80fa022c0c281871ffe0f1c02680290456015c969460380fa5392152c24901a1000e03e808b030a061c0158003006600c4301871f04564c5c152806f00520f1c80b80e184b60382115c5990b1e161c2ca8187249608ac7ff4603830e403c1158fce854b061c7a48f41045711f412d80d081c311e406840df800e01bc303800700ae0084044807d011608ac32182a5204e3d3478e809f005a180c987884d1096215c42d80711f3e037c070826704da40bc350866724aa235c0f887290d42015c2c78595259e24bc41486d90a92128c24e8b96925f1a8401085870bff24bc2ff8152925f163c1b083670b2a1d2c3ef880291af022c321800700421a8492a8667002a02241b3859503ce079410082490e5202e4967845b0f261b64a59874a8c07102c20e808f1ffd0a960038057002a022403e82a5082e194c8a98653082e01f478392bf0c061e3c78a482d8c4e0f52152c007054a01c47d242a581163d547938007002a235c7c7905b0d42022402b807d005a01fc425885b2476027c11586430042161c49090630cce495415282670bfe054c39488298d421c5c36c849d0f261e442518b9701bd17fe35087f90e4e1c5a152c08b002a235c02b807d005a01fc425885b26e108ae303800700ae022403e808b06d60d840c1925716e20a9403f884d109647bc91d892f078208ac13381f704ee01c40f685ff1f8e3c9c7aa8fa5037244f4125809f105a17ec6a2815907fd17fe1e08089000e015c03e8b7100fe212c42d923b24ae194c1ff85ff1e823c447ca809f01ba05640af8a4b105117fe044800700ae01f4329808b223a17fc786492fa04e3f6c48e8fbe845708ac044807d16e2022c30382a529ca001c0fa80710112015c03e8b710116181c152807f109648ec42691ef1f8e3c9c7aa8fa526f644f47c78921200e18cc82d9063123f24bc82f42a5a4ae001c00a88d70816409c78e841d083e3ffc74182a491af105c20a8411208224c4803422b8c0e08ac6e948399e824bdc7e7422b8c0e022c92b8e830e52022403e822b167a35747ed8f19082212a46bd422ba4ae022441c88d7045635bc67080b5094636aa46bc27f17e520e659d827f168d181e03a80068c0701fc9878602839746fc3ed408f88ea47d203ec08b0412023c0e586070862001c03a8209011e072c3038431000e01bc03e4607843608347e3407d839616642c7807d0935072e04781cb041205f47768431041e3b6203ec6a1011e08241b385950cce1dcca02821b041a409c7aa8fa51f8e0f0402e81090c8610c40038f2700420054016809f24aa079c0f282e705d209247c1874b02464d7c13380e110ba217c42b882d11ae213c678860727e601f422d9007081647d23b9c21b1e7d023e33082090c6e023a218c04b0861142e32083c71f86107c2cc81850b1e161c2ca818700a22154014924b00e2194c7ca851d269a23648d4850b08ea0fca285c4db0a16158c3db8fd28e5b20e49994433a04e104480344318c86096c0f243b188f2497a0e5c1cb04e7005402080068397048410480690121022e0e5808b1f9609cc778844320ae083c0e582731de210b4815844320ae194c22090450762402c0458fcb0c6a102c0c281830862231c8da923b124a4d346ec928f1f5241d43de806722ea3fb2218c1cb04e63bc422090450762402c0458fcb0c6a00fc205818507ae4f4c26d8f870086052a139c3b12016022c7e5803f0396102c139902b0862040c219843f20ae194c10a912288670ec4805808b1f9618d401f81cb081610cc42691b507ae136c425923b23de10c425f8273205601dc822844725c64bc483790750c7219743a086910eea082485f44338862040c139902b00ba0ec4805808b1f9600fc0e5840b041a01fa218c183086224e4822443184e640ac02e83b12016022c7e5803f0396102c2c785950a9610c47d48541086608340404433839601dc13983b10a96111c815900b01163f2c31a803f0816161c426884b236a48ec97183d725e24d3483784db20ea195c31c8741265e41ac3b787f9236d10c60e5807704e60ec42a5844720560174805808b1f9600fc205877308662e4403f885120ea21341248071236a10c400344338e5a3d6403684328e5b072c03b82730762152c2238773020a1cb4795477381163f2c108920d1fd91cb6139902b00ba0ec4805808b1f9618d401f81cb081614ec7c393d3249e4d3a219c08b03960dac12f8007093a033a139c3b12016022c7e5803f0396102c2159057042a09cc04084331f0e022c7e581cb0856415c10a83b1201618d401f840b0ee510ce0458fcb039610ac82b8215085241141d8900b081643e4139c0590865022e13980150096022a139c27320ae1cb448f822327ed247e13990570446072c205827320ae10fc822842b2056110c778805d0e5a3e1c1d8900b09ca16542c3850f0c7a079c1748fed107a41d432e87410d221dbc39b91b6907b1ed441a472d8396))))) (q (q (q (ReplayFast.packedGroup 6 0x22402b806b01162c144848b5680af181c003808b016e01ac02b422b8c6a08aa303c27302e6022a2fdc32923750fee0018e0d02fa047c4a1422b807e0fea0e1cee10386078e001811f02f9070e045847900fa0ec4067802b0092012c1248ed11db2037c9e4888f09d247cc77c863f1e021f7c01f863527f20f5c22d84db258505ce08e83b081bf00fc31a923880af16642c780650935000e045800300ae102c05b808b0386015c0b9800301be0a9468040df82e6037a070c1030762022206fc1831fea374a02bc08b000618dc39980570cbe037a02bc58f0bf6161c2cc85950116000c0e182a51ffe08ac78e80e1011201f4003805700fe21348f78a6924961ccc31b81e2845701f4045818708f20ec408980d102063d3412d80591f7e00c403f884d236a061c428822b27f117ee0e18003011617ec070c0310066061c1528b6b01c23eea2fdc05d0386000c03e808b030e17ec30382a508f20ec408980d10206092412d807f109648ec41c88511e924bdc8074725844610c2303c5fb0116000c31b86a10e4a181c414c4790db1181e0e185fb0116047c0c380cb0dae03222ffc0210c3d17ee04580030c0e17ec9c9822324ae127499045fb80ba01f4044807f109648ec04580030c6e17fc33091230bf6195c797913d1072088c3488731210d181e04580030c6e1ccc330868e8bff01bc00343fb87aa469c91c42a5886e376a115c45b0549070e00a800700960124026802b000601f4045836b06c205cc33081c304560fec13b8203044e17fc02e86071052216c040842f109648ec41c485ba01e3d2408492d090530054003804900563e2c42d8e288c0f3fc47a2865727fd10be21792a9111d17fe7ff8f7b1f7e3d347f18635021245521fdc08b0006198400a800706c2060c0888733035e06b425285f91a9a089c1dd422b8cc20054003804d055634020e1c0030cc205cc00a8007009a022c0e18d010116000c00a800702e618dc23c80850182181c1248a8300960124026802b00fa17fc42691ef04563ddc7dd83fb1fbd08ae04580030cc2005400385fd04ea05cc00d8637038611e404280c10c0e0924372804b00920134015807d0456042446b885a845701f411588511f7d08ae03e808b00fe448c42685fb0cb246d48f792391f7608ac7b745ff805602022fec01b0c6e161c35087250c3e1c5c2ff86d9018e1b6a217c63527bd0a9e57f814115e907ee4688853010505ce001808b0cbe18dc0fd40df88561a3a03dc227085d000e03b807d01160dac1b080df0006102c4648173082e10741538fff19b6005401580490096225c7bb8fbb201e122c13b86290e3e3d2402c810904da297c03d884d109647bc436866d238246ec0e491eb0a320be409c81611f3505ce00180df0116102c464807d200e05cc285c11f076105ce20d90410822409c019840b06d60d8400a804902e62d4c7c1848b1eaa09dc02c807b109621b433691c1237647ac28c82f9260e3e92213c04b0051000e00180df084e401c03e81830a160f2442a804900963e0c7e3863502e645542fe8fe900b638da0b9c10902e517f600180df084e401c28583c910aa012c7e3863500923e0c019807d011601fc428884d049246d48f783d507ae43ac0e4845b09b6417c16080cf0c7e1dd430c84af0db9142e2139007006601f40458187204e01742858fc704b6012c068882908b62552285c05d084e401c019807d011618d428580491f0617f408181091eaa11e424880cf20b6092432b8893247117f631a805d006601f4045818300fe4554426884b1fd246d48f7923b07ae43ac0e484db20be0b0431f87750e82418c4908e368a17109c8038635006601f40458187105201fc428884d049246d42fe80d0884f01f40458185030e0f1c026847d01a2497c124825b02063f1c01888550052409c02b806f00e201fc7aa8fa5109a212c8f7923b24724bdc490863320b6418c97c891e8007000c1e4842700562152213c0030912037c001850b079201f442a804d0092012c807871f084e04242458f4891fb19044a8450b80060f2406f88550096142c244810300ee0dac1b08183091609dc15091bb04660d0c0d648d79e824f9c7a8485b82123cf2285c0df00060f2442a804900fa23f4285934909123e2a285c07d0006037c47e8083109a212c8da886d118a12241e488550096012403b836b06c2142c13b82a1237608cc18b866d1c0201d41e793491e6a3eb421485192381142e06a93490b32163c2c3859509163d7a213c1831f763ddc314900f0c9e19f4492892b23de4a9c917842729cd08ae8758fcf1fae3f4c35087410c7e4952001c0df000608ac0158033006200bc2854603a5924df2285c08b030e11e4068825b1f763dbc498850a8457022c11586031053040c1d846038456180c03e808b030e11e41d8811301a23d34124825b00b23efc03f8889123908ae04586a1105211e411548298096005403e85990b1e161c2ca8249018220a48f7891d2496180c08484911e8120a6303884d11aa01fc084935316b1181e0c3818300ba01647a68275020108ae0258049009a01f40c180cf020608ac426807f00ba016c7ff8f7b1f7e3e7c313915529ae3f8a115c07d011647bc1158f77202e3eec38c862903921b74169863f202508ae8f791b500fa022c31383d709b6180c7bd8fbf21d6072481982c10c7e) (q (ReplayFast.packedGroup 6 0x1aa282dd17b02a53eee0e982ee8e231c443358f2e9f6f3eec7db8f2ea0af1f7c17b4ff58e063fd2824c6cb243141161ba889288d30f442344b6f86ba0d945b75041a2ba065a819cd012762065a817c2fb205716042c8847ea04f1c14069500b871a402a811d48728ee1cea80bc0a912853e2e38a8f8aa0270d74177500f8faa08fc1b74f5d8b963d72805c96112da2e5c78c500780ca0252801c2b705dd3ffe1b782ef03b2452a7fac5d710093efe07d8fbe9fe316c43ed435986b20c127f6c39503313fa60c282b522d503e62d883831fb6062a079c0f901e53f8e3cd83289fbf035c1ca8f149fb7463448c474f8e9e246a7ebc1d924c13f4e03882029f9f1dbc1794fcba3621aea3e1c74d0f853f1e350825e9f870d94171825c9f7f03d40144fbba6aa4774037885a9f6f44cc8ee807103453ec605489509f5b0a7c6574fa986ca0dac7b94fa586ca0bc2079c0f300513e7e1e594f09f37254c1794f95856e1d2a396c72d1c013e3e17882f3009e0792538ca710c3d2b6656c861e9f170eac8e44f8788ae1aa27c1c2b500513dfe8b582b70c3d24e61c085b112723be27bdc74d05e93c9e3cc8f269eef3dbc13b4f73a7460dba184c15506113dbe03782049ebf0adc1b74f5d81ae06621efc3df0eda192a37fc6ff05e93d661b7823f0c3d3d5603891dc9ea345ec8a54f4d809a0fca7a4c02302ed3d16032885a9e8301a40ff4f3f8476000c8b9825c9e7b02941234f3583b20992798c25f05bb0b741b74f2f8bb60eb44034f2b8e22187a793c7930c3d3c86267850c9e3b08fc9f64f19908e0eca78ac5c903313c4643a88929e1b0e941b74f0982be17240cb4f078d6251f2780c1d504653be62d8949887bb0f743254ef5920a16c48c694988dff0d9413146f98df21bfc30f4ef1839a08ca774c1db0e0308ec12f46fb8df61c0430f4ee5841a44f2770c39322593b663e592148ddf103c377450b883e142a448c41b11211a7620a869c9dab083c88e443d8c6a10f2768c40f25953b361cb9458950b170454244278c9e109a0bdc62502f505ce31981729d9301749f94ec58b7652aa0d9c63b03653a0e10793569c6f01249d04e3180da4caa640c03d27a51f362af8c808d3f1f3434f44cb878a132a419c1bd106538ae1bf8d8a9a03172c6804cdb8726336a4a8c38312a138a601f93f88b5316a4a2f4e0d88364b8a700c03d21d537fe1c0946c9bef14d49d74df380a24de2490c063124137ae136869b0de137a688c87ab0f661ec488b4b918bb22e4242ac64310a9377e02993be845f08bc9b74ddb80ea47026e9c053251936ae1cc915f12de172c68081970ef605542a14da38b4217926c5c5af298935be2d783b322fe53126aec5f9098535362e5896122be25bc0cc8d4584da521a680c3990fe533861c185b110ea45840c594391231336e2e39416972f172c8af896f032e0bfc3f948938b5e224a5c8c3a901fe068a5c3c5c30bc52dc60f7861f0fa60adc8b54b6f856a266a5b5c81124392d66413877896af17042d285e296a73c94790859a968f05bc9bb4b43a436065a0a1c09f006a050a59ec5c50f96179490a890b0dca457c93880d503312cee22891850dae4694132864500a647fc3b581e69663178c565d2130fe52a162a691769507176c1d6880294d31c0c0694a5f86ca292e0e6825e933709dc051943692cb50941784955839a5094a2049518b6206324a1c18d127321f44b687da925f01bc939491f8dae486247ec5dd0369235e4248198912702b40c6486d87561c14400485b875a498a42ac04b04b607a241cc21f25d51c9631f910c8ddf00cc31386530102456c426884b236a48ec1eb855126210c2e08892b286130c2c1a983088c0f1a6c377457d86a20d3c2be45fd806218a48ad450b8c4e4b8c3db9398885746d48f79144884f188c9b943fb80d208a44b243b18b6e114497d4273830a061c21341e38c7e4b0a0e1c7df02fb17cc40e417b8ca21eac33f417385a60722070c783123502de27482d31b15022e23a86d880af01b40bd4003816e0fec00180571dd205f403e808b06d60d8423c80e104ee05cc77681c31dca0f2442a88fd005601240258ee1112e078c7688ed9019e139412493c88387000c02b81731dda022c05b836b06c2038413b872907f63ba40be84130a1601340e14173811602dc1b5836101c209dc39486a10006015c0be847907f63ba403e86370e4a11ec24493210db23b647708ee5049200fc20693c909c63cc2070c0e1016e0fec001805702fa022c0b987330cc21c9413985fd0a1509ce3308203044e05f476685990b1e3bd4136849b1dba11ec77086611dd2161c1b3859507922154215804900223b4428782ef1df2139454241738006015c05b83fb1dd205f403e808b1dda05cc77a871f0c9e09cc77283c910aa23f40248ee11da210649b142738b32163ca3741738006015c77680e102fa022c23c80b71d9a0fec774807d0b1e0d8435084890cce1ca438b8ee50406081c03084130ca60ff446d892b128e3be431f80850db2096c3ef82330632200a070c057000605f404580150a1502de05b83fb0006015c774817d00fa022c23c83b109162dbc067802b0092012c7728ee104923b4476c840d27cd02de0018057022205f202bc12104e6022c02b8173000d015e02b827300fa022c04380e115f1015e1fd8607000e) (ReplayFast.packedGroup 6 0x4a2c38a827687bb33dc14b8e1a85cb040c35f80cf26c60e741dd82e51ada4a2c0648e09004a061c12094b71c3a0f7440e4ebd852e32ba1eec72b0e4e1bec0ea83dd246538763e98f5e9adb012402582f685cb02a49b186bf02061d346b68cf7052e386c3988e1d05c91cc61b28241019201247dd42e5819e0e741dd82e504661cc434286890e5609dc9f6928b00360124801861e85cb0e74172864703a64a2c0648277004a061c9d986fa9c3b0e74020928b01921c1ca5b4d3b9a7634343bf8d3c9c373af47ed8d3899ef38749838cf69adb1afc70d8d6d24034f3c6e34e1b851e307a6e1ce1b1ada0a5c6e14e1b851e0a7470d4205840a09da704d28b01920074a5b82058cce0812692c5b72401121e6928cf7015a3822052c0a5090d4f4e35587e49a4b02ac69253d190ea52629e7cfdb19bd1a663a086990edd3f8e1d6816f1fc54f2626685150a2215a446453c589aa166a9dfc5d125cd48c617993b124621dba9decab7005140ce2e5839920654ece3e9836ea067457c4b79032a7630bbc32382f2a7471dec2a453a1894e15c2786c2b31e194e6617886431f1d4e4e1198069040d4e1e2508c8ea70b0eec1cf81ae8d9716ec36587eaa70301b40b85379828a3efa1acc38f114a0d6445753778baa068a9b9c45102614dbe8b38918a6cb20349a253638d7e4d6661b827d183d4d5e2ea816f03454d4635f8c1ea68b0e847fa53438cd61e8299ec5e912ed3f6e7ed8ef8a66b0e8440883ba8fbb21f43ee532f87424cba999c5930b0a143a997c8111fe94caea4094bea64f176c8bd52d58cb64b5297ad17f07652d0e3c084c70b922d0a8d0d2f9008246827a8c19d02d605947a846bf8d7e42fa8e5c5d922f5416e1b282e504bd1c463e78a8301a6176c331905a8d7f1afc0818711068a07348e5839d04760eeca22917d04be0adc36986d70fbe0bdc18592f504ee009488651cb8d7e1c441a281cd239632bc1458c36a397205c3668e3da8460eea388d1cb0e2238f2990c7cf1e62097c2c382e90fd51c4608181af073a0cfc3884e3d9c7a30123f8c38f0fe11e269c68789012138f671e91cb067e1afc08188170d9a41243f2930f85d243e493251cb8d7e1f3c081930f0aca45b48e58c04a5a30c1c0aa8b90a3971afc987839d0776205c11d87cf0206472c15b92c3264209d43338205004201c496881a3221a15fc993825ea6430e741dd87cf1fd208ec9388f770c2e4c82993c2b703b60b9488687eaa64303cc0ec825d04be031c1859056a633076490a51cb8476040c1b7800301121aac53e80c72632472c3b9531980d2113c1025317901a0e841dd530f980a1afc961839f261d4c4e3338716a61f0eec40b8e3ca48f175c40288030e123c9a90dc7690da61f928e5c661248d469e3308690a34700740ff5041902e1b3439c4e3d85060a7471e50178706224a7d6c6e5290d3e1e1c191688d7f1afc90d4f6f8cc208ca35fc6bf073e4b0a776d4651f0e187a76ec3990b964104a4346bfa4364b0c7d686bf068a0cfc08187118e22199c8ae4711830608eca028f6f040a3ddc0d1802125a21c442c686a11e611afe35f92c28ee71dcc77682191db9286e38a92110cd63dda388d1a324a91afe7d683bb047632cc0c18711039a405c12f8a1b0d7e472c40e47119f5a0eec8d381830fa21c448b693e51ede01c442d52d1802a00740ed825f04ba1b540654fff893215127d6cfad1ffe31ca7a2c0671e893dee1c18f7a9fff4b447ff530ba4560dba968c34525a1250e1c185b112854c1e7ed89508fbb25b43ee530584ae0dba981cf0302123daa97cc04101214bb67df939a9fff32cc7ff901717953ffe7ff92c2a5d73b7c10c8eeea587040c0d752498afe160c24d5247a5861a427ffd2470566492492382b303060a84038819b033a059410186150c2e182c33392e31ffe0dbc8a581d9028e1dbc17852e788a2126a971c5970935405e0e68383202e5104177874d026e24648c69168a02f16c41c1836514be45f43559016a5c3019c0b852d9851632ba96ac65d100d4b4e915927b04c14b4661b92cd85063012965c5d50f454b0e0ed863905e14afe7fe9069043a3c0a959c66b00de080a958c65d0f414aa61c1916910fa518294ec01702014a3626c859aa4c717241cc8cdb02be41028adc39522b5495e1cb9448a4a30b8c1b7524f889211aa924c3290cd6080c037939aa48f07fca4580712735488633192cf0f41486e7d68c72a42b010412e51f180da48aa4b2c1db12c9474ea28935d10014706033938d237f00640bb51b180d208128d3c23b20f220728d1c7d31efd468600e80ca96e321d40c446bf9dd21afc5b85177846645d60349272a2e701a4904515d81fe49c229dc03f0a75456e3748f5d22ba521a7d6c3af1f5944cea5f8b909f5b44cc7d6515580f23c0a8a9c5c71d99451611d9078a27b0ea48b54ee98d923ba2899c103223a08ec0da9079875241e2896c36505dd44761438c368f1301949cd47858f0a1e2488cc82b2539445e0389360a1f300540ff50eba6ba46ec0ff80710a8942fe08181b69ef745a448c81371ef54236630833118093ede2ed83ad1f6d421e15a812905dd420e2538098a0ff0ddc3ec507b8f36201a83cc70723a541de2c3946700051fc63bf87f0a0df16ec8375075839a0992837c45108fe127417d506b84863e1a82fc4570e12))) (q (ReplayFast.packedGroup 6 0x3134172830906b20b54722837b299a0c241ac82d503060e7411d87cf06de07ac1568873295631841c983029c8b060c1ce823b0f9e0dbc8c891850e8a1dd48c88ebe85ab08ec17282d51c8a398c7298383202e21f44b68f071cbd391616a8e4510e607aca558e5798c20e4c15783029c8b0deca6642d584760b9416a8e63151a50b44b781eb1d5a391412e8cdb039e395c5c880ff26553ab605f80c7151a07ac7228cdb2266395a16ad19105aa3afca32837b298e45a47564ebf93e63b1256dc95119650b56250887711460dec11d881d0ea252ac63082af15b6531c16a82d91d5a1d6c75f4adb873a20741dd887d12da464476386ab1fe22b6c7624ec7843e1c02762c5b70306176407f845124e2371c3e993de9d7b0dc46824e098b8e38221acc3592585399643a94649b170df47834d3ba8ca46342d44979870625cc4bc827184e23c6269cc49127350d661ac90be8fe30e7c1a483ba86b330141728c4d17960c2469d8359295632d461b8d39077234e46c587f10d9a46dc3f285b90e9a0dec6308c8f19360abc4498e618282467a3f8c37b195e31846588c8f0fe24cf44494d8b8772247a69ec1cf018e099269ccc37073e34e41dd4d3b86b230dc3a88d39902e4b6227ac1830f9e17642dd84510b3645ec8c286d709a213d469c91a486b30b946268359179534e606380bf1b724bb21acc359103a4e1c6594d0d8152097216ac37b0b620b548b4435997961d441cf83bb065632d41bd817f196231841578c3706b225848c18cb286b31f2c3bf83589a0b0e3419b83b299bf22ec4b7944886a71dfc1a943098612307a243c3c707964ecc7624309861242fa1a9c393065e0abca1e8d00861351a418488171d790c269ac839d28d20b94081835319be34143a881af06f20eec68682af1a724f5c8248d3d1a76121c06787cb07260c2244fc7410f410c2619580ff06123c1411281091d8d0c2683c8309046a227a69cc2971a710d4e08181af06fe51a49ac82e502063af49eb93dd20920cac0678d8b27ba41241bf94cd10ee228c6028e6106a60cac2ec8b9120f203fc38383651f3e07bc1138739296a129c732874d0ec2531c16c4e658fce16042c1874b0cd2126a730c0ab1e720dfc82494cd10e605fc83c8235115e0abc83d4d8b9b1a394c73287511b16398472288730efe2294184c3091721533e35591b6a99b224c647507b8ea231823acc3a720f51d461cd8343077518263a887590c11532e4048a68a99325bc76654c78282326aa62c80d0775220e3a094ad0f4109c61c18882814b09c4052546999662f2c60f82e5189a51a477c54b7a30632c2181c8a517220554181483b827204f441d54ab99620cbc63054919022409a72fd0791cbd51f615c836ea8bb1c54a2e547b90221de2a3bd15f12de40cc1b29022a8df08ec8c589731102408aa36c63d04c951a6658946790fa25b48c153879962460c4b585e9202e4e1aa32c37b0b5605040c55461a3b62e42a2fc3870765462e1c185b110ea45848c54a1b873a286a811c39920450b5643b887d114625b416a87db037e1aac12f4a1b8476286aa2cd017231a3c1a784c3911e1150e63ab8fdaa86f2584481542d870616c44398961231725448c587daa84f16c4a139452a84708ec6d8c3a91b614f1e02993c6910721d48b0916905a22462183c15f0b920c1c4418196a81350240978b90a82f18e43b8519fa33e0b62a06c019003e02423eec5b107061f744a8540184c2097c02593daa7ff0f341e3850ca7fb012c02482eea7af202481351d587524752795c70b1e5546fe9eb91bf01994fe624d840309854fd63be854ea7e71a8c24d42e585ca42fa9f8c78128d14fb600a814aa7334e643f553e7a44e07929f0c01b296633de179804f05e10b961728cf6a7bf133c2cd53dd873a0eea9ebc01d002a03329e7c80d0ef14ece012801b01912e5e1c98b9710e54d8e2e58399032d4d5e3b58fbb8b721faa39dc3990e750b969b1839d05ca205c7dd83baa6a30f9c0a391c4a66b16dc23f85910a294c1e0f2804505dd479611a91e4a467176c07f8b910e2a4844846d2e7093a19a235fd08d18e50b9635f923305ca3eee1a28fbaa5cb15a426683db23894b2e35c893883bf077c17b4801a92220042e9866b0f4948ce60f829318e5480622b92faa007174c4034fbb8d7e3eb660f8f73851e30120f2c2ef276207927afc6430db538263c587f69b931f549724dc78e1a1c4c30f4dc3899a15a42db83db0a190c064b78fad0f960e440c0915f12de1cec18080d5115e08d413b4db982d605940144db181fe2e44398c07104090b9608181b726c61afc172873103d6370a398c2e526c64d44147873103d6371a398d363073a0eec40882b3020606bc70482f305e2013c6d88f5f0dca07ac1598dc914a6337c6e2873119c205144b980f312264d5c6dc4f5f83d6294c398814501e652dc70dc1f7005136c66d893629c131d346d8c1eb24010b961728cf79d7a4d421eec0ff172252dca5f43018726172c6808301032d0b969b1870726a20a3c1ee9363073a0eec40882e50112040c0d780ff073a09dca5b836506da3e94179804f180a07b40f781d513e600a47b98129025a068c965874a8e6336c43aa8dc487bb1d341ee8cb30e9a3f6c5e543dd8d7e33dc250848685cb4d8c1ce86bf020602a417293351b861cc41ee874d1ada) (q (ReplayFast.packedGroup 6 0x42c2a88c417083a4492965c553161547e65a5946b1a22350ca098d3e9ba3522c9d393e8973316842cf8b989afb09f46c292cb1af92d06918928d06d247e2247cdd10bba129c70c84a10e6a1cdc5a0848f102e06da247c23303a61214245848f0bba15c441095110f9a544e24783b7035e066c41794c325d9544611981d324f201bc2ee84d78b7a001c2b881af01ea25642cd917b00523e0c09684d71f9d3e3e335861e968337442ee8f8f102e2d027c7c5dd035e03fc07d82030c2a3e3a88ad1f507d6485c32282f6a14b429410b8219216d4296852821b222925668128f251dd6411c4ac90429f1f01bc101948b0c160acc3b78f8e8d0b1a14103550f8c7218f41784dd18bba37441a281b6aa1b49cc2a24dd187723742935c5c3122937462ee8b41836a03fc5a0430da4d60c32690cc6f0a9a31c2685d1ab0fb1338e2d285a10b3e348237fc0530dfd2d2e6938d2b2962342a5a4d4b30fd52cfe5a48b4b29622cfa66acd750b86178c485890d12de458466a94a7123235ca66accd519c6495c66e4d7599ce37447ed8d74a51b4a349184b318b862cc2946c2b506d20adc946550b87320e446345509a6aa14faa83c39529d954168fa82f6aa07160ca7b55018abe2c42a4ec14703a60152061c0c300514dfe15a937ea673190c99c41958b8a52740ca54ff84ca097c932836527f953de8fa94f6a9fb1db41784d298b4616942d08d28a9f71d9492e54f98b4616845ce54f78a1e0bb42864017802e00540805383a7062c42278c4fb09e153d647984ea9a5f168c2d2859f1a5d38662578e18a9e70dd41bb8d370aaa34faa78c8751c5553be32083ea8a9f1e042a74f4d8c823d326fec4631bf947468e88196a9db1714a4e8196a9d7156c5e34e7f9cfe15542ad8c98a00f011480353918fa20acc9c8532b97fa157c60446ff809a014437f4e7f9952153464f49578eaa255a70cc8111baf17740db4b41a6562d026bcc5a30b4239fa6b1ce19098e384a5b4cf8306dd2d4647685e496832da45a88b411ac52da66eb8d79051e2da2a73c6150c161dbaa72cbed0ab62f92a71c55b18012566016810b12b1537e1ca949ea9b728dc515946b14852d0613c827d16813a762d185a10b3e3a72a6bc4af0369533e6118555183953362c8849a8f9b1f3465485531909525e17987411f9d512e0cd8fbf056a512a7e7d3b11f9d4f6e4768572a657463c57c828115f9463e1438293181d408e2e085229e9300747a44ff18d720e04a4b4b51850609e45a84f3992de457c11d83a32045343630e86110ee90c166868caf060a1de479c8c049e57060ca6681a29a1b343465a4f0580e21502686cbcb1a1a3cac6578f0529aa06941828ff11e720e74078823b040a00549ed811f04b93fc679c8cb31d7e2fa2795c30518093c16626839b1e0a1f3c1dd8d0d060a32bc602807d1e563ce61428c3680fb161ca67807c9e0b32bca6a8d0d179606945f48cb51e0a30dc75f8cb29e0b172c766897322c23c12686ccaf060a30141488c1e860f16e491187e6860b0c1418383a106560eea183c30718992b6e1c1887522c225447f880a9231d0c1ea6a81a5060a175c1d08803243a1c3c38487790ea20c1c5e58c61055e27cc65881530b72462464d4307996632bc61b8be917961dec630932b055e0c1c4f98ca519621e44a338f390c3e2b6c11a81d11a194cae13f8c1ea3131d6c7304305860a3132454cecd23123c1a182ccb5060a5354454932b12eb06945f448a986863182182c75129aa313465a83bb073a0e140d28caf17d2172c61b8ecd12ea22a463082af19621dfc1978304a9ab0b5458642d98e9a0b629c3c2af270d49d612392749e5708ec1874e539ca63caaa69c6470ee110be019842e911302044449238a9a30d0c1a282bea53b019494e8092a99b51cc1b74057a96e015a9c0d4b7270151ce1909472a7b74f6c0f386430fc91d163a2877486370c6c69c54b78046007c08054ab8bae122490e5477857e0dbaa39c12f0f4d0c1e1c88306a8df16e48db418f86f616ac0c754698b721432a2cc63f0eed50f603891d885ab32bc14e82d49c130e4c7044f5d872e3d72a16c5d52579503e1d19476a7f3503ca3987e49b5717446d553df82de2e429d9c3770fb5229e45383049cf70e441cc8e7aa70f08dc1bc889ca6b3110498d533d8c16190c9c942d9826e0b62995c35319614b0e2e893f89e571d147954f19839e3c62899c6430db139861bd8e6128c941ee1d385d7233e1c2440347118d861b4c793430983061c4216ad0bf25860c2483d8f8b05a941ee08181af20f60b548998c04a5b315b48cac5351a7144ce40687511f6d1c468db86c30e2141ee60282d5061244cc5e5907b2585463e3558264a0f70b94626907b196630dc3e883a1030652ac8c782351e731f241bd817f18c20e3c15788b71e71463e1bd8cb10eae3c148ca918ea0f702a483d8adaa33f175c30f8f270e1e201a8b4c38328b144ce16a8751186e204496c507b90fa3ce64b68f049e33031c12e4f05a96e32ca3a4c74909aa0afa16ac2d519693b1e196945e9d8b1b5ca0091849d7f0e74a3742d585aa3012756c4d70e9522fe15788be92f325e43fa4e63a3ee19ea45fc32d117d0b5616a90be9cbf1f4c15e836e9ca7187401382be9c8b008c00c80ca86b3008c06542d585aa4b0a181d15f12de408a16acbcb05ca) (ReplayFast.packedGroup 6 0x6225b8cb711219443e40c87e68b6716cc2b39162a0ff16c42ef91ab12312e1e1bb8b871662243448b9161108e41fc3d783b296df0adc6e38b6ea18315941d850b18abe15ca824c817209142769ed88c0a137484c2b950978b4a2bd284ac6d10ece1faa843c399289141e64069224a0d717042aa85e29fe30dec0c54ead872e2cc2377c3a92391070e39a81c28bfb01743774215842a17f234ec0310d3905ce01d8172857b0af47564fed8e1a41aa7e7c36b2856000a59ec39916793d361bb94549e7b172ca4d4f35872649ba0e5c5a30395359e1ba8d669cbf061472f4079895e01e24b2c63912c935361c48d4c8a9f170c2a785e280e714cc0394eed97da15545f34df58abe4cda688cd112962350a6bec3810fb135d62d185a5144935ae1bf818c9acf4bd40c64d578b8617142e08d569673170c2e28b389acb4634a354d6380e24a0a43dc87519c225441b2887a9ac313cc27882f299e7035c7f64cef9c4a405c67e407980f24e3a672c5d10a8133662c494cc80e701cc2044b51a3a217925a7c66d0c3d2d2e48685e496830e6476c4b3f997e157c64444f789ee426c08590c088fb11f47a646ffa5962c1233bd1db0a7d01e6397807887db24ec9ce4245a21e104488842018dfe0fb207ac61f047e3bb203cc0f500f238642ee84a70402176412284a11f3e19dc24d84590e6a2cfc410839f273653fc2b781d9297d2cfea8d85708cef19dc1cf939b0a6615ba33bc8212a364ada122c3b92a3a15c2100c4a701ea176425080791c321774100951b10420ee439a94ff048a126c2c89502848b03d425380790bba3864100951b104249c466a420181ea17642508079030617746eb8817073e49c41dc939b0b7a091424d859708b21cd439b93791de2099413081d906ca489c7a88fcf0c2a0802122c5dd01ea17642508dd7102e0e7c1dc80790b7a4e6c0c1873509022d0496f8f35244d04c685590b1216d01e639780f50bb212847cf82450a96129c0988e190bba2d3c40b839f07724e6c69480cf0ade2d1c2668533093611242c184590e6e52fc2b98147121624344b7887522c22d2c3a684ff293a01e459f8cd91aea35c4a588d6080f3033c5af8d291ace2d4403c8ce50cee308a672d09d020e425a5a8ce051c0652c46fa4b4f826238642ee92ea9697541428a42458e5e177470c80f50bb204c42538b4f10420e7c9cd83b91f3e128439b8245093616442c1859708ae1164a7b908704662d2c3b687650c3e3cf45a8850f05de0fbc1b2801504ee43ac0bb4b51828e01c40144b4b8b22160ca7b8b4b1f4a051c13b8d64848b03d409884a70bba38642ec8b4f10420e7c1dc84a10e6e3e7c122876d0eca376c2028cd520f20db47d444f7820e042484a4245890217640c1824523ea0bdc178836909ed09169cd80730cd2033c2ec8f9f048a182c7808ce5081109162898145028e01cc3348ddb099a10147ca80290c3e0914a404b4f8e6a4d5a5a5c5910b06144258fcb5112ed2b2e56585e48a9f513448543dd8b86518a1aec35d05e104c67bb85d9030603d470c85dd0942129c39787371f3e04c411981d31bae205c1cf8e9d273616f49138d6503d641e41ee83651cfe4a342b98449121624344b788750a9e2c7c5a78ce11c562e722a7d16110ea39fc2ee85711d3a44546b38c270a9e33846b194bc8a9f1e8c5a58cf519f233cc677854f19d9359ea4c91f89acb4e6c03885d91f3e060c66a849b0b2e115c22c824716d133568dd8b471bb504c62508f77094e445439b872f0bb2060c07a8e190bba375c40b839f1d3a4e6c2de857119aa518483c836506da4f9c67b874d19ca39fc2b9890d214a21d457c81311ae933962ec8b472366233e467849a82631d34098844919b235ac6b88d651ad24fd46b34cd9a932336467280af1fe133562ee85711d3a49ac2b9890b121a25bc43a9161214a2be46be82b3168e4f9c66a874d19ed49ae73f8b4721d53f5e2e18cc09eef0ee46eb4f3d83f2091c786412d825a052a6eac3971db1374612f8fd704c1352e1c68ed89a8f352c3bf8d4692b301bc6e840f581ea4e3a0f2c36505663dda0cfc019056a05140f240f5833603fc2ec951301ea177439b89590a9612842538735091615cc9ab890d10ea15bc2668549033e3bc4935892f05663cf46ea89a11c5626226eac573121a21d413e8dd49e7b283c6708a74833f066c0cf80fb01fe544c6e8495981ea1cdc0cd819f01f603fc2ec95130942129c39a848b287e1f346e88ef124d6033c30b861b12b2081c79e8f0ca4d749ac119537981960764a1293fca4d7074c9bc944a9bcb54045824de189a24dfa6eaca811422405c5444b1f962e2c7c595926b165135f66948dd51afa359c6b9901719a535f66948d7d23f1375614782831bc23754a588de4a9f70adca7d4b5f960e2c5458985c3122a2bea5a7cb5f16c652c45a74f0d83063c326b7c37f1add544e07a8e190bba544aa8ec8212a371b349ab551387724bae39a9357104148c6975821704363faa07ac4a101e9135e1e6861d0c2e1e8429f40f581ea4e3a247c06f25a503d62478dd7102e0ee425385dd0306176407a80fb0b7a15c439a873709161214918826503b2544c3e684d6a4630c2c0658d6d20b648c2a8cc5c30bc9545e07b823b230e097c02580caaa230dd40c65137aa2244ac2089136aa2b544485590b1881e)))) (q (q (ReplayFast.packedGroup 6 0x1ecc29f868312564a9c041933f02123c7c7a784770616028c02b813524051e166438c7d0d72305a301c7d50fa60f245a7452f8f721a0c1e7c92b254e1e3a176c08b043e088c11082090faa1f4c7778edf1dce0f24336861f0c86191c7798efb0e421ee43418923127654dc7778ef30e42193c34d848b273a3b3a045c21f04460884104808b1dde3b7c329852f05da3bac3de8603124648ec1e78ee32a0219ac77f851b24790f3e110808b05da3bac29782231dde087c76f87bd07ea16142c983cf088e1e143238efb0a1a21562718e8a8f0b088404582231dde194c10482ed1dd6087c76f87bd26ce3b4c02783f5079e111c31388550a5e180c491923b269a3b5c0388925236a0f043ea87d30fa23c0c6e98ef315562aa474a8aa724aa187c77b81f30cd61a6c73887851dfd2aae7758eef0ca608243de8603124648ec9a68ed726ce3b4c09483f5079e111c313872f1dee4bdc49b8ecf1d96028c55580289ba71cd43ea87cf1ebe1b6412d845b1d9600e441648558412088404582231dde14bc10f8edf05da3bac3de8603124648ec32987d50f9e1c643908ef30c861b64ab2845b1dc6466c9a94603a51e515434186212aca3b8a176c52f044608840458eef0ca6087c76f82090fa20bb446d892b12e24df47798efb03863c0a176c08b04420bec771852f04463bbc329821f1dbe08243e987cf0c0621543dc8efb1e06534c3b782ed2a5a136c7698719247d21563e987d50c06088404582231dde14bc17d8ee310aa3b5c3138dd321ba187c013935300c238c476750dd83de07cc3338ef725ee015c7674dd3841214641fc48558a5e088c110808b1dde018c9a94603844608840458eef05f63b8c2978653043e3b7c104860b0c86191c0eb81d51df653fc3dc8925236a380476995690ca6018c006927d1dad0bee10f8369086a0bea297c2230442022c777821f06d2102c20784131dc63bac17dc60305f5022e1fa821f044608841b4808b0a5e102c20a948105f6410c301c4ff0a020bcc6e9452f8446022c10f8feb00ba14bca80866b20ca215446e88530c0600b479490dd208620f426d955490ab14bca80864d25e514be111808b00ba4024019852f0c070824040452f80ba212c91d852f26024192297c05d2ada14642a343fda63e0202045c2090faa1f4c329841707fa0f1c324950124aa19ac301954726fa022c3de87b3209e550c845408b8faa1f3c29786830e32482c045906c8c070ff4a80866b0faa1f4c32483c724aa105c329805d043e08247f98ffb0e3e539c9b443fd882e194c02e821f0412180c1fe8fe11fee21540e981cd255648a438c954f1ff94aae0198925125646d4953882d00fe116c081810b02123c5c93c8f4687fb180c1fe92c9082e017495587192a9e423a964c05d04121f4c3e78647256a21348da876f09b6557a42ac7d30f9e534a1fec603202a105c329805d04120ff446e88db10a624ac040933f12e200bc78d900d1ef20bb442a47a98fa61f4433583270f51180e20b865300ba087c10492c90c063f82964c209043e105c329805d0bfa4b24aa0556f8bc20b9268cc4170ca63462ab6c7d30fa255b2aa0c65324524df438c9540aadb19ac3cf556b809e234aab4c221041254047688ee2aacf103c70055658faa1f3c38c872101163bcaab1c7b72459558680a87b72009557e313841d25d15576800955b891240426e9cdd31263014c1b68930aab31f4c3e782e929a5555e1dc9276926343744988260aaab11dc9da527d89b649f2aa9c77d2125554662c833318d5553e3e787d129ed5536a97903eaa971cdca9655498e6e3c0aaa3c41700ba4d1aaa2c7bd0f724132aa1c6490fa61f3ca9d54e78f9e1eaca818ff709fe539aaa0cfe72a5a3ff2a9fc7cf0fa205f4a81553d89163d5aa9dc4ff0edd54e62458f5aaa6f122477b52b5883a4ad2a9ac417083a4002a99c6230e3619eaa98d043082e3baaa97d02108223c0aa96c7cf0fa205f2a95d52b1dd640942089004aa5754ac7718415200154ae206841b1dcd4ac63e987d1256154a67f384131fc9549e281876eaa4b136c2b555239ffa1ecc84955218912412a740c7b10f7a3fea71fce1f1c7e09ec740551faa3e103c2099004aa3f409420c90008de71bcc130551d921241c2a89c5f924ed541608a895eaa071ecc3d88fe6aa031f543e983c70c92187aa7fc97126fa41c2a7bc5f910395336484902ca93b2424808549b9212411aa40d0292012104477754618c4e189480a409580d201141108094a8bf23bc43e8e2a973b1ac40e54b9b973a2eb435c8b9a973b1ad43598b9ca8ab189c207928ea89b138c318875ea897146c32c878c970f0e342d18b86a8571ba476c53f581ae4fd2a12c3810d66072a9fac5c50b46235a9f6c33328bd47f622891fca6ff00cc31683d69137110444d4889849a083444452ab8066087432992ab24514bd6033932ca5974b2c97a90b480af04640cd8056a66f0b3416790fca5eb44a420d9138a5974b2c85c8411225d4b2e2068415215d4a3612780b8926f118c01c893712814a0e12681c4a4df093406f525ba4b60722198c331180d49ae2db847e963f170c58f9462a42704dc28951f98b8a17949098d00a2af16442c1850ca22b44548ab435d86ba0eea8e8cc91184202d45e651c98726458e2e18acaa26b007c9f65115a28e138c89a5111a94a) (q (ReplayFast.packedGroup 6 0x1f4c3ea861f0bfe08b41e9822d04061c7c56f4607a4621c7c52a43d38406015c00d81e7058211ec3ea87cf2012418439e872d1f0a0b9c3038eef07a6416421886d91e5248c40858f65149d181e220809687a7015c03b871d24622952005c64300161c74116871f20b1002e116822f0c8e080c32186210cb211ec02b800b20b240348388679124a248c8da923b2ace248497b8f891f563d6c094806d023238c49db851926223bca005c69b045a08bc32382030c4219641e0847b001654b43e78e9315ba3b042b48eaf20d2423c3a99118840754b40bed0690f56423a005c6470c4208bc116847b00ae1f3c3e8800b02fa41a2005c69b0cb20f0433c8923247624ec49092f7001620ac39e8faf1ec601b41e987830c0e099c10143d39d1a4c442208efa8017196433c89232476002c9a9422f8cb21dec11683f5078211ec2c685932086401429f8627045e190c3239047209a1c6c34d873d0f5619e44928add123508be313847b00ae1f542cb87d30b1a16143e787d10b26187c117904708621b645a9845b00721c7c1ea8ae715a246d43be939e845f1c6c34d897f15ce2b443be8783223108b6414843f045e18f423d80570faa1f4c2c285931ba61e3c28683d3200a41344988f81045a3f9c3d7821714b22d3a498c65900ba1f442748e01118e48ec49083ff1f463a2c6db877d1b690f4e414843f1ba608bc2c683f50b261dec29f847b00ae146c97888d511b246d48d4893107a61eb470693251fc208b47bc43d380ae08bc6e9858d07ea20a421f85930ef614fc31e878f0a3624c497888d5236a11ec80a8ff707a608b42728f8c92631ed410b8dbc87a700cc9bf83d31262116c5554e9589c63a9a745c217241a3f9a738c7d30b1a1f442c9916e9ba720a421f859307ea1f4c2c687d122de18f402b86610d221cdc84949318b261614286858d07ea14fc838900d208e24c4007478f80ae1f4c3e793f70f1d2d3e330861e9053198431e847b0faa1f4c4ef861e845f18f4117865b95561ccc24e80570d2d08be414863d07ea015c2cb858d088608bc32d87b3200e126a3d9c36d0f6520a631e83f500ae16342c285931dc655244148efb0d2e1a4421f865d0a1a3bac29f8eff1263138c3d6851b1d4d20a631e80570fa61f3c9fb93eb0f1f4ccc3b7447b8816075c3c7882908f647d4a9589312a9654ba555c7d50f9e1ccc36c49318f1e102c23d91f503ae20a4a95954b207d196e32d910088f720a420580570d2e24c423d882900ae102c34b878f03ae1cdcaa6493180ae165c2c289311bbe1ccc23f493186da1b3c130482990521e3c0eb94811dde40a420a86bb2a6121aea9a8ee7081e3b8a414c1d70f1e20a47738413081e3bac35d8ee29053075c20e8417083e400435d90248f670474130478f8816015c2f646bb80ae24c46ef45fb8b1a4b8a297c7b30f563f84aac9014879f1a6c38d86ba85f7191c30142eda00a518480681c32041088e02b809683af015c09ac36d06c6477c150408b8a2a230a041c86b00ae0d8c1b491b329b2376a02bc36d06c60da41108223043e015c20580830cda376ca80813503ae3bbc20d808b2085075e2058ddb0cda0db41b18369083a10640458eea826b102c6ed866d06da0d8c1b48ee32012107c802808ba3be01cc29885fa8107015c045822304423b9c814841f083a409417d900080af022c10f822304120bb40418fe5205204d40eb80570c8e14bc81a405783ae04d402b82230116020c814821f1fca0bb4104878f20620f3c9a4478f8faa1f4c92a8665135212a455446658e5e40fa296d2df1ef9075e09a808b0106088c81487d50fa61f3c38c87210e3e40b481886430db24434251849d133904d60458083044640a417687d50f9e042c78f81350e321c848168643105104d6041808b05da042c78f82232052087c7f28057044208243e987cf026a075c778852d0d06249449591b5254e557c55384db1f421ddc96f903509d23df2296c7d30f9e1ee4a69903483af020c04582ed02163c7c02581091e9e040c94541358106022c176810b1e3e012c0848f4f0206015c11190290c4e087c7f280330412191c0e8903524f21ee422d852d0d05020e02b82ed043e088c104866d0c06190c32381d103ae07540418103026a199408581091e524a2c7ab466582062aac0858109169e19943c74b4f9e664a2c7b146658f721a0c492892b236a4a9c7008aa71eda19947874aa780b64ad209acaa7026a2aae08487212a712a9e084953c826b040c085810923d607ec09a848b1e8d07ee2458f62826b00cc3dc8683124a46d44168e0d08b63c9493c8f528107180c0eb81d10c8e190c336805705da087c111820901062a9c09a81fa954f0824111821f05da180c321864700ae19b404181d10c4200cc3e7906120b23e9c02d807f109a46d41ea8e0d08b6410c214878483f707ec3c7cf9900b64aac9a484891fe507ee297878f254e24ac9a480e589124202041d1eb01ca020c09ac7210e3e122483640e58066418482181fb2581020e01980831fee3f9c3db80e52581020e04192a712565514341405780ae0bb4045821f044608248008fe12012180c3218647201a405439087b90d0624ac95380830212122c7a5405785da022c10f822304121f543e9858d06d2164c1e386492a02495430181ef03e607d433590311fca40a481c871f05f6) (ReplayFast.packedGroup 6 0x1f3c3e888d511b246d443891a9012a018c0b184e325820014005416384323f8204ac05723b64db4027c2191f31002e28e8eab0ac23aa40b185a323f1000602b800b04060004176804f200a3f9c10c8fe70f72413c8ed92c71f45013e1768001040611ec0278441012a0f4c7818ffd0ca64df4491923b07fe40821e9c095009e1104101822d257d0256027844100020bb4101800b045a11ec02b85f30c4a194c3e787d1103a49dc38c84b3075e48c433e8923012a1ee468c8ede812b194c33e892711321f3c3e88dc51b5a373c6e685a30b86245475682a2809f0bb4005847b0f9e1f4402785f3012a3a4474c8e970ca6168c2e185df121624344b791610fe61fbc1a683970fb61c6c34d894d084d02563e887cf00ae11ec1e0800b00020bb4329804f0be60f4c101822d0f72207404a8fe087a718945268da71b5236842d185c30bbe242c486896f22c21fcc3f7834d0fb61c6c34d867d124a1d3c6d2404f840608b4027891b257d013e176800104063ff43dc90210bea1894329874d001611ec02b87cf0fa219fc6d38da91b42249449185a31d5a2cc48da923b1af60e4c41583ff1b2a013c781812103ee024a176c00b045a419482190090406015c3e987d105da182c3cf85190a6a3e9c1fe83d31ddd0ff6031847b006624c41fe42ed801608b483282032086015c3ea87d30cd6187c49889bc8003002c11680012086418483287cf0c8e1f4c3b7847b0faa19ac3a940018fa20004313862305d9000602b8659124a248c49591b524764a9c4618001202a0ffc1e98efa87ff194c7644001a476002c23d80570c8e4fdc1ff800120323de446884411dc601749a748d18faa1f4c5278f8e8003191c23d87d30f9e1dbc26d83d700024d4a32cc659118741343c7c6470f1d1966329820308f6015c3e987cf0cb2191c9fb83ff0cfa1c64a96876f09b640847c9803d07ae234442988c307a63c0a461c05d25690ffe02b93f70c8e194c101800b08f61f4c3e782191ff63f847ba803d0ede136c1eb88c7247637dcab68f990a32018c1ff4753aada187c2b489de8cb311ec7fb82190cfa1c64a96908e8407080c005852f212617ccaab452f8cd61f4c3e883190f4112ee220822f8f660262101c00b209e0fd4738414f9b4e36743ae8d8681c30114173940d029d002e11683f500161c640708203045e410c3a98446845f080c070800b0e321964116847b00ae5564220852f045e3bbc77d86270f5619e44928923236a48ecab389211da63b5c55582b0845f002c07082030a5e1964116847b00ae12ec15882e70c4208bc6e588c3124908be02b82b10c420b9c23d822f1f4e248446a88c3a36a4ba426d814c8977002c07082030a5e556425d8659045a11ec2c285930a2a230c8308f851c02231c91d93110a3215b2461c05d0cb211ec31393471b9514be23d9559045a4024a3086590e3214bc33c8923247624847ce84411dc64c4428c84bb0b0a164c11785150ad908be02b8ad08407038400587190cb208b423d80570b0a164c4bf9559045e402429794610cf2248c91d89211f3a080c771931115ba230a117d5590e321964116847b00ae08bc1018a590c4e2ff426d956b1b6e3bec6e58923247636d26e5c71908f6086c33e4db58cb236d26dbc4db0c4e1c6432c87ab09d219e4491923b1da636d698888c38a32230a5fec22d0e3208bc02b955908f616142c98aab0562145463f4aab80ae2aaa52cc22d0e3208bc02b955908f616142c9906114b231fc56ec51515a30ac4555c60b2809296626d84e92ad63e12117c77b07ea16342c98549045e4b6c834422f8b1a11ec3bd859307ea152432c80570c4e08bc33c8925124646d491d892114b217d4a92955e845f4b6c1174a598bda3b5a4bfc0e100161c643bd822d07ea11ec02b858d0b26410c29f87531dd625fc7d185210436367a4bfc00b0e3208b482180e10ea63bac23d8057043616341fa877b0b2614fc3e88da91b3e1e2c18b8d9481c3002c38c8659045a0fd423d805701c225fc8218fe72a06189c33c8923247624847d18a590432410ca818da494b3015c25f9197088d25fe02b800b12fe11ec2538bfc94af3fac3bd83f50b1a0d8c1b485931f4e1524194852105fe365a4bfc22d1263246c91840958c4e11ec39a872f1fde48c47f9893708823c5c08e80949237015c1e940e19fc2408411690090a5e40140058659078211ec02b87d10e6a1cbc80690110c461a6c4b88219124a248c91d89211f3a080c771931114ae03846e748d38f9e1f441dc85f91045002eaa7800a8ea7011480286270cb211ec2c285930136143482687ab0cf2249449191b52476559c4908f8111a63e8a101c04508824a92005c00b0cb208b423d906921124084313820320fa08bc3908679124648ec248935300c23daa117c77b02fa5564a9142038c4e11ec02b87d50f9e10c432186d91ebe3cec22d824900720f54465885919e212447b5400b845e1c7c116800b0c1608bcaa7905508f6015c10195590ea63a4c6e58441257d080e32c822d08f6015c10194611d26372c33c8441124a4afc8da82b11057423c81095671f250ac602782b090533fbc10e8ef28c0f48c460343d3808a11049ea422f845a20a4821400b845a1f543e9822f0016187c1e98607105354b483447538ef654fca914607aab2015c116847b0c0e110438f8aa887a7))) (q (ReplayFast.packedGroup 6 0x108c7759043204a00bc10e805d25ad07ee1b681e188ee475a087cd1b1d223a6474b85c320fd002e02b80010136002c32482b10b0a164c288805323fd002e000800b00a619248ff400b81360004a808057278e0b0423d84db01c210e421b8423021e3b7c7f58fe71fee3f943db862500ba002c3358ffa83af4d347cc414f8f72053a087c0012a0219ac087414f82c64132087c00101c2108c21b843900ae026c087808324623022087c58d0b2614fc8309043205241943dd851b1951038602b80010c92377c1b6808f811e1bca04dc6bb0001020ea818e81209d013e1c1918108bd002e39e92dd12921d7a000c00b0002015c0eb90290c7a198481f87370d21002e000804f2aba013c041800b0e42000423d80570b0a164c04d80e11dce40c47f2891b204a1ef410c8683124a46d44628f7d27ee40d428684e30cca36ca04dc09b01c30384a9b409baab2002c311800108f63b9c81a809b236a249448d90250f6e19e4328936d2071020e027866f000211ec03b80832062043c0a7955903c21994a96903e83c340d42c28593204a111c28684e30cca3a220a7c00100ee40c4337866500ae181a087c7210015020e027800b08f6015c041955909124204087871911a64222087c62323660be418c90850ca21eac39e86790a16248c825894f08521e3428c8dda8107043c2148082821f0f2403b804f0cde002c23d80570faa1f4c918814f0c9a194430f86470e4207848da81fb0d0624ac953810f209e2a9c8ed8fa283f7058c7f387b9118507863378077246211ec02b884d124a1a0c6f491db02c62a9c7d141638f6e1ef47fb414f8cde01dc918800b0c4611ec0a791b5124a4d020a7c66f00ee48c4005862308f61c8433e892b254e5484087c0331c1a456417d81fa81c30114035842d0445013e02b81350016188c000847b200224dc78f804f2692249449591b5254e0384773937f09b611ec5538fa1021e40d4700852c821f1f4c3e786470edd0386000900108f6015c08e80691136409407088c527ee3df2070d001206a380428b8f7c81370004800800b0d5611ec02b85850b26026c81a8e011efa0384173850d09760782027c001001611ec3119001126e3c7c02b821b0a6e3b9a005c00108f6015c0eb9001205a190c0879029029e3b9c02281e70582058c818871f001608647f2936d01360b9c81c90351efa1eac027400b80ae10c478f8039021e40a40b1903108f64d2449291b5105a116c0058735207d058e02b814f1dce4ce412484311e3e00e4087902908f61f3c3e887290016116c41688cb10b233c47a78117200e12c440e903e829f015c08790290c8611ec3e9821b029e4d2481887290016443424e8a4e829f015c2188f1f08f65372087c6430cb5025696091992ac5013e3138e010e5a46d4302939e801b043c97c400b8faa1f3c8994005872e168c59840018002152c3c780950ca60014000854b045a0fd423d80570fa616143e787d10b261434a30800d2ac2405433f8923125248ec456934d1f3a002c2738f79009e111c771814f25e24c4416082e7203214647f088d1067a182c90f400b8a96164c2c2850d08f6015c6ce8447008a002a006c0010a96164c2c2850d012a194c002822d07ea11ec02b85fd001a058c6ce8447008a038410189470f6e24944919367236a48ec960934d00723db4785811d2719080e32987cf0fa23e34462923f118e1c6491d908f103a4d3425e938d1f5d058e27184e51df603847c6400d812a001400085fd0ca611ec00684e31fee3bec3de804f245a3ebc491923b2699003604a80010a96164c2c2850d000a08b41fa847b00ae3674223804f0ca6152c1fa858d0b2615046d7851d1f321ef40068ed0812b0014000854b045a0fd423d80570b1a16142c99009012a143483084e31b3a111c02785411f4e14746d740958002152c3c740058002152c11683f500ae0014223809520123bbc0b193f7266622447c2416382c608b404a9009000a00042a583f5088e11ec2c285930a1a21548304163845a0254000854b0f1e41843dd87ad1fd614bc83240958002152c1fa87d30b1a1f442c980950f6e1ec43c7916f21150256002809504363b8a04ac22d0002152c00280570fa61f3c91880950c8e4fdc17493330eed0256000854b0b261614286822d000a0fd4223847b10aa086c77d40058002152c3c780048013146c004883c800b00042a5822d0b0a164c28680052012418404a804f1f4d0256271854b07ea16342c981550a3a150464c40058002152c2c985850a1a011423d805706da0d8c3299461000a4054101934d1f5e02540028162840711ec46a91b519023e34070816384323fda070c05705620b9c07086430f660782027c04500ae002e090938c800b00043db86530a96164c2c2850d08f6015c002800b269a2364480804f09c6139c80c8f790e7a512c17c82ff23623f8430582b0809f14742c683f50a96164c29f8ea6801716341fa80010a96164c2c2850d000a14fc3db804500ae0db41b1800b012a3ecc28d804e812b01a49c68317022e08147a0404f8f9e3ae4753875d09c6139c72d82e71ef1002e000854b0b26161428680050f6e08642c683f50a96164c29f8ffb1fc2146c74a40058ca6000423d805726da476c002934d009d001602b866b23620be42c983f50b1a00042a591db0a824db43bd87b708f6) (q (ReplayFast.packedGroup 6 0x1aac366844d13e60f1c1e491290796277c4fb85730986244408c81211086126c85786e5082e1c8a165c5bb0b6a006c1e3802501a20b2c27490cf136e279405a89c2859728645638ab514de08ae715813fa35a15ca09dc6490b76009c00d814b079200841e3802521e243bc09d80d1218e19645098aa3016a299a09dc3c721de18c41e490f10c9216ec2da85870b0a008400d87e50d9a130c08c811f0242439486390a100b200e42088a131dca04fc87682cb21ed0216013801b029618f44db813b081619242a5843f088243dc850813f0fca16ec012801b01a2431c20585b50c22021483390fb036e4e14741810b043643b410f898e827f0f1c8778033079243c402e86530c6219242dd85b50b3a09243f286cd043604fc5298ac705aa214403f90ed254e07344958a8d0eb64a3a09fc249078e43bc1e490f10ae6199448690c710ea3fc409f8a5104562a2c0e690ec827f00cc0569122827719242dd85b50b3a27944f989e9027604fc274897b27a60ef2226c4e913d10ef61e383c92252102c2a583bd087e11042b99131215e2434329805d11ce119422692ae8ccb006c012811f0195196e1cb854e8cb310449ec90a08c931f9c31ec9b70c6708bc50044df921a45842d441518b7227a40a880ad1309054600d85bb004a032c2dc859d004e0f1c86584df21ae13a4862815116e21674296863289bf137c1e3801b0b76009406590cb1e4605fc2dc859d0a5a34343f190d508ba22d44858633aade17844d244df878e006c2dd80250196432c2ce852d098e137c26e90c521ae18cc8888ace8c67006c2bf83c9079a4dd42a0462f845e28a2303c0210036497c0034605958651ac53c452d894a14b22f7c0011f9a41648368e831e5917ae08f80068a5b04c44ef4431955e08bc5094427884e2ae435c8a72884f1ac43598a6c8837262411789ae826304c4090801b081600840498131878e0f24098841b084e10c2285d3db12d512f65478a2902823fc2218c611078e0f2409884bd0835109e39b92ca883744dc20a841f0836449a098c4310a161cdc21381308a170f1c1e492ca884f0f241e38427081a104c856413187920f1c09844d7878e0f34a3444bd8c2e360a218c6110c2e102c21883c70792545434790b68863184430b840b079210c4206841909ad12c61e483cd277510c61e386110c2e102c85583c92152104c34790ac884f42a420c90b285db17141c88b5085cf1a6c7e5422f886209142fa822f07920bb417385f9097a103481d42ed845e0f242fc8427081a40fa173c3cb079a17bc2f5859a848b09144f942b19aca38aa122c24505ce006c01282ed019610c420584c30562142c4f28431070612c4449890d0ae6157c4d5450b88620f2443a887d121a25b42b9845f0832157c2068abb08c6434439b90d2856310c42d882b1121a15cc2f2855f0af22aec4d584e18852405a1ffc0210036024a176c4af07fe12bc090824509c20b9e4f485b705da0b9c2a584e7921a15ca270c43109c2243425889e489c3102c30b8611079215cc20c841b081a135e34790b2899306ec0de889c87ff27dc25183ff13c9091621882450ab215cc4869161070650844fd43d3872a4fd2158c98510ea405c4f24245856234ec218861b0c2e184430e83d3151a047c09084a3048a12bc56c42fb8b6222e422f42458036009c0128021277a1f5c30d86170c2218741e387190d621b6412290cd20ea02d453842458c3a184430b861b15b2102c1e483c70d26294c33a829b226242b454e821707720912158cd3b08620f4417d82b1121a15cc1e984a3156d12f62fc9050884f17e482a42ed878e0f348e282ed084d12ee3cd8170886310c44f2849d13bd12c643a916112a2118c22f443193be129c254843088f70cf456b443193ee45a44c24429815a5042213c5b727fd108e27088b487ff0e0c2d88b9d1e0e1ac42bc88b8845f17e42f7822e87fb0e341d943d3934a0b94546433da9860f2426b816f148d0c4e4fd855513dd0bee43a91611f0e13a448c42ed8e9a04dc07c42e7878e0f3443a91611f0e246409b874d0a290ac627184e501f108be1e3901d204217ac8bd422d8c5e2222111c313061d087635086a504ed080e30586130db90786319803f24b65132070c0692659023e02d808e813718a433e408f80621322040c3810d66168c3ed40578f7222aa017c03f07ad002e2da910e8013093410592388003015c00086491bbe0db404780010016002404d8057278e0ba4a8084370406000421b8009013654043da87bd0445002600080e1084602040f0802f0136015c00093c700164fdca80864900a611ec8ff82c109b6302410e8ed31dce00243358efe83c30004a80864903c2180c330902883c3015c0008ddf06da08b40f093b4845b00bc04d805700024f1c00593f72a020b0423d84db01c210dc7c28009044500be02b8001278e002c1749501010200bc3308fea8103015c0008ddf08722424117402f80ae00049e3800b05d2192401786031fc900be02b800b27ee00049e382e91eea3b7c017809b0c920f1c23d87d50fa601741168ffb25e220d446e88db09b6214c49593b5010211d44149255084e3fca116c0010cd65402111c66b20c9080e7f5866b1d0107ee7fe87bd20d1026e02b80011bbe07ec02b800b27ee026c7c08001278e0ba47f395010c9a11ec8fa8439086e) (ReplayFast.packedGroup 6 0x12b40f3c00f0bea06dc12283a1001e27dc38a81e70bae1f44319880d100606bc0c1863125b1079e508828b1311009e11d83ab0fa2186c308802700361874303826104ba0dbc35586d9298a534479f81e6897b203448f448d8fa2060c25e445d804217aa219c3990a9d0e1609b818981520622122c00f0bea1174246800f048a135c20583ff098610cc4f9854b0dca0f241e583cd0ae6242c4b7862f0b863cf43fa8385072620a40c18d3923fa15ac0b788cb152510ce20586170c220f241e385bb22f61a3c44b84330c01135e12289f308ba1234007854b09ba130c21885730b76242c8bd818309ad137622e800f0dca1372318c3cb078e0f3427984f10cf1137624e854b13e615cc485896f140e170c3fa834d13ca152c4f98573121a21d44db82cb91262612122c45d001e1b943e782cb104618c412242cb93e60f241e382cb2a9613743d5c40b07fe181226ec9f30596552c1dc87cf08621f3c0008441093a48c411984dd14190b2e3e7854b0c3618443188431093a1b6426e8949059518c61e4903f078e102c1ff952e8c0b21aca4044d787920f2c5598f3d1465117630d86170922123438b800f0dca128c25484ad13e6152c30d8611004217ac08f845d034a15cc26b86d9230e181226bc7cf097b45ec2dc857088bb27cc3f9854b13e615cc486916110ea11745738aa115860a5453c823b097a236457944bd852a29e43e7917b0b722b3425e829b22fa297222ec54b13e615cc48583c907963b641c98f3d071a28bc5488b470add003e37281310a5a27cc007845d09ae12a42518ab3152e1fcc6a544d78a5a06da22ec52d129e003c0988245848a12a40db4245955e09145094151a94238aa007c131001e054424e8a1282a3003c098822f02a2127455741518a5a27cc2d2800f02621f3c2dd8151101a1edc24684910e2a1274251917b14f6267451980d71ed105462dd87cf0a5a27cc09886e5091a12748bd8ab303061eaa007c52d13e604c437287f3001e0544246845d09ba1ff42f2890b121a25bc43a84d7031604dc3188aa5156a12a43f744d7869a0dec3fa8a8f159a1dac26b47fd8a5a27cc2e185c50b8211ea3f7c18b112604dc31889a289bb08bc3f9862f155e2afc2e18ed9095217941a689af1e22243222ec6170c36054438b839d02621b945098a2912621fbc69c4151801e009c00d863d101a054450c86310aea05220a8c1510c79003e29689f30fe6186c308861d078e136c493897b0db216f43b788590f6e156c48d8947030217144868911108625fc1178ae3157e003c3fe9053225e453422e84dd11611ff63e880210ffa45ec2f5860692ff14b44f987f309b616f43db89471222210c42c855b0c2218743b7861b0db20f1c50f8a25142e1ac400741518a5a05444f9497b924e253e29689f302a226da4a3c5730bca156c2e28a3e924f14b44f987f30dca186c30b80210036009438b848d12f61f3c4a78927126212a452389b31452032c2e285e51216243443a84bd2952251c11d800722fa4f924a7c6170c361c5c1ce852d0dca34e40d284c3140e1fbe0d2852d13e61fcc30b8611004e008400d85c30bca242c4b787ef0ef612c44a7817692f7185c30d8717073a14b44f987f30dca18440138021003618bc2e185e5121625bc3f7877b096224c469c81a502ee130c4a7c1eb01221a4470549318a5a27cc3f98927095224c2317c62f15e525362e185c5148d1816485890d12de4584a6d94870c0a2bca4a4c00106da097a4a3c3c9079629e479e8a2a92631fcc2e18ed90bca0d341cc890d131a282c7888a36924f14b44f9813115661eae5a08a32801f1b9488a91430e461fe43d5800e9237186c30886d90a5a27cc51e8a3f146e290c51c86b10ab6501a25dc52d13e60f240138021079a0c4c25d854082a31694372883d13f627dc0a889bb0b8a246c4ec83a1101a1794485890d1222243c8af887510862104493857f0b72200c4f488550ef651944e683bb06560d143e286731379249e40687d1236e1aac3918673137a000c3a8917b13a6174c78489ee923705444dd89fb107a27dc1ba85c50b4a179448b82890536211c4e489bd27da07ac4e9415182a217743db85b911a31e3c468415193f6006c012898502a227bc9c783ad0f6e16ec2dc80cb13ca21540568573121a21d4449837513b220345418901a32a43620a8c9fb0bba14642e0855502a21edc0d741518b7616e44f2856d02a123d654086b1151123661bb8f0691a703b40db48d18952277a465c22f136d2316508822f1511230e1d781b08f1f102c3c7474f87561d3a455c7e90765226670c8ff4912353c448648898f661b34a378d0c8f6f060c3db4859944208bc57548558ab627a2414c829141520f625783c900420f2c01285d70e06126c4158101106b38643bc482b9c3229a2414c22f14851fce2d285a1142d1f8e80983ba8f6f1f4499347b38d9a1f92276d46511ea13b23c7c57102611e362dc8753902e50d23a7c70504ed1cb636687008e53205c2ba46f3a2ce53a233ac38d0ce91aee19f93ac8d270f1c1e6876b0cf316e428a467586e2337c6824665865e3b8232cc3cb078e1b5c06291a48c630f1c1e6844d8b72143a09dd17f031502163248085027626da1dec2b3067e0bca165ca17144a283c285946a827716e431940858a96192431e85b50b76021409d82cb0fca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3a192d03f20aa16342c98ddd1f690c3600787d50fa6104c206906920421984106c63b0c3d038610480011fba08340708f0284c7408483e80011fba0db42cb85851e76098c23f82511bf90b2e007826104be028c8f3422f801e0e8c159916d1fd2061c7e793fd1c35030e1d09002817b003c05e80c2834334846394113801e190c8864007801e09cc003410180324a52066c37527d9006e3be9462801f003c26e89f2801f177400d800f036d021607683a9238d00f62909092801f003c00d84dd0361009e254856e801f176400783c9079603bc24d402186ea0ff200dc0cd09ba27cc0108085129a1794485896f004e006c01e800f0202291c76694311459040606684dd13e60084042894d0bca242c4b78027020227247668a068203033426e89f3010a00f459e8a06819b006c01e84dd13e6168c2d285a1142e19645124085810a203431e4085801e51d2013c08513ed00860d2801b801e033400d80211366009420d402189ba27cc06680211342168400d8085135200f400785c30bca242c4b78ecd22ba265a012c5db06250086066801b1312060c11789af0f9e16ec8e5401b819a263404289a9007a13744f9801b212e262411789af097a26cc1cc8b3d2856265a00dc4dd13e603344d085a1010a263401e80210036009406581130202009c59e89b2822713744f980cd1342168404289a9007a003c1e483cb24e2126c4cb85d7072a50ac4d940cd8226033400781a10bb60c4c42c41a1940e0334186803d064a003c0d0915d0595068601e84dd13e6170c0c1800f0f9e16ec510917b0b4a06842f29271121653245434325810a2b7a186c4dd13e6170c042803d001e27dc4f28da3121625bc766915d13910b2e26e89f31aea18bc0f488c4822713744f980cd010a00f456f8a21147e16940898aef167a0e64a158a8682270334089885882a30abc18640cd89ba06bc26e89f3019a054400783c90796060c2ec849b01fe18f43e7917b0b3a16ec2dc88550ae6243443a8a071d5a2cc45088a81069a0b2a066c00f019a176c189863c82a3003c3bd8151064a0cf404283cc88630e6c25f43cd93ee281c4dd915b13910cf63bd800f1e5e281c3bf833c878f170c766433d801e1dec7978a070efa181a192c03d001e49c407f80cc83d30e5ca15415187420c92098c55b2961021631e803d09ba006c3669049102e1f9444484af24ca0ba49c2403d936e13744f9863d03d241243f98085007a04c40a885e5121a21d4a4c89c2826327cc41e85bf0b8617142e0894d026211ec0c186310f1d07a604281e88627203490e41e9938627dc14b8984810b270c26e89f3136e169426b86330626243443a85b90c220f2400d83c7079a0dfc6b5818b015204dc28a869303d210c425a808513be1f7c090824b214644242089106862713744f985e50ae616fc2e185c50a960c4c19e81a5097612c226bc4dd11a112fe19f93e889671d546be44878efa47e20f3c3b9046505464c48993090e05444d04131907a180208bd3d11219044e007880d28e9033626e81ae807b163400783c90796126c3e787d109ba12cc01e813113e6033424e8a67155e044c55940cd8f9e12cc30d86110db6045c01e8131001e03340f385ee8967129c250803d02621f3c5578a670fb6045c30d86110dc2033455186b910510ffe0008fc51f7a138c7ea41178f9e186c30883ff0db6045c22187d109ba20743e7800106c6161400786110c3a3c0c7ee90890c9241f41dd820d0ee21c741a28a5487ff129c08bc03d026200043e787d114ce2abc55981170e6e1ccc7ee82e7849a41f208bc4dd13e6044e2e19425155100f62c28617007a10fcaa586950022192201ec1170f9e186c308803d09421b6a01ec11708b61f6c2c283c907960f1c23f811307fe1eac22d8001001e0f1c01e90111f7a402438d824d14e612cc533403d8002003c1e482e7007a40c47e0871b0c9e135a173c62d000241747e4871d1c520934173403d8042194c31680010e42135c01e93e30412086c44d8eda807b0004019803d1db64d647b843ff8002003c1e483c7205a41b47e6900d20b21c7c1078657007e18d420793e2822f1f6c3fe861b0f9e184437080cd10d61a5408b84bf0f6e11041ff47b780021f3c91882330f6d12fe3fe800f0c361f3c30886e10d2a0ee439c41178f9e0f241e38117097e18145518a670d722aba34ac3630c2e184439b843f0776089c34a486b90521cdc83e4829878e40341e4902d001e416420785ee819b006c012811301991ff630d87cf0c221b840f3952d20f91f6e2c6800f1f3d14b641f87da89bb17d4296400f89ba27cc255800e8fdf000412e47b794a2296c35c8a488cf303b45a34627aa4e0bba303c3c9079a274c4f785d502de1522300c4a7156515ae1c98ed889bb137400787f3107a1b943838a071baa272226ec4a1001d109e85784272169135e313803f041e4f8a246c0ed040911760888006886338ac4f24427881e42f2122c8910bbd079e2138ae314ea1ad455f408587960f1c935400f89ae079c04281a5048a0eb42ed800f095234e4246856f0a6a209c541408583ce12a44fb81e709ae117412289f30fa2003c2a586e507920f2c1e685710ade174c8bd863109e216742db88290b8a1c542f08911121e210c420843110b219c439188f5072a53b40aa85490ef61fe404287be89af) (q (ReplayFast.packedGroup 6 0x3ed449088d511ba236c8f788531256247403f8297013502560478f03212601ec02d903f00ae0c5c00784170ca600047ee86290cde1f4c04a928f013605f438f872121121c9483e4095882e00047ee805d1daa3cec0188653124a248c49591ef24764a9c48e931100fe09241268519020641f47a48479237d023e03d805706da0d8c0478067044a0c5c04c92a51e82123494b408fa126016c81f858d0b263ed42a4852100b640fc02b822500d2367c04b840f008e408203dc001041e3f7202dc0011fba016c03d820f20d101ee02d80e11f26082408e909300ae00047ee858506d2164c32f929f211e0bd416981e3204214542748e4900f6415434b84af252645545bf407b8f5a395202dc057012a415402d808f20d218ec03d408f812a415402d80011fba18a40478f93016e47bc492888b126a04748498489211206e423b817b1e7506e632880011fba18a433787d50f9e21840be867b2a661c649c5907c82f700047ee862908b611d483e8251079d023e0008fdd0c52016c04a90551be61404320921720fa116c0bd8f3b04a2071c4458935079e023a0bdc05b012a4154280907282e7191430140b780023f7401d87d30f9e07240b982c1068e423a02dc09520aa04748499021037202dc781805b20d205ec7da8533088905ee55380011fba18d401f87cf109a4a9c8da91ef125600bc0e4817b09b60b0436f908e80b700047ee865f2532122c7da82ab1ed6016c83e8109049a214205bc1b9016e41a403580011fba122497f90891d063cea0dcd02103f641a420e8f030cda01ac04a905525fe3cec0008fdd007e0efc0dc807309163ed47b5805f03fa3e4c091809f106e223c9bd41fd80ae089499641fb80023f748108635007e025482a836d0cbe0aac83e825f24de223c8f985f50ae2136c1ec845b08c63cec08f80ce816f197c810805700023f742c283690b2601ac118932d253e3e4c17a908f0a2a02da04ac11d0b1a164c2a581fd03f604748498057012a4834834409580023f748108635007e015c3e987cf0ca21ec420c809526ce48b48478f93124a0bac09491b5085600bc02484db28b2098a0fdc66d0a9604742c6859303f607f62a18dda83f7047484981e320d200047ee862903f6376449291ef03fa3c0c018891d0c06190417341fda696015a0fdc11d03c641a42a580570b1a164c20f8f0300d610249a5854283c7003c3ea87d30419078636f84db005d04762978056811f1224844405783c241a402b808f023a3c0c0008fdd042a40fc11991b283c3015c0478ffd00023f7408e8f0304220da40f1905503f6424c0fe908f05e20b3c39e8e4d03c21054810903f0c76180a0fec00f0faa1f4c31c8b4e83f7015c95841e380ae078c958909283c7003c7fe83cb00ae023c08e80010faa1f4c1b483c905e2393472382ff1f6a1984039861f207e18eca97408f9ffa023c95890930f5e1ed484783c920a9023e7fe80010fa61f3c3e8836920d207ec3dc952320aa423c3d086990c160cf202bc08f207e376c0f1906900ae07eca91853120a9015e08e8f0303c641a4047903f0c0600047ee8ffd0062084417c8057211e1914810841d1909078e047903f0c0619b40fe8ffd00023f7408e8f03042200c41b183690c7218ec84790210142223c8f98e0d20aa47a40398328811f003c08e8ffd00023f743ea836d0fa60da404790690cc2187c31c863b0c6e543c847952f20fa097c167824d1bcd023e1fa8ffd00023f7408e8f03042200c43e9858d06c61f441b48593082e18a41148fb50652023c42691ef22de078c0e4422980023f7408e8f03064e548c10a41fd84523ff40008fdd023a3c0c10880310faa1f4c2c6836300de07c403a807103fa07dc7b581a3207e17fc1929069082e194c6bd931d1a910c967fe80011fba0474781821106d218e431d950f211e54bc1678d8684533ff40008fdd023a3c0c10887d50fa616342c9807500e240fc7da82292126152417f85211b2e39bc0fa952f082e17fc31d906884531f4c3e89342823b01a47fe8325023a0f2c0008fdd041616143e783690b260f2484782f107f608a49968d911b1e145492143c980021f4c3e7836907910f2e0008fdd0fa61f3c16082cf282e423a1e4c6390c4e505a08ecffd064a078c08e433da512140c17741e380023f743e782c1059e0b3484793ef1f2504768348325067a4a8c81f865300023f743148ffd04161f3c08e9241204200fc20781c9111e47bc8f98925005e0f5433e897109b6116c38c81e320f904768348325067a4a8c81f86531ffa423c3dc811c867b41a484986512a460c947fe833d207e04760008fdd0c52082c08e91ef124a19eca2a87212042242483e411d80023f74532922f1e763e4c08e931a867b0db41b183690cda01cc19483c8864b0d8c1dd8ffd00020db482a8325067a0f3484987b508360f2c834441ba0aa3ff484987b50b260c946ed858d0a86180c0008fdd04160da411486392a1e4bd499b8d8e879b0c941b68363079a08a48ef93a6879b0cf4192905506c60eec000836d20d207ec1e5c419204212248ef890921121ce483e825f0e3a38fa19ec3250c06415419e81fb19090f268ef91ba867b00047ee8ffd04161f3c1b482290c72543c6d38da5211e1d5c6c343258fa616343e88593064a45bc29f4325a0aa40fc18683251ffa1ea484987b50a36) (ReplayFast.packedGroup 6 0x3b7c49289231eea01ac91d81d681071f4c2c687d10b2645bc04140958c521f4c2c687d10b261ef41099151012a025c2fe9035026a00fc31487d30f9e46d48f7802f01be072426d82c10eee18fc126902c812f18a43e78ee71df610f494782c1124a46d40f04095842618a43e9858d0fa2164c04a8097026b24946ec916f2071025e8a89035007e1f4c3e791b523de00bc71480df0392136c22d824905821ddc31f87852059025603482130aae45443de86290fa616143e78593087a4a3c1608925236a00bc26d93b91f1a078c3bb863f012d01ae09480430855016e00085970b1a16142c98fbd2496194c0008fb90f7a08642fe93671db64f347b840338012026c047800100b63ee43de80330e3e12247e8403380023ee410c8fbd00ea180c3418925124646d449d806b005600cc01c8edb11f63c4a035c0011f7a18841eb83ff0c7e3f34244848b1fa23d0c3278dea80b7002404d808f007a1f543e8806b012a047402d87190e3e4c4c7f9405b9fc204d43978ff30c9e1cd402d8fee826b083c3ea87d1262638cc7f9826d0c9e3a0c7a392a11e2d04761b6836323bd0256337811c80d7026c10987bd0c061884004808f007a00041b687cf0fa201ac04a803f026a072444791ef23e624941ea922d0d06116c327871901ca18fc12f8e03103e207402b81638356033a09ac09b0012023c30187bd0cde01ac04a8ddb007a000416081350c96058c39a8e9282c71f3c3e8871929ed04d601f82130f7a146431087cf0fa21b7c26d83d7119a46d48d489250ac21a0c2ee87191039025e7c48f910ca2016a04ac00106da405431f8215049a097c60b406b80020da43a682cf05e23112004c09b0cde023c01e800106da0d8c1b480090e9a0bc403580952a3e1224301848b0c961cd409a841f08323b8c7de955b1e960b3c8ef809704da38ba09ad51f091201ac004874d029e18940008fc5200a412c109841d007e193c77580a123de249404b867a812b00f4047809b00d600243a6814f00020da41788625026a3f1410981b3012a180c320904700f609346f740958cde40943299531293602548f789250e4219ea04ad0250cde54c40008fc5012a071209ac06b00121d340a7800106d20bc4312841f082604d47e081b91dce084c484902d02c640c43279533124a47bc941416380023f04397807b049a1c846f64135883e04d403a848902e63bda09ac6030c8201d420f813502e63bca09ac64f083e01ac004874d029e000438d869b026a3b6c24582131d9e54cc1f68922826b01ac004874d029e04d2035cfe72a52058c20c806b1fc205ce0909328801300247f395291fee106430186451fc100260b981fd0012104c20c820d036a084410a8603299a547a10ac6450c7e4032108d51d2029083620c8413041a180caad864501c9083600787d50fa6547c81a90310c8a49520dac0090f7a104c000864f036a547c81a8fc10dea084c7be953323ee48ba0dac0090f7a05cc0fe813580020db4336864f00d219bc1b1848b026a477c104939319aa54cc4928929126622b409093b9036a188c3558d5d08b60f3c97f8056836b00041b482ef05f2082425581b5075e0cec0fd80e0801305cc0fe80011f8a4134314820d2a3e40143018489007e122c31f904b1ea6411c327871b0d364e7449e91ef0011083600780011f8a084c31487d50fa6191437a92550c3e3e04a4d904b0c9a19ac917871b0106398a0b9c41f082e1074826902502e640120feceeb1df6104c20c8ee702e63b8a0b1cfe7083e3b7a0a7c14f02c63f9a0fdc7d30b0a1f3c2c987710dbe191428741e38dbe4a1c28741b98366104c0be41b39fce0b3c826417da06a0b3c7f2417b8faa1f3c31b86d881c300040708fb91faa0b447b840e1a48a0b3c1698f748137026c01e87cf0fa21cdca7b40b780023f641668f908137023c0008369013601a405b80e105de4bfc0008fc906da3ca412e824b182103869e6809a816f026c00080691f923fac16693b91f09026e0008fc91fd6082c1b48233016e0bc483082cf1b0e026c09a8604813700047e4807b1abe0934125809a816f04740008fc91dde00c41198feb041640a4070805d016e402431a842f1dca3e14794817b20ca14ec52b417b801e00047e480310faa1f4c335861f0c7e08b482c411d800208cc09a40e19dde40a430284150116410a05bc0010fa61f3c1b486f50c8a0bbc3b8409b9e52232482c408f811e00f204bc71f0e42412c8368419293902560008fc5049a526ca8f408f8772544a045c7d30f9e1914a9d40578002022c02b8fcc811709341258f2c80f700041b6825d1192252202dc7210c5a00fc12694e080af093c789403d80ae016c81f807b20d2023c045905501c23e4c0008fdd012e408431a840d1902231c91d809b1e0613942c985850a1e483404a936d1f6a00f4743409ba5e214bc849408b80f641a402b8097011e0384104805b0b0a164c3308095253e022a04bc00f00f641a431d87d50fa62d3a047c07b20d2016c02b809500f641a402b822700ae016c81f807b20d2023c18690550d2e19840d9952f252613042b7408f80f641a402b87d1011e1464113956d1b52554c6d2408f811e01ec834805b00ae02562c68593241a14bc2a4408f80f641a402b82271b3d01ee02b852f00f6016c81f865300023f74849808f1e0600c402e8417012a))) (q (ReplayFast.packedGroup 6 0x48c416740a1873a032c1b682d3035e09cc050827685a70da400082ef05e21db40a542d180ae0b3e6b88d731ad24aa466942cd9cfe0b945ad42ab9e4a401449b904a84e71f543e9805084c700041b6894904ba1c9c04a40cb873a0eec0d587cf0fa212bc40e401d803a00540654251839a08ec380917d288a1b4c3ef8d6d001d08c62a88b42845b16bc0568d66845346aca3841c38386200a0dcc5c10371089e3cb8791007508662448544842b171467942138b86167c41f85a88423100c67241138476044a107c23b238e044e8c3811304b908362e788130742200a0fec6ab249d04ee1ba813b0041078e2888f610a19078643a91611f0e45c43ec41d78b9e16d440181c3100907262d5814109d9071e3878709007507163b593c926ad070e33191b70d4200f20dcc59f0bc5050e7c3814312a106d63d293910f3d06ce026847d07e619143f5400f801e2dba0cac00f1eb103d600780f482fb003c5a44173801e3e0a0a9c00f16d105460078306829f003c3884135801e36e208ec00f233d0456007907a81e7003c6e340e5801e1be2070c00f25d9037e0079246816f003c7df40a1801e03ca04ec00f1efd026e0078fa8812f003c7934095801e266a047c00f04e5022e007910c8107003c37d407b801e52fa039c00f296901ae00794b280c7003ca2b405b801e452a028c00f24a9011e0079222807f003c236403d801e054a01dc00f0c3d00a60078028806f168c2e18b310bc60d3468540338b46170c296402f80920272004c09b0cde023c000803f046600cc0aa803b24621f3c6d3803d0012152c01780d50be636842d1819503363522017c09b0cde023c000803f046600dc0198fd30cce002401785fa8067026c337808f000200fc1198037007a002401787d50b2e16341b187d106d200cc037849b0e5e4c4a01fc069007600dc01e808f001200041b687d106d24bfc12e93b902420bbc01f80e10386015c60b403f9c4e379c13e8b7c807700f4047809b001200bc2cb858d007601a4a9685f30e5e1cd497f81210bda15bc02b8093041214640d7802b008e126c0cd803f123a221c445923b126a0144800902d2062250478f40518ca6103c20080631f3900fe00085970b1a16142c98fbd081e492a01dc08f01360024017866f000248c4119860500f600f400485f30a96023c00087cf0fa20da4a96808b0e6a0bc402880e11b22364c6af8d8d00ae170c23b89151b1100de01e808f01360024017866f00020db41b183692a5a00dc9188233007618142f9872f0e6a022c03d827705e2046401f80e100a314042b8403f9abe015c23b80ce8077003c01e808f013600243378001006e08cc918854b0faa1f4c3e787d106d236946d38da90bee36842d185c32962178c6ca890d03f2458430f89031b0e53f42b84037807a023c004802f2a5a0db43e9858d06c61f442c985f30e5e09dc08a85ed0ade07bc0f587a1035e066c2a4402f86d2376c29883630cda01cc194811d23750026004802f013619bc0478209246201a49984033a74e0ca40ff4009805e023c01b86030c8a002404d814f00020da417880331c9a038402885931bb6163437185428067026c047802f006e180c322814f00020da41788033001239343348ddb0a32180c322864100ea0384028803f00b62494494892b23de46a4953803b1f5e0b3c7cc403b8ac601ac01d82cf20e23bec0e3809302363cca01dc7cf00763fda035c03125f9016e30186210cfe1a0c32780e5059e1c847f7403f800214643e78fcd1faa00ec2b188ff12561c84341403b8eba321a01bc033006e164c2cb80010b1a1614925803b011e026c0418009007e1dec29f8e8e807f003c01980370b26165c000858d0b0a492c01d809b011e020c00487d50fa63f64335861f0c420fe201dc0010a32146c28e8fd90f523e5a01bc00f011e026c041802f001200043ea87d30b1a1f441b485930c5200dc32286f50c3e0bbc326866b0cfe14fc49291ef007e361c7288e4b039207cc01d8e410f163e4201fc00f013618a4047808300121f4c3ea802f006e191430f86f50cd600cc01f805b0a360fe202dcfe5059a3df201fc0b71ff500de007809b0c52023c0418033005e002400087d50fa616343e883690b260bc401b86410c3e1934335867f0a7e248c7478da51d32393491d85c703e605f49a68e730a360e4c0a8403780020da404782f10136020c00480371fde41c41678e4c806f00041b4808f05e2026c3148083006600bc004803702fa0384329928f00a2248c91d934d007e1b8c7cc403f859e1b8c7d7403780020da404782f1001209344a48de6806700bc004809b011e00042cb858d0b0a164c7e28fe70c52084c019902501064a3c49291ef245e3e0437a904d036602840e2803716a6232402d4033813600047e2808f005e00241b486030c8a0bc40a781b31c9900be004809b011e00040198fc51fce4014109802f0c0600fc49293492a4100fe0008fc5007e3f9c109862923de037c0e4806b036500be0008fc51fce084c31487d30f9e4094041843d251e0b040d98925236a47bc01780df09b61ddc035c63f00b7093482340338012026c047803300b618a4041806b1fc240041098653251e2494491892b23de48ec953922f269a1a747bc8f9d1dc6010c038809314ca046c78d406b810602547f2820f0ca618a42fe928f26ce) (q (ReplayFast.packedGroup 6 0x29fca2d829f133d0bee14a8181078a0f0c7a685cb053e0a2417d899f158216ce53f945b14d50bee1df83c305f514061df83c3146a140450445ab82de1e6ca164595877e0f04201845909da44941f0807a83931d6c0e4458d90ea3ec22b7c55713c50aae35888b91e0d0a8e1c6837702760a8c155456390ea405a2b0c5b1077e0f14275875513f1155e1df83c30a0114b60bf852c8a77266401f89b088530efc1e190450b5e10a2297c3bf07861c74232452d878a0f0c2d780ad092d14761bb94e88a37204c502450f903606ac4da89f5130645a427744f58b9613d2286c5b10b5a2852281c6b108bd140635882fa89eb1f241e283c311663d344bb871d0fe913be24f89e289db1754a1f44e983a21a2411944e58eca00ea20ec1352735105e6f080e08823105c89884112275105e20e84172251107e20f8cc4861b457c4b7830c89c712fc26ed1ad05d5135e2d6951883970e0c0e544cf86660cbc62144c198a20cb463b435980920d640a543dd871a0ddc5c385a307661ed43dd941b07b912fe2d0951889770ee40074369874216ec1b444b1988a2f0c0a08c7e891b1a849f9447fa5de1f9a23ec0ef036d0d861b0858f100911ee358804e88ef0ebc6eb447382aa4e8a237c3a9067911b68d98676888b51449ae87fe887b017c04f883080ff0ae4a464031806218a44258887124601fc91c82970cf910ee26791fc87e30fbc1f8847308de13bc2cd442b803200540bb42ff82460bfc0b0441f999e16a4665420f830a018c7e74091874608ec0fb820f083e10ac048442f871a170c4bc442b8746471c38380c50152106c0f58c0b0856301c3588bfe8857250c5db420f87461f4c08f820e883f0e8c15c82bb00c6083a20dc3a3047607dc3e7841b00c60614a3e441b8f9e0e8c11d8fcf240a083a20cc337068d10560009304838b16e40e24231872208c200dc5c30035104e0c1913c811f202404740578756015a207c0490dc510362dd909481370d7c04d44098d8a3c72200c0011fb90c3e1d1830e86d70dac7a843ff874a13d21fdc3ab100108067a491be81eb53bc10040e581ca03d21fcc371117d04761d3811c87e718dc99e43ed8c6e259216ec00105b9037e1d380de81370db404d43d98ba6089c40143d78ba60f561d08368879f0aec3a543cd899a0f2e2b48210879316945db4369901a070c1894367a10e25dc1b1c8ed285d0d1e45585e283af202c0eb433d8f9e0dba19dc3ab06dd0c96088825c861b351439d430b8b5e359a183c07905c90bae1bd889285cf1a3c33890da84e719c413942e39ffe3cba151c74d05450b4e244853e85a3173c40742cf86ee0cdc3798902859b46ac83542c38aaa53b2155d36f076508c60af8230854704dc2d9427580120ec2139c3b312b61f12131c5c507022e7212dc96f115e09ac3fa42518abe52c20f2c4390882144a0b9d1fb119d032e41291b681431e6c908408f8d7a023c402857f236d023e1af91b70b061aa203ac097240d015e3828806805f02bc0568cfc80232e6c5aa8b5d0d622d82007c00f1f9e047c13383af0492003c7e7802f073a3fa411d836727fa02541dd805705e60bbc0e692b9011e01a403a822f24fe032c3b993b101ee1c5493f86e50b1e16540c180110142366c6e087811b9d03de2c785950a7e17dc2b240a1a4fe060c0508d4681971dcc0018efd20c640dc7fc84170ca625c4390924d05450286372858f0b2a3b7475f81550a92032c16180a11b31032e6df80a18ec603ca008cce71986335c76e926302aa152466e400f805e0e7411d916b0142003c1ce80570142096c17b823b1c3a18fc008801d01fe04449c7401d811609da008c0a100ae0e741dd8011003a096c82b401d873a0044050802f22da45ac11d825f14be416c0259185023e0072008c0a1073a00bc8b5823b0022003e12f81db0096003a00ed261003a0812008c0a108f2015c050825b05ee18fc3a686ab01ee02a41ce802f22d645b411d8e1d1fd20eec1d786d90c261a8410e81e5012a03540889319009a3bc4008876f01960b940d485f1102652e40b987dd120e2efc5e9843b24c61dfc69a417397de319c660843b24c61dfc75c40cb82e606a42f8881329722bd43ee8bb3171a032c59b417397521f7459140f7814202a41ce823b1c3a00bc7f483bb102e206c774808305ca49c404a8111018e35b46e88ba916461d3435587dc814300bc8b6839d22d608ec8be825d03b202840b980f70409061e8c5890c82531b5c40e40cb8876498c3bf8ba6814308ec12e839d230e190c70e80f300de49c202bc23b005e0e7402b8fc301233f3c1b74057873a08ec02b825f005e0b8c1b78091018a060c7074091873a08ec02b825f005e0b8c1b78187023e4de202bc39d005e1aac001916d047601247f4809507761c9c2fc811f08f2007418582050e2a094440e402f86d21f3c3e9800105e200bc4a4863f0ede0da400082ef073a0db4017825d27fa0eec3e787d1028a098ca7b402f873a0eec2fc836900020bbc1b687cf0fa20e741dd8057005e09dc397881c80af0da400082ef026e0bc43e987cf00ae010c0a3876f2a1e18fc918823305a1015e1ce80cb06d2000417781370012102c17887d30b1a1f3c3e880a1003e051409481af0ede068c31086452a1e18fc02b82750bde024478081eb088210b434c82ab24da0b32048c7cf0122) (ReplayFast.packedGroup 6 0x11966b18430884b16ec8c284510dae166c3a1902b0a0a19148ff801909b10f760e68ada825f04bc0bb4229845250821e2c12f063a05de038817687871fa41ee43c181b221d48b08356877f204c3bc435785560e0c2d88f87031a3c1c091803525350d461bb9415108a4fb21a7c90b1b450c2e4488da282c316bc1cc830b172e544207cc2ab0eae017c8c180f912d6048c09e85e902c22544956886e85570aac4fc85f709fe060c1a7852d0fa20ec4155854b0b5614bc4fc855f084a26d44eb89d113ba278c1998387045a12a44c1434f8a5e17cc155c9f909fe14b41d6852f113214bc1a885c1084a0d5c54d834f0a5a13fc15583c1104e12542ae43578a5e143c1a8c34f136a14bc2d2817f078a0f0c2f693aa869f14b427f94cb13ea1384296834f06a20a7c2be899e86a313841a8852d09fe48cc8c28289052a29821a7c34f136a14bc2d283bf078615cc48688e708ca1aac4f383511f750d3e270852f136a0d3c2b98917108e033423e4351936a14bc2d283c50a36178c1e1817f27560d4448b884706ae14b43e884ff2996119c24b89f488cf14b427f94cb0e9a26d429785a5078a0efc28d85e3121a23cc275890b11ee10941e08a99153e1d9c3b08467038e2a5479785570ef6408c54d451b8e9a14b427f8425136a14bc2d283bf078a170428d8a9b29962a7c2338a950aae147c54c45578a5a1f4427f81830b72155a28dc52f0a1f1704287847d88fa27b2287c9b506ea14bc84e93ec88fb274427f8425055611f45a344e1884a275a233c52f077e0f04338851b084110963098a05136a10944ff87c90a5e16940bf85f10fa21384233861689ff143c4dc44e189c214bc4da842513fe279c2b9935b0ac1138629789b50b4a0f141e1842513fe1f240bf93ab0a1e184c27f8a450c22060c0d289b109c22b042b7c3b1093a002227fc52f136a16941e283c3084a27fc3e4817f27561f4423344e1936a14bc2d284e088cf14bc2e0842513fe143c30989b50bde27b44dc8183076215ba212c9b50a5e16940bf83c50786186c296842509fe0f542df93aa884b14b430d850f0a5e26d421285bf06d215cc4f189b9034a24344c188e708cd1096296880d0c3626d429785a502fe0aac1e283c1078610949d5461b8c26281430b850f07aa176c4dc45ed8f9227fa287c5ed0f92143c4ff45ed936a05fc29785a50b8a17c2287c61d0bda143c2dc852d07ae275a296c6131409143e28781910c260aac30d450f8a5e17144da85a505560f0430b852d084b143c829903d084a15c230ec1910556230a30bc5f30a5d175e2eb83d48bdb27e44da852f0b4a185c2f6852d0322184c155856d20a6186e0d8880d1409185e0c88613136a14bc2d282ab0bee14b40d884ff140917de2fb852e89ff16e41df880d0c06407c27f90528c2714bc2e189b50b4a0f141e194bd1695184629785c10b862b52303c70907b118162668daa8c0720343f34601855e0cbc8c4408f8dee023a2ffc4570d8625722aec47d10b5143679784cd0bb6157442d43e587ca0f9c0e3850d01c24234797453b8bae14ea2fec5d500f6068a171c2e310b517ee2038ce48bef15544f645f582aa50fa2f9c9e70ab627e22f8c3c3078a22d48f145ef940a4cbc4fa45ed8bda2b4c2ad8ac48bdb15542a68ac88b8f1d341de45b3855215222cac569237915f614482950b65157624c85488aaf4bec2b485948a77200c4038703104d14be15589f08a5b0f141e181810b8a4eaa28fc4eb26b615ca28dc57311be243a24aca830a6a14f489c435591f2243c2b9434f8b820efc1e2859f28e212541a7890d0f5e53d21a7c3c50786178c1aa890b06a20d3c45a42cd8b460b34481450d8a1a47f2287c3bf078a0f0c80f901b27550d561e283c3068e0d541ab93aa8a1b134405b43d58b720f52280c5db06d113d62eb836889df175c1ea4495878a0f0481191af0371119e1df83c3015a16bc23342fb880e024a155c2fb0556275a17dc4ef035612542878501136a06ac2d782fb09c2260a17dc5af02fe06ac0d483c5078613d44d889ad134e262c3e5947f102a172c35582fb132113d62d781a9077e0f141e180ad08ce23bc475887d112615f427a8a410b962bc227ac1a9007e147a24ac1ab035213bc25289b502fe16bc2ab849509ea2ab4518803f28fe2ac435587cb0b9614b224ac45b077e0f141e189ad0a1a262ca3f87cb0b961aac24a44f58b5e0efc1e283c3015a119c47488ef11d6237c43e889305d615f40d489b90b9613d4574803f15d913d61df83c10ce2108427a851b13fe15d44e5451fa8fe1aac28f87cb0a5e14b42558a1c8a5f172c2558a3a8a3f0efc1e18a2715ca16bc40a846528be29da280c03f08b614049a28ae1134e2874270c3bf07861382287c8190a1e27fa286c2ab133e261c29d8557135914062868a230b5e2af227ac55d13cd125e9f6829507660cac19b828913a227044e5822f138d10a628f8d0085570aac27742a38b620a8a17dc0b5092d0aae15584ab13e90aae22d82fb03220aaa17dc9b5137210a40d3898285570aac4f189b513fe13d414f84ad13621f2c2e582fa89eb202c21484ad0ef20a244ca42fb8b5e06041e283c3116622d44bb88e50a5e521c50241d78756075a155c5010a1a0ddc1df83c305f60aac50a42fb8716060417d86b10b8e13d456045c785120a5417d86b114d6)))) (q (q (ReplayFast.packedGroup 6 0xedc9bb473d835e0edc2fe4739a8060992399c1cd1f4a45f2392c1af033650b2390d1bb2a191c7e2ea81a30e3b17549aa8cd50a7d07fe8dd948b28a207fc9ae91168b5335fc6c285a91aed041e083909f0216430a084d0b9021243a2083c109020e42622accc330ab230ba246c48d0db11c6e5ec81e917d51c5e5fa821517a91c46130864304b91bde37b8bf48c9714b4325467da59e1c5c325867c8deb1bec2e891bd0dea00241b747059976330462a8497192d1c0e2e18bf08df7164c3a4836e85f7084417d8ce48df3134c3a4900f007505a60b4805b06451bde60381e918191bd63a4853f0a86101c8ec46f381a62a0c3c881c68c8b0bcc67b922687d7031c34140f587d6191407a44098ff21022378c38d070e354a2bbc57728e11b8e2ad8c8a8dc316ec0be44098812089a36dd41d0ab6142a362c5a50b3e3452354ce6b1d6651946a1469d9cd23ac4a328d4085c71e6c171469ba05e0992304c58109a61f9c30491b688df08ec2374699992e31541758bd28d2b3a1468e82eb1c9d1a263448ba48bff16e426685d10f221e5c3fc85ed0bfe011c3f54693963a51945bd468996562e1469d8bb28d0702dc317467f830a4f12317c62f017e00a2153c2a7161119f611f826086771f4411d833a8cf7120c29546778b8a235a337c4831e5d130633784c10ced00c691d80308cef319419b8c408cdf130462b466d851631d2334cb8b0ab62e2232fc77f162119661968afe8caf2ccc2d48b2c8ca3170c3bd8aca8c9f2e0c8a646498c922c22267cbaf1702084c5d044c1899e1302325c6d50d8a00ea317c62f005119262ad8b108c7b168c2cf8ba2832b0acc3ce81948c7717b412f463585ba0972319c00124a110d6220843500a901ee0b6807b00b6029a318cc69065a3152213c5a919450aa605b84d505523392208c411084d18be02d845489db13342ea84ed0a92152c3bd8b308c5b1cd41324629850e0a7c61c4627890a166a312ccd919c9188e2ee84c28c270dc476346098da61dd22f9c6cd230d178665f855b194516c615c833c8b5751449ae80c289c3016c1b744d98eae1d7464f4311a71e0b442df83110ea616e42c3861f0f661b343e7839f0776136411d872d26420dbc323874489b32c2c30f85bf06220b4430984d90ea2138435d891f18060a0c71d8e2d09c638d2270ccff0506337226cc3110c26177416885bf0ea616e430f8611073e0eec3d986cd123e17bc5858bc909b2138418d930e89c318242f085c31d763aac73c86011cb913662708ea286234e3c30f82d10b7e1f3c0c184d904764f7418785bf0c3e0c44168891f0bba2c2c3d185f30aea0c6c2b686110b62453a26cc31109b10c6e1a29384862316fc1cf81830c3e0b443e78a8301a6198c18d823b06224f7218dc5dd0b56187c0698a830b7e0e7c18d93848b571774168861f061216e4308856d161616fc3118a8301a6198c1cf8183123e1f3c3d287410e8e1f941b78259270a189475a8e771d4a180472c83450b5518961458e35015a4362311cd33051633fa30fc5bf05a220646528b0b0b7e0b44406861f17923074a5186218b8632b226cc4d91791187e2df83b90c3e003c1db82d1101a206458581af0aca329411d87cf06de18840f58ec5179232b462584e3191918862f99409230917ce5e48cad0be6242c304896f1d42504c73a44d98b4a1364656461f961616fc1688817194e0a2c61a44d989b230d2304c90b121a25bc43a82eb0c12397230ed12d28860bda30dc1cd22fa09943ef8fa48c2f0ed41a2940a8c274cbc2df412b804604ac34046119cfe32922dfc5bf095606da304ce5b2826390a2fbc59f0b423a6a2f9c4bf1919004e43880128b7f2c2c2df8c708be303fc00e45ef8b4a168469145ed8da61b0c01d45c78b4207a22dfc29f194d16c62df829d0b6116fe75b94291ced16c66cb8dbd0efe37022d5c5ab1b020a7471c45ab85160a0c6dd443b8c5610ea26bd017235a135a2bec37b031913462e28da2887b1aac815443b887a4c321f2c7d10bb647f4268843b075a0f922b0c811292515762d185e5235651aa19cc67306721f1a2abc381045112de25b80af015a33d225bce070156348a10ac5c510920852168ccab161613ac25b82d1093e3232168c55717ce0a1c61a829f194e0b4465685cb0532300c0f58c5f06a232a2287c73d0a1d155e1498c1d050e30d45e49169228a329a287c6f1127e143a297c62b0ebe252c282452d8fa6481221ec9350a1d0aae155843c82870aac0a1451f8556182228dc2ab1075004e15580128a1f0aac4714505855623c225bc4eb161631c4282850f096e329c5e4851b179206a45f38ebf077e32b228dcef51839143e2828c7109d6323428782d1179232b40d48be71d7e0ac460e450f991a2c2c65391691791141663884eb0a1e127c5858c3517923234282901710e6457c9978f5d1959143e6538c3505162c2a282c1a917cd0c4618891cc89d713ac0d78b0b18e20a7c6538287186a45141498c1c89ff3bc41a08fb689d732940d78b0b195613fc2758bc92922329c77a8f8b183913fe27f84ea836b38740da44ff961630d4997828b194d13ae6568cab1792170c65485a30bca242c486896f10ea4584a0a8f871206246462f81370b8e312a270cea1296239d226cc1e9194d125e1be8b9c892b09b4086447d8b4a34da233d32f1959) (q (ReplayFast.packedGroup 6 0x17440118dd709ee014c22386370d22258c32e8cd9237901ee9cd81670bfa116403d405380a60f842468ce3101a17842e185fb0bc918de31b946c8a1b174c3ac44e9a6764f2c9c6406d833601b2247d3b50eb64e2493240a39bae008c27480090bba1744242848f102e130c59d85bb0146031c33f806f0051123e274848b0ba2008c2ee868d103a1cd424785dd03361432346c4e909221744011875903fd18b624585d10306066c1d88571105e150405b80c70d3501b600b895f23e201b492c92d324f6511a30ac5730bf7242c4b785b3980e2fd41e38c0c8a630a84286d2b3297513ee5a390f90bf913a6011843783fe2d1c9c743cf981630345db84d717fd0bee29884890185029e93982070cce4d82043c1cf2429008e011808700ca0bec929927b014d0bee2ee8023010e375c1db8f770baa066c1e782fb094e0392086c57310ce0432072c0650126073c02082650d9203921e7c0230336375c2ee808700ca0edc7bb82fb0796038604980e10797073c020825d04ca0d947f1881d03e61b4c3d742fb810e17746eb80230baa066c15e808d076e038607084d508820bea171c90d10ea1a645988ead072630aa15ed175237652ea110c5d109d21594004822101c9021e2ee81af0bba375c7bb8023010e0b8c25382bc86432f4c6608c55230632fa15ec0230336375c2ea8f770bba021c17184e9076e0af4072c3210f2a1e740724321a9760ca420287b0857b008c6eb8f770bba021c17186850012066c2ea84e9076e03844978565099a1c94a5d85b3080a13ec15e80e485c715942b782e284eb1594266819b079609d2171c565099a0edc15d85d1098615a43d484030a7e08443cd832123e20cf440e42bb899a066c1e5819b0baa15941db8009032a0f3c21b82bb05c510de004879b0d1a20721e7c19b076e079c0e781d103e649843d7852d04c20c7c2f682e38a1a20720cad1bb125e52ea043c0231bae3ddc2ee8195010d0b2ea5b820724f648ac30a917d28ed06562508067835e065403f8066832b019c2b28571035e00240b782e3103a16ec36b8d3d0551019e24e857100cd021e04384a70bba021c0118dd71eee0f3c0d7807f8aca05bc2ea83b7080603ec04580e109aa01fc6728549029a54b43ca8ef107da0652045c16f0baa0edc00c81cf03ce1a1c34587af059614b42f6808b0eb220721e7c5dd035e375c043802312be0c8e2ea87b9076e100c07084d504ab24bc2a440879eee375c2ee83cf010d0886036819b24560c8a043cdd70c46205c2ee85710aca002401183b712be1a1404385bd0551021ea5b8307010e1bec037922a810f17442a185fb0f4e4c2a033d1bb12be24bc2a240239bae177421b80670442021c046862f00461cf2110c06704aa177400490c080cf17743aa8066814f088412e40679bae17743a182550bba375c21b80a70e3e15a4033923525fe073c316471f894e1c7a0fdc1fb28151c7e1db84cd0e3e06ba053c43704aa375c2ee80a70ad2130a053c4cd014e010417d8067012646f420192672586492421c8e372971029e6ae842d011a029a21bcdd70bba095421b8695011215ba21bc5dd0eaa10da346c5b90f2a1e742f687eb063e08fc023443784aa375c2ee872f0ad210dc346874a886f15a4266874b237a1a1c345843724ce4b0c22b9157044e011c40e472f9bae177431186850e5e17448dd849b08b21cf23f4cbbb12a230f2342c015039e1a140f347db802a073c10387bd8cc2079a3ddc5d31ea91ede7db929684ab17743aa8254843317443ac879b0431095612a849d0f6d1ee600a81cf0f711ede12a84a104aa17748dd85d125ce499c333820700e252ea12ac5dd0eaa09523d7c365047e0ca43c2c79500751d2e3a581e6879f357440b84e9060e1b7c0f980e509a60f3a12ac2550e5e17748dd93a10b17174424d8cd90b164d542a042558bba15946eb83b71eee130c20182552a5a110421f81e71de2073c0e88785103a1d0c03882070c2a52b433384e12492476420a87ea8f0b130c20185d123ba01c40fa86f90a92499c1138457258509562ee84c3080617442b28dd7076e3ddc3d787850886021c04687b70f9e029c96f84090f764b848ec84d5067a14fc12a91768f77059c02d85968f6f17441db91dd10391e162ee84c30f5e100c2e885651bae1e143db87cf035e0edc0b687b904aa07342cb47b983ce1a1c10347b78ba20edc7aa881c8f6b3edc40e47858bba130c3d781550806375c7bb84f70f0a186c053814d039e079c21b80548f0b177440e8e9d0f0a3edca7247af88061514108926719b11e1610a82ed185510260e6861c81ef174c1db81e71de207448ee840903ea03dc3c24695818e1ed231dc7af10ea1a5215dc3290cc2483c1b282bb0c751ebe8b0887512a21eba3dac0bf0e791ec615d80e48b2f3cac37d853e814f0edc39e81af047a029c2ea917d0b2e3cac2c543cf8f2a0f3a3d7cd031a351eb626a805b0df51eae2e1839715951ea69c082108f4b174c8ee91bb1e091e3e6d881ae8f0b1be42a447778c7e1ce23b9d3df284516a614585a88ee32f3456d8cb88edf16a41458c068ecb08eca2391868ebf4edc12e475d98aa15ac620448d8eb64994320848c8eb701341f1873889c30e7c9cd8167057e13823aacb47035d1d2e2e88403093a111c9da84cd287e1d269aa91bc8e8b066c0d74743835e) (ReplayFast.packedGroup 6 0x199c10f8e5f0a8a00ea061c069047614dc3af405d81fe06ba018c94902f63c0c834903f0802086c02e86530062151a05bc23b0445028e02280a301fe4e3a051c04501461dcc9c740a39bae0114006877901124f741ce823b03d60d1411286fb0c46100c05183c926060dba051c6231bae011400693dd043e21a40548225068a08ec0f592710ef202241ce84030df61b942e893030906165c2cd854b0ad216742b980c3121a079443a818e808b011424e80fb01324e3c02284a1001a375c02280fb093a028c2ee818300120ec42b8839f02164cac05b84790c59042e2ea81a3020e059c0b683ea81f7011424e80fb0ba2375c00687510bba257c0ca40fba71e01146eb800d0ba20e7c0d183bb02ce05b431780c7044a041a05bd0b902164362026c6bb03fd01162ee81af008a129c026819b008a375c2ee80b70ea61e342c0848b0ae2339205bc00d1bae043421b9483016e1aec07d40b79bae00342ee804d0336175421b9483091652ec3bd80b6821b01142538dd7001a177418d8751009a066c02285d5011210dca41848b090a52ec3bd80b70f6601b444140b79a5202dc3d58699231a0c8205bcc3f18622eec26b8c3c809b375c5a3804d001a1fc40228437290611348d084a7016e15d407dcd29079e0a0c61f8c3b185e094461540b78bba15c4084855905061232026cdd7001a0e7c1dd8225008a00346eb84a70012177418d839f0baa068c0b68167168e0eec0448437020e103c05b804d0bfa138402d84590c1e185c24d83ef0a66144a026c4cd073e17540d183bb241a041c02680a9073e17540d1904119aa1c74694854b026102de2ee857119aa162a022c00d011210dc2ee858301aa066c05b80770986110c220840b079a08442c085930552011404680a3091a043488591491d06450205bc583001a375c21b94830bba130c05b819b079a028c1f640b79bae160c0cd85dd09860f34671848b01f600341cf85d5011210dca4187510636178424881cf276a02dc22384d50a9615242b9877b05c512466718721125e081c2a585490c1615cc304890d0e7202a424845e18d0e10fc34586f90421160e6eb839f086e17749618b4708b217f42618583088202348754583886e1774961800d1bae1204261839f08b217f42ea81a302da160c5a38107009638dc02694b903fe338c0068107015217742c18dd7086e520c18d858b040e152ca5685730fce2434248c8750ee21a640f487e8886f124421b45a98c7e0bd22b1c9491e620eea1ecc3a107b113a61a28ef0886f13a421b4131882204c22a2c23f1f8d14a61d0860689d3375c00687510bba4e142e881af076a068c0b6920889cf0c64a5d448f873614b2226d083020d10e62ee94bb0a7e05542a594ec87db123430a43e1a36e1f942dc94ac84bf174c3fc854883cf168459e41318c76139a094d4790c5d03f61ce8129129208ec0f38f3106de04c437d840301f9079e0949187018e08ec12f8fed073a061400380950e0e1c4c40e86e128f104c61b783b11e6215c409841298d9e04a207ec5d1079203f48ec85490e8e079a044c0030112014e3558a7c801b003411d85dd035e1dcc5c8805302da059c78c8682879317449388713287a4c242a441e7a3b24d0c2a441318ba21bd437d874728e61e84202854080a700346eb83b9001e17742b280530ba20e7411d91450ee603fc9ef86ef103a1bec37287cf1e5604c48de854b0ad2338c2b9890d10ea110421f81e7039e01ec05480c303ca063e1e4875d031e2efa1e4d4b10d3107962b9890d10ea338c34c94b118b9030e2b9890d10ea030c34e4131801a17748a284c2818715ac6324053801a08ec2ee91d5035d0126029804881470a741418c3880db1f3c2dc92fa80472edc5ff8c0722d2302a006c0a30186177405184a70d1a20740068dd7076e0ee401181310f9e17742b2806d093a129c0f2854b0ae624344ac8875053a2f34648869909c6313a0f2c40325661512098c5dd01461a3400681af093a129c5a38ce303ca0a0c61f8c33026230aa0f2cce3036732fc61d81e9196d030e26685690e920f32029c55b29ca08546194049a9ca085461d4041976e302ca0e8c00801b008c02980a3094e01046eb83b9004603ec0cd83cd091a15cc485890d12de4584024800d0a2e4edc12e912d07c21dba024c023014601040cd83cd091a15cc485896f094e16cc01180a30082066c1e6848d0ae624348b084a71bae0ee4aa785dd0aca1214248849d0806174440680c3180e16f424787970b3614a4223869107da16a2020c02300a6028c0248441087212742538dd7076e0ee4011878927360114020804309d2097489681b3101a11320d9d3fb03ca12342b9890d17fe2edc2b18c0a8093008c024805387921c5a024c5dd0aca028c24e84a71bae0edc011939b00a601242b481b287c320342d941b38a9615cc485896f2a5a17741f040499bae0edc9cd816d02ce2d1c2e885dd0aca100c1dc80490bfa016c22c92c324ce46f42c084cd0df606cc22383ed12c506ce0d9848e80931774024804d0096111c2f0881d089b113467186f6889b133422645e1876e203496a86910c72144c2468573121a2edc56d8c0a891b538c60440539bae0edc9cd85dd0aca028c24e84a7004601ec029854b2a5a15a42b9890b12de0f862d98535101a030c2de867a80a7028c24e84a70806))) (q (ReplayFast.packedGroup 6 0x504c6094031801a463a00bcc1504fa30b2006cdd7002e01342ee800d0ea200c2006c5dd1bae005c1ce804d0776003411d80fb0f1d00c63b981ae801b005c0348dd7002e01342ee800d0aca0e741dd87510186146405b80090816100c018400d802e177402e804d002e1de42e88dd70bba15941ce83bb04760034938871300de0c6c2b18e1d1b6250148d989450bda52eca7c83cd00862c52037c5dd035e375c00b804d073a0eec93887130692087c4348701001a1de43868b91212e103c037815100fe1924108406f9c8a375c00b804d0bba15941ce823b001a03dc9fd86d92792183c2c29476809b013400b80698bba45140d74043802e00346eb92710dca010c2b58668808710cc021404d809a375c00b839d04761774034800f067e0d1450d881d0f9e4c8435580031e7e0b7c0e24069809a375c00b85dd00d206ba029c00300a63f3a034c4cd073a08ec0c1877301fe3e2c5c886ef07721c4c386881d00da011c2dc84590fd6078c2fe86d30ad2073c043868f046501366eb8017047600342ee804d001e0cfc1a28649143636c407e8b9900d22c52026c5dd009a06ba034cb3d008501360068649009a005c9ef86ef212e01fc37285730ad624345bc8b891cca2c6a026cdd7002e08ec00691d528ba02844068649162203545c1863d0ae624348b080690cee0d341c887d9171900de2e891bb01c2339200bc5dd1bae005c037804c802f028c0378dd7002e00dc0069345162a022c0f28de48117003400b8dd7006e1e340379345014605ec59c84cd0bc624348b080e501160e6c3a881288147375c037839f04361aec2ee831b0145086e00b84a71bae005c0379345001a00dc84b878d0bba086c0b78755162a37942e185e3121a45840728397091613b210dcdd7002e01bc9a2800d212e2c546f28211962252c458041e5a5222bda0bdc4a129f101be037938e81cb2dcc5ba948f16c9022e59c85e3162a243475691610cbe2e2c5bc948f171901be01b806f02de0f342ee8dd7002e00dc1cf85d500de0ee40458b4702de14c2045c16f079a2d1c0b785d501ca0882037cdd7073e028c0bd800d1bae005c4088b1500de425c2a78b310ef600dc26685950dca375c00b85d50bba46eca5d895f02da126c22c87350e7a1a140e7808a82f7005c00684a71bc901fe5d88ba5170a2cac3008b8e806f00dc6eb85dd00fe013618d804c80df0e4c037407f8bba06bc2ee803702f6375c00b800d0baa0534153864900fe1b343d9860907c2129c2b881e50ea205bc3aa929f0a82126482041e5801a177400b8037029a1924153817b00fe1ecc25385710c12175444191bb0a7d01fe34486df00fe133a051d48b0145063e1c1822880872cd4a588b2e806f010c00b9083006e01e400b40698cae2cda01bc0170e6e00346eb8017102e18f4324817b162a2c445c180370ef61b7c2ee83b9274237a489f40379d5a00dc5ba4043802e17749d08dd7102e00341dc818f039a01e403484a70126010c8969318831f192436f8b11054e05345c190f282f7375c99780168263174c912844482530eec0ff85d105424d7c18b8548802f003400b8afd050a2c3a086c28515f9042e0ff85d105421d643338fd304bd028e5a391a309f5005e006801715f101be1cb8b6680cb1ba432d401780de375c00b87510146257c1e68064814717746eb8017001a0c6c037814d054e028c48f8623080618242e8875112be095207bc14d054e028a070d1bb2a1101be6eb80170bba4e141da85dd00ca100c2e881af034601bc26685692a1101be6eb85dd002e06bc2e881a302ce1594032831b270a01bc201849d0ea200340a682a701461f3c30480e12586492422c91b70fce17f430b81cf1106096421a91bc81c317440d18167259e5344807931281471b7c588807f970643f2037c7511f6e06ba033c7d52401019600b8623123e00340048dd70bba159418d83b11bca17742b88b110dbe193a00bc017093a01fa00bc0a300fe375c2ee806f00ca005c4468009068615941d8806680cb0e6c1a1819b01c201941e5809281c309d4033406f814601bc2ee9505253a175415e406f8012028c6eb83b723761f6c037892f040e113c33082cb09d217540cd87ad0a91028e03f849d0bba1d5403f91bb014645cc9df40a3814646ec03f8dd70bba4efc33386950cf9028e6eb83b71eee46ec03f85dd0ba63d548ee80f703ea1a3c34a863681174f04132407fa71e375c2ee839f0146042c1a1816f011601fc03280e080ff375c08583430146177415d807f0985022e085816f1bae0d0c051839f0306177400a83cb0116130a085c0a31bae0e7c2ea81830bba066c0859261021a0194049812904c20974388917d0df6000420a81310fc2189a098c6d90c321a8c15f867f079a16f2094c0650126016c26a840304a904362ee8dd70baa028c0cd83230329042e085808d0579042e3dc81948147375c2ee80a30baa2d1c1dc810d0e7a0e7c0d181670306042c406833d00f61164961806d259e0d6420482be821b021c3ed410b873e17540d18b470f762072051cdd7073e17540d1816d02ce2d1c2ee823f00b6042c40681cf26aa46ec103931301461ef2085cb470f69028e66c853f08823572022c9491e6100362ee81af008a45142ee81af008a1dcc0518dd7001a01149ee85dd01f701741a2823b1e3246441ce92710252) (q (ReplayFast.packedGroup 6 0xbc3fc870900a201a478082bb2a1d00be28691bb19b1004e191802f024e04c459f8397002e0b7c00988170b7246dc35e81510fce1d843c687290f9e16842ee91630ef612bc0b94127985e157c61d402f824e004c09884af001a00bc1888b14805f0c8c2ee802f0ae2005c00988170b721f9c3b091b70d8e1af401d8729024e12bc00687cf0b423ab43bd81738ba21014a5d81af03060e7c0b3816f25f60afc22c8680805f005c09883230026049c257800d019e205c3e785a10bba414486c81af005e0e7c75683970a9e1dec37281b3168e4e6c0b98581006d06ce0d785d909161d14a5d41278ae6243447380170026205c19185a10bba12bc0068309019e3cdc86c85710b7201b40fe91b680270c8c09885a1002e177400984c301cb06940728c890abe06ca072c2df0a96170c2f2890b0c0a1c6a009c3230c4603942d08013002e06940938beb0b72170c2f1890b0f9e0dac1e58604824f16840d281e917b216840f485c30bc6242c8af87cb020614640c091f906da4d8c39d8405080e017c1e78449079a049c9d543cf8bd601b21e6c5b909b616842f1890d11ce112422b93ab008e1cfc3f584cb0d56218c9b8846a8797101c2f5852681cb0c8c0098017034a04c40728c390b42170c2f1891111c230bc0d98bd918660f44338836d07ea1082072c013002e06942d081e90b86178c485830d17d5004e0988c3f197604c419180e5002e069428c801287930e5421c43b79a2638ac6fd42ff9c0a0c2c68f40138ae6243c42089111086243443a85b90b4232240d98bf117a6280c3388395293e53b406d80d9076a1aac3f593570e9a31543df87c70afa3fc405982ff0272004a1dac67104da1c8a072c13101ca32ea07ac5d10726120420385eb0b3503962b9891111c2243443a83230bba15c400b81a50ba204c42d08c8903662fc45e98c3f194619c42e28395293e53b4185946501ca0f4421080d502aa31541fa862501ea52ec940919322550e4ea848ce48647129c191436b92de457c2e88f3d26c60dac680436d8b861794485915f0ba23cf48fc936306d7164423943238b420c8c2e185e5121a21d4254800d014612a400685a10646170c2f2890d10ea07a41b5827d18410dae5928e2b16b90c8e09884a9162a30fc00683108643353c7158ccc863b01ac7ca431184fa309a184c309015a02bc674430992fa2c62017c02f165602d45b142e3872e2f62098c0170bba174c1d0907907ae0f542c081310ae21e9216fcdf5190a156c63f41318262177425481ae8263005c2e9880d0742200c1ea921d034a4cbc006813105be30cc2ad8c3a85bf0b7c2ad8cb704fe308a16fcc9d04fe306a098c017034a00340678573121a21d4051890123a209fc5dc80ad15f5042e0858130859714a4a3a42bd83060f920dcc54d03710aee18e943c85530e2c3784275801a0c42044c103011105ce2e8817284d70db41b54259996e29a465f4255908a504a128c5a506ea0d1a111c06b0fcd08865e98e2b184d086e35893b283bb16942d08bc481f707a464840e5984207a461340e182460aaa00bc017272901a625484892975019e3fc921b044d00c65a68b6d01c22dda00bc03100ce005a018c067001a00c414393c280cf00c403381dd00d230f41bb8c31187e170c5ce84af187101a625780e501de216c1d68b4700d203ea0fdc28900fd079613d8c2483bb07740338d29006203bc5a381e5051212bc1bb87c9071217744118cbb18c6170c6a58b1f0bca09ac136890b122e3d9c42388af05fa0eca0f2ccc103d212bc65c41dd81de2d1c7db417b851232e2018c031185903f62ae946b0d7215e44b44031806205ea037c27d182900c60338d7901de2d1c0378c7b072e00c2037c0670bba12bc6368c79178231dc03786db18dd01be0778c7917820ac460a83ad00d201ec1c1885b0a7614d44138c750de63c1c0ee83e912d609942f4863f24263e1a033c06700dd005e00b8afc80cf019c00680fd002e4f0a03fc27b1841019e0778b4700ce03f403f8bd3179e2f145df877f0b422c7a03fc4af0b4a06cc03f80cd117623044b788ed282615cc2af81e389523222033c06700df375c03780fc81cb303c14a8c3880df03bc5a38bbb187630ac06688c111da15cc2af84a9185d019e6eb80fd01ca03bc42d8167168e532c0c1806f0b7201b40338459048e078c13d8bb883c716e426683ad2996060c1ba81e303ca04dc46088ed0ae6152c288876b03f501be037837503ca230447685731bea12a413d8c1683cb0e2413d83b318260ccc61140e581ca060c2dc806d061217fc33740e581de2d1c1c494cb00de0dd40f1813701ca13041d988c111da15cc6fa84a9096101be5df8bcf178e01bc2ad909c83c7179c43a8289117a318c0378cb681fb03f461641c598f630542d085c30bca243443a8e2b178105ee00b8b0281fb03f46eb8c6d18f616840f484af18e903f607e8c2c81cb01a41d680ef00f6076407240fda99631d407e812984fe305207ec3ad1bae01a4077885b168e03ee3db807a81ef0a145fd40e584ba09941b286d305ea1f7c37940e18b861572061c3dd121902de5dd8c3d0a0630e2051cc0f1c562eea045c2891975021e1448cb680ff0a24631406f819a0132034c3ad018202ec08885fc80bb1da43f2404d85122f32018d16318ae1dfc63b40178062003400b40439846) (ReplayFast.packedGroup 6 0x5544df8043177210c4608857d1fe204f409c82aa81eb03d41368172854312bc9c7426d8b4217942ae890d29e22f4212fc34527b9029e05384c284670e8c92c42198a2e4c1a0a8c8170e5205440fc81ef0691007e254801e81cb1684072417d80e605f2103c11f0be507fe7f493210d561b4c0018f3f1c3a018c075801c83fb03c420d41df902e1aea0d9c5d30ac1065619f800e82e30c0ca1b40fb873a08eca4a406781f6174c1d088030f2e1e441eb8587243a019c2f6823f0ac503ee2e983a110061e5c3c883d50bda1f943ba864703f9005e1cb87cb270d004e0098c310026005c2d28bc4806316942ce8d2907ae34aa00bc031001a004c00b85d1160e306407d8c9103d2325c6498bc50233526477a8875192a24341ea86e30ae503ee0098031001a30645838017265e325c5e280db8b86528a024c50b010100c60098c31002600c4024859d002e036c2778d2881b716946954049802e06940098be30026324c024855f095231f2024c0170062004c64b85d10bba541c0aa8049192a13bc18983d5095216042b8848919c901262e285e3121a458443a94df01b60364a838013095e32444f0810301020d5c5e24031802e069400980310b4a3324018859f095e004c6488c8b078e4a44649897718fa23b48584031895e004c07d4015867e0acc6708cc88027004c0188049002a02bc07e8c3c82171b942358449258503f62d080fc802b012401880150026042c5ba4049806200540068c0e8063004c00a8031009209f408c414984fe32e208cc049001a046461241319846156c60d4119977245a4610404980922c4c085c2b115e901260068afa806f23aca0f40318092005c01b8049002a003400987ed0b8600c4085855d1879042e67484d71bc500c60188b748093005400680130b42005c997810b009204640988149094e2cfa0a4c5a1072e12fc8b1890b121a1dec4b7817104fa010a098c5d11bca192458a8403099a0e5c328853e8233012400b932f002a004c09840498216005c99780150b4204640a48049042a133400f8bf1237a0e5c32841499bca192457b92911629046600b932f002a00342d08119042a09f45eb410b802e4cbc00a80130a96042c098c573121a21d40068131029209f467741498ae624342d08ead0ef605c413e814882e305bc218827d02e233ec2718df082e3458443a901719f2523c67541498b42052426b8df9296238820a4ccf9296233b2098c00d16bd046600a800d00262d7a085c015271d039638185e4814f100c1b540158952005201bd32f187d00be5f7946b17ad007e5f6855f17c10056257801f002a07fa00fc0170b4200bc91280e50ae624348b080150bba06940098171016e541c0aa85d1275a0a842734015802e00bc0d285a1002a152c16f80e50ba64874912810b091217d200ac017002a00bc1d08573121a458400983bb068a02dc0d285d3243a15cc48681030242047c24482cb003e2fbc0ca81d10c6e099456d86410822331a00fc573121a458443a85a1072a541c33b805f01b2007c12481d10c6e099432084110ee2276c5e18357190d007e2b9890d22c206ca00ac02f0232005c00985dd034a00dc2b884cd02e200541a285a1002615cc4869161016e171400f877b1d5a1c1200fc5d123760f2200ac017002600bc0d281710b42046409883950cee0354a8381550b8a177401b8571099a15cc4858009024217448dd83c906d64884924849b0b32029c3359343003e005444f860f07e21a3c28a8233082205240e682fe82e315cc48691610b421c6c6688d5b0a06356201bc017005e046400985d1034a17748dd8131006e488429f94bb09aa01c40b841198ea2005a01bd149023209b4874402f805e004c01b410b8216157c5f082ed18b1042e5f682ed18c900de2ee854b05be005c01b85dd103a1fe42e9854b05be13341694037899a20741d0850d0f4900be2ee8013103a00dc01784cd0215071e3b6814703bd00de00b81a5006d06ce07a827f03663042028c1cd00c641d43bb8732806f005c01784cd0bba004c40e85d30012168401b82fb026201443fc83c9032a0bec266825f09061fe41d085d30242047c3dd82bb00e217ac29584f309e213e492e81c702d2074402a41958ae6243443a832104fe2f5a028c017002600bc02885dd103a133401b82fb0742174c00488070a6a0ee40ca41b398462ee48c18c24832b0e842e988070f2e14340ca849b08ae089c1f981b303a207f608f826483670e8440381190936081c2cc845708b2007c93a40518262177440e84cd006e0bec1d085d300120d1408c80510ae624348b085d30a1a201c24d87910f2e115c01d876d07e6255407a827f02e72ee42818c2481eb3084a358cb880d31ac435a8c2480a3120c12f82bb00e217ac6b040378bba20742e9803707261224286402f8bba005c0d2802f002620742e980510ff21c3c7e9806880a314342d5402f81ea005c2ee80130b7a15cc48685a102e617742b89161103a174c0048051005e1fe424480690a7e05542699507038e107c0e88adb17dd03d600b85dd0ae2004c2de8573121a207400485a102e606cc07a83952a0e19dc0aa85d3043207f43fc806883fb03548dd862481eb458443a8321083e140c13f8d50805f046401780f4836715c40284173802604c62b9890d22c202da028c3450ba6046409080f509a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6404b806b00ba190c7d240758dfa01d20e2c2b30366071217ed3570ed61a94178841523c10bee2dc876b2731045e3e583971d5a22dc3c18787022d00f698b808f0ac221b42bf834903de00f217bc88512ee3822169c5db00ae03b4193885a857704bc42d4273875a060c3e88fe901da45b40bb885a848f0acc8078150836b4ebc7cd40a5836a02941238f4910b509b62b690d884ab06cc19f93a8844f06cc19f936a844b0d34449420f901a1aea080c17502020acc19f875127cd076e3a685b90c05054e40487b3011e2a0c069866300d5039e3e883ab1fd208ec3a7944f01ce083c0318a6302a507663d98753011e01ac2bf86fd16d50546159834102a107168b088751ef506ce0e687d11e1a08f41d382b30306403c0ed81d9012e04d479784fd10b50546a2081f300d5053e36987df0d86053c9d2811c823308ec3f78412822f20cc282410b90821f0a07ec3c5172103e6938951701eb07e42f64031839a1ccc1c282f6803f1df47564013803e005463680f5095e007c648801518da0394009945b003e0054636803101e9039614a8c188063007c64b801f192600546368bc506ea00c40728c5a8063004c33c803081eb003458382931831039612a93ec80634e5400ac01f01ea003460c8b0701ca325c2e98c93002a32445e28031023103d600f80f5183203940188bc5002606945f185c5192e174c649801519220e742f29425121e3254420907907aa203498b8c5b1916200c19586010ab61dec62387c5068a19cc5ff40f5803e0394009945b192d039600f85c301ca003404640e5803e2f1400f8013034a2f8c1cc81030b86278413385a5167a179433b8c19121624341bf915f10ea062c0c69363006a0382050d18312c2457c9b180f90e75005600a800d002606cc00f80a10b860232050c01f192d01ee08b8572802b01ec00981b3073a007c0d28c970b862f8c6498bc5073200542d286771db2458c2f280d50dca1dfc9ee890d04ee316c43a82430d7605446239465191501ee00981b3003e325c2e1807b001a007c046cc19160e528c5e2407b8026069440b81b3003e325c6498015803e2f8c1cc85c5192a34a400985e522c624343bf916118b6523c623890d12160cfca0780151aa900de1d480ed26ee05b40b38b470476018c03d91cf1b61007e050801f0026177401b80e5011900de07a80a101fa089c05785a1021632ec5e986b5294600dc715410b81ea004c00f80a127be03f411380af01fe16842ee85c3097e528c4868bcd177e239c35a810b0ad503d600f801327be028407a40fd8026007c05081c5044e02bc07e80ff001a177406781b7044a205c7eb826c844b041c22682252709089e2d08b150b8617944868875040b38ac57a41c5a7be03d60068c27097e242c4b780428143007c00983a901da4ddc0b6816702aa17540d28b470b42177425780a1038a484438a8b590ef61e5c29e85350a7212a424d924908ae089c102827306e603d42b982df008e53043f5427398422ee46098c23182e0dd41c383330abe09ca102cbc1182a31dc635837f0abe03d42b941c58b42071410282bb0bca170c14a8cba8577243443a82bb027908165dc8c13184e05fc1ba83870ad61f2c2e18b1f0dca179413b890d122e08d4423889d05fa0082050d45b238e02843728c7b0ad6315a07ac90d122e21d44238e2b05f5028611d91c700c60814372917d1a9631541fc8c68811b17545c880a124221c5407f92c302ce05b429e85350a72130c22b84590052089c23683e3011a1a2c22340e58366375a036c2b1052a3b0a01bc03710f1007e03680f517be007c0068af705262f5a00fc0e505a601b45f580f517be004c5f6945b17ae0dcc00f80a1242212a45ee877b17c20e1c199827285a70b4c07242a18b860f0c2f240f58bba06bc036801301ea174c1508bef0e2a0c4a150c06d002603d40d98beb05422f5c040896b11da007c2b942a18026516c07ac06d17e2170c072800d15ee2f5ca518bb481cb01b45f8801301ea03940368bd700da170c1858bb481cb2fc45f680e5121625bca0981fd17b903d6009806d17e2170c5f785a10bca15744868bd723162ed2036d38f00da0bfc07a8013061216842e285e5122e211c4868875027a0b2c150830b182a0a6c5f980cd03d6304a150c2a117710c26184806c81eb004c1d585d30b8a168418485e501ea2434488890f101a41e418983d5262e21d4421884110061b9438582cb065604f43bd83d906220d1402e86ab0e4619cc5db830b17e50c46188830b178e50ec5de43119772304c6088601183503d62d085e5121a458407a4309a8b6004a17fc2d300d90bee1658bc127da2efa169c01303664e52165cc231c562f3a15dce2b05430a545e0413d984238ac5e6406d80da4e52053ccb9276631d2036c2a100da0034053811399762c5414b8c26814f0a8403685c50b4217742f280a7121501b62e2813d1b46243443a8221002608ec2e2813d1976368c486916110ea0e742d085dd17a6140c66081fd18d20e44176867702aa0354938811309a601b43a0874720ee0cf2036c5d10a92150c2038493256e083c0364113a4e2199c11d839d022617b4054857d18aa4c84007413d89a2242c009890d10ea0e74181823b12de457c39d9363020634042d08267027a38ac5e68bcf0efe0a445df817383d62eda09ecd010ef6) (q (ReplayFast.packedGroup 6 0x441208ac7d10e22123c18f8114837f0be419782af07e60b5c0df873883a3008c6598c8f195e45a4a2d8b0c82d30e84001915f195e461c1308265186e08d41ca88af014e08fc1b287d120ea07440e78c4d055e318404b832903e205540b481970b923292116c27f0ef230da070c023191e32cc0708223983e08361588bca81c3008c16a8b0d004206945f48cb3191e32bc5e580e1196a02ce75f80b281c3008c6598bcb195e323c281896b0bd23e1c09b86b1128602a40108779186e0c1402780a7850a3012011c021014e008c0708c9118321acc0d58b0712722f12070c0210046183405385f901c1064e61382b117a5035e06b80af015a2ee2070c0e1027730841588bcc81c31ac40d580cf21be035c05791691771035e57a80b515f5008e05381ab0046035c0d48be281af2c1c64880d71026325c8ad8c311d7e2f1206bcb0719222f1406b8c971d7e456c61840d7960e32443bc828b1861008e0d58023014e2c3c5e6901710e621f48af896d01ae06a45f540d7961e035c65d8ebf1eba30e206bcb0f0b9e204c3bc8c39072a035c7ef8193194e055465b941d193a159ca55943e8047029c0d580e10046029c0d5813a840b30fc1458b14827704ec1028bbb22b62bd2102d169016504ee09d816397760a2c57a413ba2d2140c58a8afd12ce0e84106881310821dec58883bb065604ec57f8757094a48dc3e0413b868a0a1457c4023814e06ac01180e1875e06a4483916915ed008e11d839d014e038475f830312c2362c01184bb1779008e053839d0476038418189611b163afc0d593dd15ea2ef41a2829d004503860d580a70276204c070413b8ef2038658a916917a502ce2e586b10706140c4a188a912c225ac05989c522be17a49b1873b01c23e1a053c5f903562c4c64a80a7184a02bc65c80690c1a058c86f40a783562c4c65c80a7192a32e40d58b13027633040d48bef17a216bc056823b27ba0e7418188730afa314c1a2829d181504ee65c81ab16260efc053c28b187900860108cb3197231e425682a8809f07348be90750e720d942d440218042029c0278caf05122d6461b40898246050a027c021014e12b4044804f192102263e8813b161e0a4c610820518c60e9c65b808917d6088c0c1916d179a313ca33904481130a4c61085ad059e313c159808922d618a2102c205196d088e1438c38840b0e1c19981a7845a2f3209dc3771e0e25ac2f48289034e04ec57e90451775069e1bb8f0712d617a40d3820515f5069e1bb8f0712d617a48228293177104ee09d829f1f162bda0b0c29f15f504ee1bb8f0712da211c14487d1052a147414f8afb06562bf409d8b01045e2c4419b8afe827725b442393ed1621029e6398c75178231b48b484ad1605024614b8b0280db0a646034021804201b463d8cbb051230fc14d81eb181901b6010806d012231e41448c3d03d6029a048c09102760584636413b853e0a2414d8afd03d62be2048c09118e631b45e085030562258460a813b034e2f7a09dc96f1e725224616409181220a2461881eb05362ffa048c377071a1ac4783829512c225ac4b68289053617a442383b30656024409d8173177504ee2d68943031602cc09d40918446069c0768091183d088e0d38c368277457c081813b281e07ac5ea413b97b227149b180e10e7501b60108c75195e12b4587828718720a640f58c06804301b40108c8f192231b40d3804f853e2c1a010c06d004232d463d8cbb053e069c58a4021804204ec18481610d620e3414f829515ea2c0457d82890536250c0278afd15f202a48ce8658827731d45878cb9179a318c1c68287052602b41168c391842250c198832d04761aac5258c4e804301b401081a71965008609d806d0042069c5e540218042069c63040218546140c4b6884704461ac44a180a90562008414481a7183e1afc8ce8c368447088c151c1a718e5088e30981a7189904ee03681a7195d01b611182a300da04ec63d8b15053e32ea09dc13b19720c2663c82a9853e2c4a09dc13b18c62c048b48bbe827704ec1848161960645a45e0413b98ea2c3c5e680ad02c101b6151810300da0a8c154813b062332ac10dc321198104ee2d6831118c631a45df8c570d6204ec10d4311862232b45e98cbb1e1221fc28142a985460aa41898cab0643498c63343138b5a0c4462f8c63139e2efc62b86b10436250c4b08d4d0166457c9b1873b02b20aaa188d26318e20c2465342a397d62f7c5f88bb517de1ac41c682b11286013c5eb8289053602a49428bd9233a2f52036c31100da318c6348bbf18ae319c358850302770ac44a18d4d18260a6c0548c2b233a2fe2036c06d1972330463c8bd102c20a2405480b5187a309411d917d014f0a6c605406d814e31ec5e98cbb00da1ac4613894305120a6c0548c3f233a3032053c1030b96029c358830913aa2f0428183831286258445480b322be4d8c39d81570555029e2e585ad0f92060463a8caf179a0ddc158816120161f6461080a9014e1aac23090750662008409d82a31176108c64e431185520c442568c6086230c442568cb2862312b46578c73061316b41bb900b04350aa663d8bd319763304154863108f5088e64a8c6d192e316c5f185cb06a2324a03ac809011e088c3058074823b1d843b3811c80bb1e4c04b807300b90bfe3e88f0d101a009419f8a830d4e) (ReplayFast.packedGroup 6 0x44619f82b32a1e469a086c6c10da2025a06fc7e7236e18fc06f408f8946002a03ac365056e007202ec08f101201d40bc879900b903d62dc87eb023a08fc82f40eb84760eac20d811101d611748c3852d01e903a611e80e881f7112c37386ad04721a7a07cd2d502d21a3a079c4c70aa2072205ac1bb037a22ba057c39905c502765da815f177d02463c58c6480ff0e0c1c08bb880fb0df41c18bbc80cf019c03f8c7480cf0a24094404f98461df460e404798761df461a403f979e1df45e44031997a1df46554021976e0cd45de401787060782005c0170956002a00bc00b002e00848a2800b0062005c01080371966323c2d680fb161a0b94626823b073a2fa4a3d8cb502e232c201bc23b073a1f3c40b87530d9a17cc10387b327ba161c2b18e4528020c3c30b40218062323c01b8cb3007e32c40d28b0d05ca0084626403f991e00dc65985ad186e00c40058be9007e2c341728c4d265e32d47ae888122c2240c658403f895e002a01ed41d028500de61b80310016005c40b878d17961ecc64d874d006e0e7c0d283bb161a0cac1728c4d1cc20abc6308751259900de25781ae802f002c01b800b0062005c60f8c8f007a32cc01f81a5161a32c405786b90eae1f745e5403f983e32cc5f484af161a32c43ab8dff12c225bc9978cb528a631840f58f72807b307c0058031002e323c40b93dd065600f4a4881a5196a2c345e58e2b10e63eb43a88e56807b2fa400b80310016307c6478cb10302205c1bc82c1073a2f2c05a8e2b10e621e443b85e922be25bc44a88a3007e318401e8e7b055e32d43e585cb0e761dfc1ad80d523ca1fda01fc81727ba1f3c1bc8751180a01f40e0830f046a094c35587e5236e1d342dc94c705b5005e60f8c37002e2fa401881a504fa2c3200bcc1f191e005c1068cb2802f32c4018800b006e30dc1ca8181007e318419782af26ca32d43bf8017114d00fe40b875104f2301201bcc4d05ca12bc5864031991e002c65884af161a0b946268031196600862d6890312d617a40104031806231cc658800b095e2c341728c4d066e00dc9eb8cb5071a19d475e8ca5117622949ef8c61055e1dfc9684037a9ae002a018cc73001612bc88e8b0c80333c2437482f68017002c00c94d480430bac5e540198032069400580210032323c5f48bcb0b5e32c465787cf009e307c01b8cb500620e7407891c708361c343898c6106a63134007806b07721f9c90d8587013900c665a8399195e172c0c08c3729120c34142897312ee21cc60288850e7609a40188c61008e31341a281cd007e0eec3f1835f026e06248be404786f63cd2018c39b0ea20d0c0238c4d056607cc0189445047e01aa023ccb5195e30dc37487cb06f651947f8857d113a326c05482ad058a0b247e7900f262607cc0239120809f0dfc13f8e2b052230dc4398c05073a013c65a81eb06023182027c80d045900fe30d8385081100de277880d0b720c1435d8067193631841188ca48033002c6578c7300320a7c5864019801632bc01080190362060c639829b0512301461b81eb075208ec5c88037004704bc19e4019801631cc6578295183d002e0108023012200640058c91179a30e401f8cbb28fe1aac40c81a903562fac5878f5d015a220443a88e705d6313c2ba8c9d08d20582005c1ab0122006401f8205012200640d581a9001603cc14e810c801706a400c800b0e9a206401f875101f20d1402740f990321d4400c800b0e9a00fc07c804f894a013a07cc3bb06be07348be857506b21f8a027c0f9009e0a2c5ec404f8266456c6148c2b065e013a099c28b187503e65888af715fe2c1458085cb0ce21992079caf917ea456c5ea4019801651fc31f88190b6a1f3c0d5839d04764f74029833d08fe0b842f680f301f207bc15f80191c8a1d92048c1331842024461c827d03562c3a048c03f026632ec648947f001618fc36e86a50c320e7409e887322be06a45f580910e7504ce09981a7183209fc61841a7826600fc40c947f001618fc36e86a10356033c0d38c3f04fe309a0d3c0d721c21ba4607829715f904ce0d58133160e0a5c60c4133903251fc101800b0c7e06ac06780d70266308c25282e7182d04ce3e785b5103251fc005863f0dba1a8c0d586ab0b9a0e7430c82970522000c1dd8af91b92166c09994d08123035400e40238042008c0488c75034e075c03f8c38834f024463a8cbb071a30846488cb7179a09ec6b78c39051a0ccc60381eb18c505862528c828123058460a84ad01210586256829502c1008e0d38023187231d414384ad161d069e256802100a6008c6488c75161e32dc0eb8cbb071a08ec3e781a7066e0ccc627823318c5008e2fc802282d31b4c31c87ea822b31dc1438b1081c31f7c79085ec816708ec1d185b08047008c01040a788562e42011c4ad004606b42da91b70d56000c3f3863f0f9e08ec1d4847f0be1013e5ec8c3b187e30ac61785cb0ce23b82011c023185a18a457e402385120a2c58140218046323c65982230042008c6598c8f195e2f2c8b48b0d009e32d44ba91690165013e0118bcb004603840108cb3195e323c281896b0bd23e1c3589169161a259c4518943015225841c1817f0f9206941dc8be902d2074461b8395014e32c409b8c8f196632bc35880030f92013c62693fb0eae06fc6308115046a095c45782c7058a))) (q (ReplayFast.packedGroup 6 0x528c5de41a99886314462a8bbd20920e5c2d280130356312a0c9c5a3035505466288c5518a600162aa877d000904761458c4e81ef05549f8405b921a06e200fc8090ae9005600f801b002a0eb40d28bc10b4a31dc415811d18ea05540c98c15022a31c42e0806f20d6242c48688f711ce45842518c6d0a0631e407b8525150a15ec637857526ae1aac142846b17f602a402d40f78ef61e047978c570e12054407b4193834a20ac0a4c27f18e904562518012802b005413a8115001a007c1d681831f6e0bfc159833f2722095411381370e9a04f40a3850904d6105a09ec5c11cfe34bc2f1890d11e604f46708cbd22f2328209ecbcf22f22f1a098c5a303961794355890d0b1a40aa00ac01f1056005409e8b0e802b045400f8015101a20ac0988149184904c62ee807f02a604c400984eb0b82155408b9425173a3062098c5db0fa2060c2ee85a302a604c42b791fd057a13ac8358555121a012443a9161014904c60a980a30262156c0c994ea81a70754a7e40a592a2117c054843c802b007c08a882b0bb61f440c180d315061c243bd81a906560cfc1a280a5002a0ec41b481b30c9206f45888b1312ae2bd20decb45050a2e7a0d9c7ed051606cc12c855b014506ce13e8e108353007c08a83ad0775028e0d48c2501462f420d4c15300921b6c60d81939dea3272024cbb900922f320a9ccb718463bd45e740a58cc60eb40c180a4827b09fc57d4125827a324208bcbcd294e308208ac01f003620ac3368b0280ef31e46378c15096631da037c55518ed007e00d8077003e06945e0403f8b8608a200fc07700362f4c01f801f0b862bd40378013178a2f242d08bcf24ae05eca57406fa0920a2c5e6403f960631ec63b803f094219b201fc5c3002631b42df85a10aaa52bc92b401f807e31e463d85a318ee01bc00f82d080df2c0c006806e81c3020457d403f83062f4c2e1803f002a00345dc8bcf17a20e042b78229178d00fe5e78bd1007e05ec00240db964a2ca40408b1681873194a0e8c5c80830104604407780ee006c06181a5095e170c63a83c712ee23b42518da318d9033666d8c568187069463d40778036030c00985a501b60384066807716162c0c3948b090a9a3ab43be8b1080ef170c009807704ea044ea518c1c80ef03841cb80130b4a17740898555192602b425f8ed91222219424a8077060e15d473f411381c20e5c2e185a50bba153c75685e30f161df44888865192602b424a8077060e045435d8c64819b03842e1801305a20334583834f12de495c58840cd8226155406684d71925044e38c8397002616942a78ead0dd61bb43c180310b8616942f1890d10ea529c80b811281c30e5c00985a503d2329c070916281b7004c2d285dd162a325c63d8cad0b8217944868875202e330406d881706360a0c60641138b8616942f1890d22c2153c3e5817f070600cc3ec84c90875030e25081130186036e58a828b1975030e2d283970186036c73f854f1d5a1ba407082751c2d03863be8cb681b7030c1cb85a501b61dac2ba91850c3e03842a78ead0dd21df470f40e18aa6038206dc4db072e170c3e585a502fe0b4406d854f1d5a178c37586ed0dd21df43c1890d22c23b041c180330fb2132429740db85a216942a981e9093a320a061c3970b8616940618e7f022d030e1cb85c30b4a030c2ba861f01b6153c75694a70dd21df45d540db893a528c37f40c3872e170c2d282d101b6153c06194a70dd22eb206dc0db093a1bfa089c1830ade0034089800d0b4a0e5c09281310a9e1ba46104125872e170c2d2811701b6192208bd4a70a9e1ba458740cd8aaa32f2061c3970f9608dc1bf85a502fe2d5c2a78ead0066242c48689170dd61e2c35b88af10ea132408b81250315028e09f94a88037006c0518c28803f155400f40a3803611dc14484af189d006e23b80c303262eec25181830026069c61a8c3116ae242c486890f122e25bc43a8841108e006c05185e7019a30fc09b8c2b075a0acc0e281b3201e30f49d482f502a2054c195874d17ea521461c41a78aaa30d20c9c0c318750626619854d1869030e23b81890186064c026417b8aaa2f22061c19301860eb40c184a302f606a40fd8247034d06b67158c1c8353004c0d681a90b82317c84e80cc82f707ec0bd81ad037a17045ab81a9038a24320dec01303770a2465341ad80260a249cb41a987120944144833318c5064e41580c3875e177406184af104a15d425180131cfe022c6718ead05121df465340c38186128c69480130352022a061c389032612e4694801301862f4c5e481aba892170c2aa94ae8187004c14081a9195a330460680c320d506a61508cab006215547564193894234a40f282a10326325a0d3c2890502301a0c4c477051212bc65b4171826e02a415e933482d31dac2ba86cb1049032e2dd86d70942032a0b0c4a1002505162d285a11a4d04ce71094a91a7d03e65d28cdb1711038624e8c1680b74d5c3b585b90bb607348be836505ea051c0a2805b1e8a13fc96a80f9054a10fc070411b839a0d141dd835d1c7a0d7c3b1917d023617b2060c1cd068a186c30e80c102c20ad40994161868a186c0e69441288a1d8c3b4823f0076046e08d8f6e8267052c9ab876b0c36510403182b703ea17b2001c76b26ae0bc43558003082904a62c3858f03860d8208ec0ef2735) (q (ReplayFast.packedGroup 6 0x6f4485890d22be40cc43a81971e2a280c5e98cc102ba05640a140898366242c486903322c20542002cbed17de00145f840038bba000c40e86ba80070cfc15985190bba02243b59357077a0bc43218465000606a436e82030c321e7a001c33f05660e6c00140898a320e6c19f8089037e0e542e08e7f024e035404b890b03722d5c5e340978f9e0cfc159839b0a32457c47b9033032e328c0aa84c7086219ac3bd850726461e7c29183bd05e233dc30c83f5226a4c540a59249274e04ac06087e681130acc0df80891216070c5e98af522b62f32044d15f20663f7c58a400780364cbc00c801b002a170401e8001041e022406180e1012e001c028d06b1b46324a003c007072a0cfc15985c1121624348af819702aa378408d8ce1179a2f145ce807f050a01445db411b867e32e413f8c2500a20a14605405183e20142070c5a30b4a2f4204bc03d002a006c00c8001041e128c0444007872a0cfc159839b0a32177473f8d2f29da05542189497026e44d409e93a70e9a1d441788cf70ff61fe4003863303aa04b404b86a508ae128c2de895c8187128c0b44089867e0acc2e081bd121624348af80c3072a02247ef81971e2a09244c08b0f16262bd40ae83c081872fbc6708bb48113242c486915f22c23f7c58780e11625006600d8015007a0004044801903260e5410d85a30186136c08d926302be0b0c65f419397da2f745f78bf1071e064a00cc0190a321e8c0ba85dd0e52205c2b68e7f21fe453c29091bb227100660df80190b4a07142aa8c6524c632fa0e2c3950b82178ca76890b02be25bc631915318d1070e2e085a50bc906fe5f58bed17e2155484d91528113006c997811d0036005401e80010112128c6948169072a030c26d805d023505a62e08beb17de2f8c5ce83831769046e4e78c6518ce2efc2aa85a30201030e28c8e7f036634bca76890d013a057c8b080c318cd02261d0851902ea177440681690ada39fc87f81bf0112046c8e941bf8a3205a473f880d0bba15b45f58bed17ba1e0413f914f17ae4c5c08d935e82a732f40a98b10837b1704a1785e50b4632f20d9c1b90b82146473f85e30b4632820d4c4a3035d05a6406857480bb057c176401f8bba31dc02e8c6f003e05a463d8c6d02f716840d5405d8b3e08c40d58c5700ba31ea00ccbd3179a00645df417198b6498c64b408982be304c13f8c62802b0224000803d002a05c40bd932f1aae06cc5f38395035232346548cad069e457c4b781971a02514c0aa877b0862317a0d9c5dd102e412439481d90d76069e2f78ca90c2232b4a588c5e82f70054044817102f6069c0d48189991a062460e41a989720b420d3c089179106261588caa82f7177440b90490e5217dc65486110d76317ca58846682e300f40008015011205c45f385c5031205ec6538cab031f1ac40e58bc8831305ec65385c7195a4c5c4069475067e0d14a28417b84ea128c6464171807a02240adcc1d04fe329a07bce2101ee52c46fc40db9c4a33f40ad8e228023116c008887522c2036c715845f16c1056e0c78e1482af2ca45908b170aae2c9a0a8ccc119462f4ca0e8cbe824f0e542e28199293e22142d2859f12ee34c4a448d2c823b00049c7410d893a0b7a044c001011100fe5eb8bef17ca00fc5f84089822a4e3a00ac089002a12bc2df410187061714a4f94ed0bc646b402340898112004a07bce130ab63882044c089094616fa05bc5a308f902260098001094623f202fc17b1a69005601e8015022a06ec638404780be02240c5403d985200049c7803d18762eec2d28047187e02bc0d58c350972004a023c01b265e00f60008c3b271e00f461f80af177616940d58115186900f6000801b17b2171401e8013186230d46d1890b121a457c8b08f09016e083c615403d807a1274093403d977616940008bd90b8a30ec00d85e3121a00f461582b3067e338461e880d097a41e42ba92190202011a01ec5a500022f642e285e3121a458443a890b22be27141c88f0929da527c61a815702b6174c1b4803d1879011e0868430804b171461c8c0f284a30f200dc0012729005647e80018036005400081a51859000600a8c29023a011c00a80250002004c6188c3515fa30fc61d85a10b8215542ef890b121a25bc43a9449044a2eea000c02503062bf461f8c3b0b862eec2d294a30bca303c485890d001a09d44b788750356504c1a68c2b031606342ec82b3067e04dc0548ce1275230f40008424804b0e7c2ed8c3b02a2004c6188c35034e16842e085df1216243447b9161016e0f5417f8025186630ac07b8d3882a330e461d8afd0bb60da461e8bbb0db63bd46198c0f001a09d40d385c1285e072c83f890d0d561d3443a87e902e23e1a023c82b008e069408e4047802a04746148151002630c457e8c3f1776135c61e8817187e170c2ee94a3181e546c0c4856d008e1aec3d1914e82a3412461e85dd209206a427585c10b4630ec61f81a7177605443678b5729622434615833f10f506a68248183187a003461d8c3f00fe170c2b78229186500fe1c0803e82a32bf45dd94a7181d047600a801b1859005608e81a5002a006c621411d802a2bfc00a801b02a2310c997811c82a3005400d81b304ea054462a8397035207a42d28bbc8353399c0de8d0682a309d40d48150837b16940d541b3802a315457f85c31822) (ReplayFast.packedGroup 6 0x1428c82c1014e000a016c019000a146473f85dd0ada004401c85c10582000c1d4818319c606dc2f1890d10ea00b411d8ee9010a3874041402d8696006e01587370242429200cc005002200e440b81b3121a0b0400183b9001e338ca4881a50b8214640538b9122c239fc097922705e61d340168019003501061b280d3013500ee395941906ca090c330950f007500e62508010805b055c48c8b1280572edc5ff8e2b17e5009e1bf85a503150046160800301fe0b040018011172100560728c6c802300ac01c85750582000c00285190022177412f81b703d604bc7a4842b002a009c016905508260344020402d8b8214642aa806f29e600b2020c60d21b2451c8e8824f0081009e00285190bba009a01cc2c1000600440f5802b000a146473f85dd0ada10ac91390f520aa0b04001812f08263d24008825f036e005406890d9006a00e2020c069183100e62ee856d1cfe43a408182090322099c071885f109e456409090b8802b00ac2ee82c10006004412f84a3036d004600882c10006177446982c1000600545c8402d997a32dc5ce8c92802b0114008802b0582000c00a82b302d605940168063023100b6008802d00ae00ac00a82b300720b04001860d03f20c5c0c183a905663724020836f048204d467b81c709c901062008ffd20fa082c1268bf2807334a4008802b000a146416080030bba15b473f81b320aa2434209887522c2049403b829b0081005600285190582000c1d4834b002a00e411d87308073001428c8038802b0ea409781830bba15b473f801520aa45aa02bc4a3008b00446eb402d802200ac00285190582000c3e78575172200b40978413002900b65c887cf0752060c159816b046605940fc8dc9048200a418b93e0802b0d2c00a40118582000c07f802b0582000c3bc802b0582000c0d286bb000a00b402281bd121a508c28c80cf172247040838011160d01161608003075200ac1dd818300ae08ec02286d51c3a007202bc02b0582000c0d286bb000a015c5c8404980922f4202bc5c10a3247047a4842b0192041c9c190970bc6242c4b78b1519b62c02016c02b0582000c0d286bb000a14642ee85750ada39fc0168b9128464704100810900e24362016c2c100062e440c187cf005616ec3f380050a3215d40ce9372805700ac01685dd00ae001428c82c100060164413882511a60ea40c1885b00ea37241b7806100fe0d0410f831502ed01fe17e864480b30b0400180ff0582000c0158345000a146402c885b00ea06d490840598bba20741a28b9103d610ac0978059244e07bc02a402b8582000c07f82c1000600ac42d91db242101d615982ba8057177441283b90bba207441282c10006003c01582fb06ca0acc6d8402b8582000c0d2802a80e3035c583406183de01aa016c2c1000617740169233104900b616080031722066c0d2802c80af1f443e7881c805b0b040018b91005a0d141608003000a14642ee81eb025e015c919805981a60ea40c1881d0f461f3c3b5836f24ba07bc04d4057800a14641608003005a0d14007842b1e92489c064812f24660bcc96282ef0bba41bc40e40558752060c6e4806b05e500b61dc802d0582000c1d485dd001e015442d881d05f64d5c206807480ab0b04001800f005a060c2ee805505660bec40e939104de476c7974055800a14641608003001e00b401cc19f02ed00b61dc82c1000600ae5c880050582000c00785191cfe17742b68015056604440fb93e704324ff485284f715f10056215812f27cd001616080030bba001400a9491005600b435d81a505a2412439481a6805b00ac00281a50c3d00ae0b080148037458443a801b1afa33b467c94b119f9006643a8d2f2952338400c401b9a2204ca00cc0f701b5005600281a50bba09d400a801316160b4430f80cf096e15d4308826c802b00141608003002a0b4430f85bb0fce46dc12f87690ec603fc16886c1007619342ee861f0aea15b43088b0b21d2116c23a8479225e436401c810521720264221842d0816450489c882d00c24aea00ac015030615bc13a810d0ae624348b080a31626054c584807f2841005616080030baa0ea40c1801526ee16ec3e7845123f64efc2cd87130e1a134c37086d10075005616080ff0005001616080031bae001400d8013191a00246388cad195216841c691631a961dfc3728c5f010a07ac60e828d1805002607685db05a61d3c02b885b06ca254c335807123da0bd441c82f2800b375c00c8089000a02dc6388ca919560a8465640058bba209c160800301da0ea40c185d500264ddc5a3816d02ce02f400a85fd00560154004800508b603b408183a90322099c09084b505be43a486c90b9013e016406e802d10ba087442b928d228d002600980bd0a66002202ac23b14c500262a580130bba209c09084b50ae600242b8890f1a4a16dc0a383e7108211c48dc80550e9a0ba40e986970822043caa887c721ce432488f9113125a429a044c0190582000c2ee8b58805b040c08f812121b242e404f802d01ba217442b80b9251a092c8a38f5f2215006616080031bae03b400c801b0bde31c46538295183a106c042827318be1b942b58cac8037128c6eb4019822a375a00ac24108a9001ea758bce800b13349a84003803600542e0803d000200641cd82b3067e001c00186bb102e00141ca808909b6)))) (q (q (ReplayFast.packedGroup 6 0x2f042e085e5092e242c4868c79114a21d4a328c7718de03bc9cd809902aa130462b838f22c901ae0ee8013009a01ac0dd8c3480d717040438051121a245c43a884728ca184c0358c2b013230ca026c04d1775021e04380811861021e2f283890512027465c40819872125c61e406b86e201ac04340198102022c00c8c6d185a171c63a408b802630d465385c70125006604080b303ba0062040c08b187d00662e0808101de0e343e5837102fe004c2f2890b121a245c4b78875108e06340c583fd01520cd416285b3116e026c11a801904ba0e940e7841c81672f145dd8bd30b8e2f32058cc97085e3252053cc35187a0b3461d4019986a30b461f8019185502960ad8c34814731bc5e085a7182902862aa8bce8117022c63d40238476106c011409f800600045ed407981d60eac11d8129236e1f9c19d80790da6394c1fd409d86f62434138891680d70e24035409b872e1f2c12d40998b72037c0a780f4812f004c5f34095802631c2049c013191900de8248036812306140594089830611ba041cd290015000e1608002810302ec074407f8f9e109203cc7d308fd01dea50901680eb1794486803f90ea458401f4073a84e028201fc0a5002d009e040803f004d01c63728094807f00fc4b0406f8b8a168412240618b860182035c5c10aaa1062032c4df037101861c68346809f0ed43388463084214841fb851f0f7d009e2e285a50bc60194485915f26c6243443a85a506fe009c6b580b10246003e8af81810f960e6405a800e808f21cc01fd15f12de10a49b1403b86aa1492017c4dd0bc9007e33a80191a1d0076a328875121a156c2bb81c88033336c4228612802325844b5915f0bd2065c8af87c90302066405a8046801f4d8c155873a800b00641608003000a177400781950361003e01780190582000c022823b000a0e74007803b003e50cc77480e7002600fc3d180090772004484894fb0ac60b74192801c803f006402282c10006516c00c80450582000c01d80e1000a177440e801f002605d43d1803f02d201440048311121a440c8c5809c807f004c5f38cab17923afc656403b801e0e7411d87cf03fd007e11d839d001e06bc0628fcf0c69006600c82c1000620d400f403180263bb200fc06b002600146ab801f299e00c401d85551926157465e403b80d600ec018c01900621ca4017c0052729007e0358013000a355c01884db0582018400f8d290bc6242c486896f10ea4584017803f005a00ec843804e80c301ac0028060806300641608003106a00c2034cc5b177e38ac609403180d6004c73f82c10006099c00280190e3200c400fc06b002600146ab801903ba01842f1890d10ea016402b81df003e0e2c01681ab0442325a027c0e1198231ec5018bd30716040201fc0e1067e0acc16080030b8a178c485890d281e33046708bd2806334bc01f8d570302178c034890d0f960e648b0854f16621954018804f070200cc3ec84c90d5e18ac287406b89420062034ccbf1982309c2ab8ca2807f00fc5f6401f800a2f7c638801f073231ea031cbe3176a0c2c5eb4055802605c4646403989462bda00cc0050bba06c403180551a5200140358051121a4584017890b10ea049401c82cb0aaa01a48af8f0900de0acc30682c100060cfc0f58019022200ac33981212176085c88d406f98b6304ca358c66805f00bc5f1406b80262f9c6468ca7183a098c65540518b820142031c00500c64e52020c041194d018e1608003073a0154009800500c60acc19f93171aae01140ee806b0bc639fc078935705f6087406986dc80d7004c6ab890b121a21d402b940f192e2f4c1858c2680c7018c002805500260b0400185751cfe1de4030c1dd0026355c03085e280c701540098005101a355c0308da3191a05c45f14061921624348af896f10ea015c02c800902e23c2468083b680b3004c64681ad1791015e5f18bb51c562f5a02ac4a3008901262b2856e808b177400281ae80830a5460e403b802606245e44039983232544828bc48037033463d401980322bd46708b128033012443a94a919c23092008c5190f46002400c4005802212bc00240198bba15b473f914e801349a40488cbe800b0b0400180110012409c00285c10a3217740db86bb007200648a280cf0a321e8c2e0808d037a035c48690e310ea49a416540198bba1ca401b856d1cfe033c02a80d721b1002600c82c1000607ac1608003003200ec0d285dd0022001428c80091042006c18b818307520acc6e480ed034616242bf831903f20c740be401b8582000c00c803b034a177400880050a32002441080ed08360acc01c85c105f615b473f8ce30bc6243443a801a80770064160800303d6006415982c1000617740db83b903ee00440ca821900f1006602280190022001428c82c10006177401d81b7001207bc41087a326ae53ec039403b808a006400880050a320b0400183a9034a52441dc87a329f603fc0f7803b008209dc0f687270106075478081c707be024a02acb07178a529c60c40458032004400285190582000c2ee8045036e002497540458032001428c82c100060ee4007819f02ee2e42016c2cb192500660168019000a14642ee80110582000c0db8009104201540228b9103de0ea40c1812f244e3724035821f05e901561608003000a14640f78045172204bc9138054808b) (q (ReplayFast.packedGroup 6 0xfe48683db007d0046013801080b7004c2df85c1028a345c5ca802f1cf900460088dd680a321d402d404190ea15f4054807e807334241758e6c80572ee400e8c1a804b2f3400e8c9c8047167c5e340198d262e4a008c027004600449e78019265e00940028c531822313c77a8bbc804b001457f801980224f3c00c8023a71e3e2c0084019a71e004400c82d12466004a00cc5c100ba015ca518c25059a308a00ac23b230e3f3c32540118022005408e80110046140400c8025265e058c5e640258022008c28080190bb60f54406932f004a004c13a80a4804b0b040a6837b0b4a177428c8e7f0ada014487a890d02820a9c43a88931915008e008938f002b13d400a401180ce0694008800d00ce008c01280010516029a012c06700020044006805d05a1008e008800d05a2019c000932f008232e2008c011265e008c0128c391776303c77a81a515f9009600881a50022000401180250bb6060c3e8802b17722bec69d91691836306415e856f23fa0b442e0813080570044000802304fe00969978c21179a00940d28b0e804b4cbc7ed8757196d008e008932f1972309414b81a516250046997802300220092011c00517da2f6c5f78bd717d62ed41668ef50072025a008c0e1000a17141ca802b00fa008c5de8c1118a2313c48282290021008e002802b00fa17140118c2107a62e7457d84a31831008e2e2827f196e2f34166875700463f6c2518b0e80571714070802b042a32542518b1280cf009c9c7406397a232f400e8ca080bb2c4c1668b1080af2f441668bce808b011457f4055851e2eda027c5c10c410136a4c94651c29011e5db80f3180100c628c85dd03421b142e08c6d1886529405140278946005600980150b8a006401880931956009c0c78ca6806300c40028c47003232541668c928063009c0028019002a17140188c53189e01f45ce4031802a17140138047003200c4001945b005500c600a85c5004e00640408031008f125c020c2cd196d00c600a83950b8a009c00c808300a2242c8af819901b2065c0ae890f1082244442188e1121a21d44fe8bd1197a32e42be8ff10aaa03ec28d804f0952321a013c003265e00c2001c015000600640098cad002600146258cab13d62f240398ca88007001400c8083002a000c62a839903563142001c4af003200542e28041000612bc0188019002a040c0238c9519222f140138ebf1831011e2e281e70056125c09d402b97a20c2c612401b99820b3465f4019800a00c400c8013003632a46258bc9003a175c64c401b80360014018801903ba0054028890b22be3c246208bbf18ca00742eb8c5c8037001400c80150b8a004c00d80931952312c5e4801d0616326404c8c1c8037006c257803100320774028890f1082243443a880d0ea203ac98b802d024a00ac19585550ce61f1c3e2874d0ef605e4301401b895e00c400c81dd00a2243443a880d0ea2006c023802b05220a146074047895e006401881dd00a2006c4068751008e30ec1428c08808f0774028801b121e21040028555008e00f41428bf6808f011c1428bb701320074600404797762fd400e833903b630ca00dc90d10ea00146278bcd196e049400e8099193900660188019095e0054009801b012632b46538ca90b420e6459e9163183a1dfc1488c5f03d6300a00dc0150036542c02a85a100ba011a00dc015003607f400cc4af0006004c00c4003800600540ee8056800712bc00a85c50b420134028839512162434488890f22be25bc43a88e1108621040cb819900c632ec65f80fb0aaa12bc65d800318aa280c00a80d902ba16840598ff10afa146c02781e280c7495c2e38cb6809b168461f84871875006e0ee8057009a32fc5e78c2300360b2a02bcc97090e324a026c55520d6242c4b7908717a601bc613404798d206ac6324031802a06449ca401b808e01ba00ac013000a00540268be317ce2f6c2e0806700362fac6d18497121a2fbc43a803117e220345da806328ca2f942dc8078806301345f1801317ce170400d8beb1b46243443a890b12de00145ed849717de019c66d8bdd03fa015a00dc04d000a2f6c0098be7003601345da806700262f9c103805710ea24340188b5680cf01345ec801317ce17045f1800517b600545da806717d6171c6d1849717e224345f7887528ca175c5f24067802a4cbc0268be30b42004c5f38bf1015e06ac5f6404d834a0052020c06b192d008e0098ca700ce024a00dcbef059a2fb200cc08b195900562ee81b103ba00140098183095e00641d480ed002a310c5de8c4f188e312c1ba82950b8230445ce808518a61b940118d4b10b6315200ac0ed00260054636809518ea2f042e084971b460c2c63c890b182a106c044896f025e216c00d401580260134020804d002a021c2e0809b1b460c2c486891710ea211c3098c13053607ac015409b83ba049443a890d00a1005600a8c90810f2ee414a8bcc809b3e2c0264067892e32aa026c0850dca0774009804d1a9632b2026c04d010a1b940ee85c100ce02c46a5806b9976125c6604067875203b40c1801300462e42026c0850dca03b41d4818303ba004c5e28bc9179a170424b8bd11a96008c42d8bd2803312bc04f8019009a30540a48c2c809b006400980a5009a00642e0806718620c2c607401983ba001400c83ad00d631b404a8c2d18ea) (ReplayFast.packedGroup 6 0x241684015979e028400d855f238500269c1855509c6324a003c0270006005400385a5001e170c0048275004a04342e1827500524e3c0c18072801300442aa800923923192003c0a104ea006c5dc83790142017c02e8007177e2f3c1579413065e157c4b98057178500563e780030a9600542e1801904ea008401285bb00520434206801e80532c2ca5194ce804b004c0898b0a804300643e780030a96001c2dc801b081a017c00fc4cd271e060c0b785d50b364af4229879d0f09006e0098bc8803300542e180030002177428c855527062f3c27194a31926006c61140158006003e0088b3f093a00ba001c0270006005400c85c3001e16942f1890d22c2007c011890300422c4200fc5c30b4a178c485896f1626319ca538cdb04ea309200cc00300ba007c00c4015800600540074023800209d40c38b56802b0dec2d28001002a007c2e180330bc61aac486887522c215f448180a91622461c010d4a71845007e03c827500222c5465f9439184d00562d28001074600642e185e3121a21d42be8b13015202ac0568c25192a07e400a401980223302007c00f0b4601742e185e3121a45844818bce801f2f44001c01f0b86000c00785a50bc6242c486896f10ea15f40548211294e138c021800104ea461c66d86d718b5003e5df8bcf2136504a001c01f0b86006401085a506f6178c48688750afa3fc405480350272003c27185c3294e16942f1890b0bba009460c800300923072001cc230b861df40118002804b00041d185dd001a08ec00d918704ba0c0c029841501fa01f2007cb110b86178c485800104ce003c57b802901ae2c1c01e85c3004900a6000800d00c500866eb800115ea008401b881717721d4402a40258efa008e0c187cf00022e442ec815523fa131401d402195ea2f34000829d02e5007e02e801f0042004413a8b57001200bc6348cbf121e4614197810a803f017400f80218b4a004458a807b184d007e00085dd005e006e3e786d7004206ba00cc0191a5e000400d85c30bc6243443a801f06f615f47f894650152013c15380331df21aac8c38c1a803f006400d801f178d00860c183a30476461c1b780c7017e0ae40fb8028803f34bc2e185e3121a21d4109804e8037006402e801b004221f44b68011084e330200cc01f0b86006401580250046007c00c802b0b8600945df94b1179d00ae015805116ae242c4b78cdb18b900ae2b9890b12de336c5df4019803e170c00c802b004b09d42d285e3121a21d47f89465054e529c60d4019803e170c00c802b00a22c24a538025183500ae6eb8019004a412400f8af50b86045c14b8bb8804b000411d81eb1d89006e008801a803f04fc00f805d004309d40358011009a2c5200fc01117a6006e0288ca28033004c671801905a217042f1890d10ea006c00982d1009e01945e38b0909c6322a00dc0110d520194020401999c6000401785c30bc6242c486896f10ea00e466d801906e2018419a801b004201a42f980a90afa007a010c335000207ac0108bff09c62be200dc03919b6004400d8c63053e03e40288b1a803700040f5801b15f100660178ce30b86178c485896f121a21d401c8cdb000200940158019006e01a2015cce3005e170c2f1890d10ea00e4012890b12de004c2ee804b0062205c3a8856d005a011c9fc910b038200aa025c001074608ec04880370be61cb402d804b00e2244a01cc27500b1006601c8018804b338c01785c30bc6243443a802500ce00b4046802b04560a5c57a406780264e3c000806381fa022202bc8a125ca0b646e1403da7be2c2a00dc29f00d9000e5eb836718450006000806300361284001803c8003006c2e180670006000403781a500ae01fc13a800d00ee00f45dd85a50bca242c4b78cdb18560ffc053407f981e528c5dd40778006019c0008bbb00a230ca02bc067034a015a037c00300c630e414f8c2c80c7009c02bc00315f90076a518c2480070074081800300360e5c0338001030601bc031807300ae138c03b82d12092024a03bc5a503561284649405797922f3c02b81ab20920772031c10300ee138c03f82750126412403184d91a763f6c60d407f8b4a06ac0288c9e80ef2f1c5e7859f035605845e4406f803a006c1cb80670002060c03780770b4a138c0f48c91196e15bc0d58ca680ef019c000801b00de060c0088bcd179e02cc1e3856f12ee0d8c5e4406f804a07a42d28022809f2f44a328ca0804b009465b401d8006006c03381a5212e00740f4806e803b0e5c00e40038bba42fc00d8003009e128c144806f89422c3a027c4a31605000e1cb801100060076009806f1615006e008801d00fe2f4c0088067000234ec65187d70306006c2b78cac8083004400187d700260b442e085a31d3e1a2403b8d30803b004403f8cc1003a31ec0408c270526009c58a401d803a004403f8cc10f9e2f4c03381830082309c041801129460ec4027404180ce069403f8011198232fc5e985a500ce00040c18275001a41ac48685d9008100760088bd300ce0004651801d197d020e0d28b14810300442ee80ca80ff019c017800080a30144a32402f80fe0044001801317a6325c58a804f005d01fe00885a50b4234aa03ecbe309c62f6a03cc011003501ce2b7801280df2c440bd8b0680d700442d2859f1a6100f601e8c3109c62eea02ec01117a5))) (q (ReplayFast.packedGroup 3 0x3c00080230a9615342a980451892311426b8007188d00060018dd70012000401b8c528013000c62780090022003400a80031dea3042004c00f00220024006401580060112009c04529463042006c0110b4a003c2e180030002313c629804529460a7c6088c43001a2cf40318bda8023000c5de400f80223154001c0270005001e2db85a5000d00262d285c30002061c2f2400787b601d2001c0070006152c00a85a5001e170c004801300320b4408685b7099a32f400b8b4a803316942a585191cfe1f3465e85b7007e06f2009c015001e00242e185550abe09d4009849d0eae37947ed8c168027007458940098026) (q (ReplayFast.packedGroup 1 0xc25080070009002624f800280030004047400780020b52002c0011619000e0058001800a009c008800f0b86000400180128003000c13a85c10022) (ReplayFast.packedGroup 0 0x10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41981 : (runProg 6 (evenMask 217) (s41981,get4 s41981 0) p41981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h83 h88 h94 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s41981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3259,Z6536,(R u1 Z3 1)⟩,⟨(R u83 (R Z984 u81 81) 83),(R (R Z4116 u12 12) u76 76),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1791 u39 39),(R (R Z4945 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2493 49),Z5469,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3462,Z6692,(R Z165 u12 12)⟩,⟨(R u24 Z1206 24),Z4388,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5015 u12 12) u76 76),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2653,(R Z5747 u124 124),Z2653,Z2653⟩⟩,⟨⟨Z347,Z3733,Z7390,Z347⟩,⟨Z1376,(R (R Z4739 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2177,(R Z5111 u78 78),Z2177,Z2177⟩,⟨Z2820,(R Z6026 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3973 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z4835 u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),Z5334,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,Z6208,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3313 u124 124),(R Z6568 u64 64),(R u65 Z27 65)⟩,⟨(R u83 Z1018 83),(R (R Z4180 u78 78) u124 124),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R Z1839 u40 40),(R (R Z4962 u12 12) u76 76),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2522,(R Z5506 u124 124),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3564,(R Z6763 u64 64),(R u1 Z206 1)⟩,⟨(R u24 Z1222 24),Z4552,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5040 u12 12) u76 76),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u113 Z2708 113),(R Z5804 u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3774,Z7727,(R u104 (R u80 Z397 80) 104)⟩,⟨Z1402,(R Z4761 u78 78),Z1402,Z1402⟩,⟨Z2209,(R Z5158 u78 78),Z2209,Z2209⟩,⟨(R u24 Z2853 24),Z6074,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z759 80),Z4016,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1583 93),(R Z4886 u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2331 45),Z5377,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3047 u124 124),Z6260,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z6630,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4247,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1862 104),(R (R Z4979 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2554 113),Z5588,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3618,Z6894,Z285⟩,⟨Z1307,Z4619,Z1307,Z1307⟩,⟨(R u104 Z2076 104),(R (R Z5056 u12 12) u76 76),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2768,(R Z5869 u124 124),Z2768,Z2768⟩⟩,⟨⟨Z478,Z3823,(R Z7822 u64 64),Z478⟩,⟨Z1441,Z4788,Z1441,Z1441⟩,⟨Z2237,(R (R Z5191 u78 78) u124 124),Z2237,Z2237⟩,⟨(R u113 Z2921 113),Z6114,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z894,(R (R Z4063 u12 12) u76 76),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z5407,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3074 u64 64),Z6368,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,Z6664,(R u1 Z101 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4315,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1934,(R (R Z4997 u12 12) u76 76),Z1934,Z1934⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z5644 u124 124),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3656,(R Z7033 u64 64),(R Z323 u39 39)⟩,⟨Z1337,Z4715,Z1337,Z1337⟩,⟨Z2146,(R Z5084 u78 78),Z2146,Z2146⟩,⟨Z2785,Z5990,Z2785,Z2785⟩⟩,⟨⟨(R Z536 u12 12),Z3873,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z4811,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2263,Z5315,Z2263,Z2263⟩,⟨Z2978,Z6158,Z2978,Z2978⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4085 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1753,(R (R Z4927 u12 12) u76 76),Z1753,Z1753⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5428 u124 124),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3198,Z6496,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3292,Z6548,(R u1 Z9 1)⟩,⟨Z989,(R Z4123 u78 78),Z989,Z989⟩,⟨Z1815,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2505 49),Z5476,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3489,(R Z6700 u64 64),Z179⟩,⟨(R u24 Z1210 24),Z4416,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5020 u12 12) u76 76),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2667,Z5770,Z2667,Z2667⟩⟩,⟨⟨(R u24 Z359 24),Z3756,(R Z7538 u64 64),(R u24 Z359 24)⟩,⟨(R Z1384 u19 19),(R (R Z4744 u12 12) u76 76),(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨Z2181,(R Z5127 u78 78),Z2181,Z2181⟩,⟨(R u103 Z2827 103),Z6034,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z3980 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z4842,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z5343,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3017,Z6216,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3317,Z6580,(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 Z1025 83),(R Z4188 u78 78),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R u104 Z1849 104),(R (R Z4966 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2526 49),Z5512,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3575,Z6839,Z247⟩,⟨(R u24 Z1226 24),Z4576,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2731,Z5841,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3797,(R Z7740 u64 64),(R u65 Z434 65)⟩,⟨Z1409,(R Z4766 u78 78),Z1409,Z1409⟩,⟨Z2218,(R Z5163 u78 78),Z2218,Z2218⟩,⟨(R u104 Z2869 104),Z6080,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u80 Z813 80),Z4036,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),Z4896,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2335 45),Z5381,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,Z6274,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,Z6638,(R u65 Z66 65)⟩,⟨Z1095,Z4256,Z1095,Z1095⟩,⟨Z1871,(R (R Z4984 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z5610,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3633,(R Z6991 u64 64),(R Z294 u78 78)⟩,⟨Z1317,(R Z4663 u124 124),Z1317,Z1317⟩,⟨(R u45 Z2090 45),(R Z5064 u78 78),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2773,Z5954,Z2773,Z2773⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3843,(R Z7829 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z4796 u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2241,Z5198,Z2241,Z2241⟩,⟨(R u113 Z2939 113),Z6130,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z907,(R (R Z4068 u12 12) u76 76),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),Z5411,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6380,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3413,(R Z6672 u64 64),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u24 Z1151 24),Z4333,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1947 u40 40),(R (R Z5001 u12 12) u76 76),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2615 113),(R Z5651 u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3674,(R Z7157 u64 64),(R u103 Z330 103)⟩,⟨Z1348,(R Z4723 u124 124),Z1348,Z1348⟩,⟨Z2156,(R Z5088 u78 78),Z2156,Z2156⟩,⟨Z2796,Z6002,Z2796,Z2796⟩⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,⟨(R u93 Z1495 93),Z4815,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2270,Z5320,Z2270,Z2270⟩,⟨Z2990,(R Z6166 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4096 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1758,(R (R Z4932 u12 12) u76 76),Z1758,Z1758⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5434,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3208 u94 94),Z6510,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3299,Z6556,(R u1 Z13 1)⟩,⟨Z1003,(R Z4136 u78 78),Z1003,Z1003⟩,⟨Z1822,(R (R Z4953 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z5490,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3496,(R Z6710 u64 64),(R Z188 u76 76)⟩,⟨(R u24 Z1214 24),Z4472,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5025 u12 12) u76 76),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2676 u124 124),(R Z5780 u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u80 Z381 80),Z3761,Z7699,(R u80 Z381 80)⟩,⟨Z1390,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1390,Z1390⟩,⟨Z2185,(R Z5136 u78 78),Z2185,Z2185⟩,⟨Z2831,Z6046,Z2831,Z2831⟩⟩,⟨⟨Z724,Z3991,Z724,Z724⟩,⟨(R u29 Z1565 29),Z4849,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z5350,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6228,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,Z6588,(R u1 Z38 1)⟩,⟨Z1035,Z4215,Z1035,Z1035⟩,⟨Z1853,(R (R Z4970 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z5545,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z264,Z3591,Z6849,Z264⟩,⟨Z1278,Z4587,Z1278,Z1278⟩,⟨(R u104 Z2067 104),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2748,(R Z5851 u124 124),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R Z7758 u64 64),(R u65 Z447 65)⟩,⟨Z1418,Z4774,Z1418,Z1418⟩,⟨Z2223,(R Z5177 u78 78),Z2223,Z2223⟩,⟨Z2877,Z6090,Z2877,Z2877⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4047,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u24 Z1611 24),(R Z4902 u124 124),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2339 45),Z5398,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3060,Z6286,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R Z6650 u64 64),(R u65 Z70 65)⟩,⟨Z1114,Z4280,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z4988 u12 12) u76 76) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2577 49),Z5616,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3641,Z7003,(R Z298 u78 78)⟩,⟨Z1323,Z4680,Z1323,Z1323⟩,⟨(R u109 Z2116 109),(R Z5072 u78 78),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,Z5962,Z2777,Z2777⟩⟩,⟨⟨(R Z510 u78 78),Z3854,Z7835,(R Z510 u78 78)⟩,⟨(R u29 Z1472 29),Z4802,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2245,Z5220,Z2245,Z2245⟩,⟨Z2950,Z6142,Z2950,Z2950⟩⟩,⟨⟨Z922,(R (R Z4075 u12 12) u76 76),Z922,Z922⟩,⟨Z1723,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1723,Z1723⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5417,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6388,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3427,Z6680,(R u83 (R u65 Z128 65) 83)⟩,⟨Z1190,Z4352,Z1190,Z1190⟩,⟨(R u104 Z1953 104),(R (R Z5006 u12 12) u76 76),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2645,Z5668,Z2645,Z2645⟩⟩,⟨⟨(R u103 Z336 103),Z3706,(R Z7264 u64 64),(R u103 Z336 103)⟩,⟨(R Z1355 u94 94),Z4731,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2165,(R Z5093 u78 78),Z2165,Z2165⟩,⟨(R Z2810 u39 39),Z6010,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z559 u76 76),Z3881,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),Z4822,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5324 u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),Z6180,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u83 Z970 83),(R (R Z4103 u12 12) u76 76),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1762,(R (R Z4936 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u80 Z2477 80),Z5441,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3233 u64 64),Z6518,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3306,Z6564,(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),(R Z4164 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1832,(R (R Z4957 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z5497,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3547,(R Z6730 u64 64),(R Z192 u76 76)⟩,⟨(R u24 Z1218 24),Z4527,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u103 Z2022 103),(R (R Z5036 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2680 u124 124),(R Z5787 u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3765,Z7716,(R u104 (R u80 Z388 80) 104)⟩,⟨(R u83 Z1395 83),(R Z4754 u78 78),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2189,(R Z5153 u78 78),Z2189,Z2189⟩,⟨Z2840,Z6062,Z2840,Z2840⟩⟩,⟨⟨(R Z748 u16 16),Z4007,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),Z4869,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2326 109),Z5361,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6252,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z6596,(R u1 Z42 1)⟩,⟨(R u29 Z1057 29),Z4228,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z1857 104),(R (R Z4975 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2550 113),Z5573,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z3613,(R Z6868 u64 64),Z270⟩,⟨(R u93 Z1292 93),Z4608,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2072 104),(R (R Z5052 u12 12) u76 76),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2754,(R Z5860 u124 124),Z2754,Z2754⟩⟩,⟨⟨Z465,Z3817,(R Z7781 u64 64),Z465⟩,⟨Z1428,Z4783,Z1428,Z1428⟩,⟨Z2231,(R Z5183 u78 78),Z2231,Z2231⟩,⟨(R Z2888 u88 88),(R Z6099 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4055 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1651 80),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2361 109),Z5403,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3067,Z6360,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,Z6656,(R u1 Z89 1)⟩,⟨Z1131,(R Z4304 u124 124),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4992 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2589 49),Z5639,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,Z3647,(R Z7021 u64 64),Z314⟩,⟨Z1330,Z4696,Z1330,Z1330⟩,⟨Z2133,(R Z5079 u78 78),Z2133,Z2133⟩,⟨Z2781,Z5974,Z2781,Z2781⟩⟩,⟨⟨Z525,Z3861,(R Z7848 u64 64),Z525⟩,⟨(R u29 Z1477 29),Z4807,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,Z5309,Z2253,Z2253⟩,⟨Z2961,Z6150,Z2961,Z2961⟩⟩,⟨⟨Z926,(R (R Z4080 u12 12) u76 76),Z926,Z926⟩,⟨Z1737,(R (R Z4923 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5422,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3181 u64 64),Z6396,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3455,Z6684,Z160⟩,⟨(R u24 Z1202 24),Z4368,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1966 104),(R (R Z5010 u12 12) u76 76),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2649,Z5697,Z2649,Z2649⟩⟩,⟨⟨Z343,Z3719,Z7285,Z343⟩,⟨Z1360,(R (R Z4735 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2173,(R (R Z5099 u78 78) u124 124),Z2173,Z2173⟩,⟨(R u103 Z2816 103),Z6018,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z563 u76 76),Z3886,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),Z4826,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z5329,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2998 u124 124),Z6196,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u83 Z980 83),(R (R (R Z4111 u12 12) u76 76) u124 124),(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R Z1786 u39 39),(R (R Z4940 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5452,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3242,Z6526,Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3260,Z6542,(R u1 Z4 1)⟩,⟨(R u83 (R Z985 u81 81) 83),(R (R Z4117 u12 12) u76 76),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u103 Z1796 103),(R (R Z4946 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2495 49),(R Z5470 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3463,Z6694,(R Z166 u12 12)⟩,⟨(R u24 Z1207 24),Z4405,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5017 u12 12) u76 76),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2654,Z5757,Z2654,Z2654⟩⟩,⟨⟨Z353,Z3735,(R Z7397 u64 64),Z353⟩,⟨(R Z1381 u19 19),(R (R Z4740 u12 12) u76 76),(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨Z2178,(R Z5117 u78 78),Z2178,Z2178⟩,⟨(R u103 Z2821 103),(R Z6028 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3975 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),Z4836,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z5336,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6210,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3314,Z6574,(R u65 Z28 65)⟩,⟨(R u83 Z1019 83),(R Z4183 u78 78),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u104 Z1845 104),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2523 49),(R Z5507 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R Z6805 u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1223 24),Z4556,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5041 u12 12) u76 76),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u113 Z2713 113),Z5806,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,Z7730,(R u1 Z408 1)⟩,⟨(R u83 Z1403 83),(R Z4763 u78 78),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2210,(R Z5159 u78 78),Z2210,Z2210⟩,⟨(R (R Z2861 u40 40) u64 64),Z6075,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z776,Z4024,Z776,Z776⟩,⟨(R u93 Z1590 93),Z4887,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z5378,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3048 u124 124),Z6268,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,Z6632,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),Z4248,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1863 104),(R (R Z4980 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2555 113),Z5592,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3619,(R Z6900 u64 64),Z286⟩,⟨Z1309,Z4620,Z1309,Z1309⟩,⟨(R u104 Z2082 104),(R Z5057 u78 78),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2769,Z5871,Z2769,Z2769⟩⟩,⟨⟨(R Z483 u12 12),Z3824,Z7824,(R Z483 u12 12)⟩,⟨Z1444,Z4789,Z1444,Z1444⟩,⟨Z2238,(R Z5192 u78 78),Z2238,Z2238⟩,⟨(R u113 Z2927 113),Z6116,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z904,(R (R Z4064 u12 12) u76 76),Z904,Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),Z5408,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3075 u64 64),Z6374,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,Z6666,(R u1 Z103 1)⟩,⟨(R Z1146 u94 94),Z4316,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1943,(R (R Z4998 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z5645,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3661,(R Z7036 u64 64),(R Z324 u39 39)⟩,⟨Z1341,Z4716,Z1341,Z1341⟩,⟨Z2150,(R (R Z5085 u78 78) u124 124),Z2150,Z2150⟩,⟨Z2786,Z5992,Z2786,Z2786⟩⟩,⟨⟨Z538,Z3874,Z538,Z538⟩,⟨(R u93 Z1492 93),Z4812,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2266 u12 12),Z5316,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2979,Z6160,Z2979,Z2979⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4087 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1754,(R (R Z4928 u12 12) u76 76),Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),Z5429,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3201,Z6498,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3293,Z6550,(R u1 Z10 1)⟩,⟨(R u24 Z1000 24),(R Z4124 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,(R (R Z4950 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2506 113),Z5477,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3491,Z6704,Z180⟩,⟨(R u24 Z1211 24),Z4436,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5022 u12 12) u76 76),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2670,(R Z5771 u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u24 Z365 24),Z3758,(R Z7551 u64 64),(R u24 Z365 24)⟩,⟨(R Z1385 u19 19),(R (R Z4745 u12 12) u76 76),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2182,(R Z5129 u78 78),Z2182,Z2182⟩,⟨Z2828,Z6036,Z2828,Z2828⟩⟩,⟨⟨(R Z694 u16 16),Z3983,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R Z4846 u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z5345,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z6218,Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z6582,Z35⟩,⟨Z1029,Z4196,Z1029,Z1029⟩,⟨(R u104 Z1850 104),(R (R Z4967 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2527 49),Z5514,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3582,Z6841,Z261⟩,⟨(R u24 Z1227 24),(R Z4580 u124 124),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5045 u12 12) u76 76),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2734,Z5842,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3799,Z7748,(R u65 Z440 65)⟩,⟨Z1413,(R Z4767 u78 78),Z1413,Z1413⟩,⟨Z2219,(R Z5164 u78 78),Z2219,Z2219⟩,⟨Z2871,Z6082,Z2871,Z2871⟩⟩,⟨⟨(R u80 Z823 80),(R Z4040 u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1594 93),(R Z4898 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2336 45),Z5386,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3054,Z6276,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,Z6640,(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),Z4265,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z1879 45),(R (R Z4985 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2574,Z5611,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u78 78),Z3635,Z6994,(R Z295 u78 78)⟩,⟨Z1318,(R Z4664 u124 124),Z1318,Z1318⟩,⟨Z2107,(R Z5066 u78 78),Z2107,Z2107⟩,⟨Z2774,Z5956,Z2774,Z2774⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3847,Z7830,(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u124 124),Z4798,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2242,(R Z5205 u124 124),Z2242,Z2242⟩,⟨Z2942,Z6132,Z2942,Z2942⟩⟩,⟨⟨Z908,(R (R Z4071 u12 12) u76 76),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),(R Z5412 u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6382,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z6674,(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),Z4335,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1948 u40 40),(R (R Z5002 u12 12) u76 76),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z5652,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z332,Z3675,Z7165,Z332⟩,⟨Z1349,(R Z4724 u124 124),Z1349,Z1349⟩,⟨Z2157,(R Z5089 u78 78),Z2157,Z2157⟩,⟨Z2802,Z6004,Z2802,Z2802⟩⟩,⟨⟨Z555,Z3878,Z555,Z555⟩,⟨(R u93 Z1496 93),Z4816,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2290 u76 76),Z5321,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2991,(R Z6168 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u83 Z967 83),(R (R Z4097 u12 12) u76 76),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1759,(R (R Z4933 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5436,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3209 u94 94),Z6512,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,Z6558,(R u1 Z18 1)⟩,⟨Z1004,(R Z4152 u78 78),Z1004,Z1004⟩,⟨Z1826,(R (R Z4954 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2511 113),Z5492,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3528,(R Z6712 u64 64),(R Z189 u76 76)⟩,⟨(R u24 Z1215 24),Z4508,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2015 103),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2677,(R Z5783 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u104 Z383 104),Z3762,(R Z7704 u64 64),(R u104 Z383 104)⟩,⟨(R u83 Z1391 83),(R (R Z4749 u12 12) u76 76),(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2186,(R Z5137 u78 78),Z2186,Z2186⟩,⟨(R u103 Z2832 103),Z6048,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z745 u16 16),Z3992,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1566 29),Z4852,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),Z5351,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z6232 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3323,Z6590,(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),Z4216,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,(R (R Z4972 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2531 49),Z5547,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z265,Z3593,Z6850,Z265⟩,⟨(R u93 Z1281 93),Z4588,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2068 104),(R (R Z5049 u12 12) u76 76),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2749,Z5852,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z452 65),Z3811,Z7761,(R u65 Z452 65)⟩,⟨Z1420,Z4777,Z1420,Z1420⟩,⟨Z2224,(R Z5179 u78 78),Z2224,Z2224⟩,⟨(R u104 Z2878 104),Z6092,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4048,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4903,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z5399,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3061,Z6288,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R Z6651 u64 64),(R u65 Z71 65)⟩,⟨Z1120,Z4296,Z1120,Z1120⟩,⟨(R u109 Z1905 109),(R (R Z4989 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z5620,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3642,(R Z7008 u64 64),(R Z299 u78 78)⟩,⟨Z1327,(R Z4683 u124 124),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5073 u78 78),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,Z5964,Z2778,Z2778⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3855,Z7844,(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1473 29),Z4803,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z5257,Z2247,Z2247⟩,⟨Z2952,Z6144,Z2952,Z2952⟩⟩,⟨⟨Z923,(R (R Z4076 u12 12) u76 76),Z923,Z923⟩,⟨Z1734,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1734,Z1734⟩,⟨(R u109 Z2420 109),Z5418,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6390,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3451,Z6681,(R u65 Z129 65)⟩,⟨(R u83 Z1192 83),Z4356,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u104 Z1961 104),(R (R Z5007 u12 12) u76 76),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2646,(R Z5669 u124 124),Z2646,Z2646⟩⟩,⟨⟨Z340,Z3708,Z7275,Z340⟩,⟨(R Z1356 u94 94),Z4732,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2166,(R Z5095 u78 78),Z2166,Z2166⟩,⟨(R Z2811 u39 39),Z6012,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z560 u76 76),Z3882,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R Z4823 u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z5325,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),Z6190,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u83 Z971 83),(R (R Z4104 u12 12) u76 76),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1763,(R (R Z4937 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u104 Z2478 104),Z5442,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨(R Z3234 u64 64),Z6520,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3310,(R Z6565 u64 64),(R u65 Z23 65)⟩,⟨(R u24 Z1008 24),(R Z4172 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,(R (R Z4959 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z5499,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3550,Z6741,(R Z193 u76 76)⟩,⟨(R u24 Z1219 24),Z4531,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u103 Z2029 103),(R (R Z5037 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2682 49),Z5796,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z390 80),Z3767,Z7718,(R u80 Z390 80)⟩,⟨Z1396,(R Z4756 u78 78),Z1396,Z1396⟩,⟨Z2197,(R (R Z5154 u78 78) u124 124),Z2197,Z2197⟩,⟨Z2841,Z6064,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z755 80),Z4009,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),Z4872,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2328 109),Z5362,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6254,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R Z6598 u64 64),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),Z4239,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z5576,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3614,Z6869,Z276⟩,⟨(R u93 Z1293 93),(R Z4612 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2073 104),(R (R Z5053 u12 12) u76 76),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2757,(R Z5861 u124 124),Z2757,Z2757⟩⟩,⟨⟨Z466,Z3818,(R Z7786 u64 64),Z466⟩,⟨Z1435,Z4784,Z1435,Z1435⟩,⟨Z2233,(R (R Z5184 u78 78) u124 124),Z2233,Z2233⟩,⟨Z2893,(R Z6100 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4056 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R (R Z4907 u12 12) u76 76) u78 78),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u109 Z2363 109),Z5404,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3068,Z6362,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,Z6658,(R u1 Z90 1)⟩,⟨Z1140,Z4308,Z1140,Z1140⟩,⟨Z1924,(R (R Z4993 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R Z5640 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z317,Z3649,(R Z7026 u64 64),Z317⟩,⟨Z1333,Z4704,Z1333,Z1333⟩,⟨Z2136,(R Z5081 u78 78),Z2136,Z2136⟩,⟨Z2782,Z5976,Z2782,Z2782⟩⟩,⟨⟨Z529,Z3864,Z529,Z529⟩,⟨(R u29 Z1483 29),Z4808,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2254,Z5312,Z2254,Z2254⟩,⟨Z2962,Z6152,Z2962,Z2962⟩⟩,⟨⟨Z927,(R (R Z4081 u12 12) u76 76),Z927,Z927⟩,⟨Z1749,(R (R Z4924 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u109 Z2424 109),Z5424,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3182 u64 64),(R Z6398 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3456,(R Z6686 u64 64),(R Z162 u12 12)⟩,⟨(R u24 Z1203 24),Z4384,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1968,(R (R Z5011 u12 12) u76 76),Z1968,Z1968⟩,⟨Z2650,Z5701,Z2650,Z2650⟩⟩,⟨⟨(R u103 Z344 103),Z3726,(R Z7289 u64 64),(R u103 Z344 103)⟩,⟨Z1363,(R (R Z4736 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2174,(R Z5100 u78 78),Z2174,Z2174⟩,⟨Z2817,Z6020,Z2817,Z2817⟩⟩,⟨⟨Z564,(R (R Z3898 u12 12) u76 76),Z564,Z564⟩,⟨(R u29 Z1506 29),Z4827,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2306 45),Z5330,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z6198,Z2999,Z2999⟩⟩,⟨⟨(R u83 Z981 83),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R Z1787 u39 39),(R (R Z4941 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2490 49),Z5453,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3243,Z6528,Z3243,Z3243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3261,Z6544,(R u1 Z5 1)⟩,⟨(R u83 (R Z986 u81 81) 83),(R (R Z4119 u12 12) u76 76),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R u103 Z1808 103),(R (R Z4947 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2496 49),Z5472,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3465,Z6696,(R Z167 u12 12)⟩,⟨(R u24 Z1208 24),Z4407,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2661,Z5759,Z2661,Z2661⟩⟩,⟨⟨Z354,Z3738,Z7519,Z354⟩,⟨(R Z1382 u19 19),(R (R Z4741 u12 12) u76 76),(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2179,(R Z5122 u78 78),Z2179,Z2179⟩,⟨Z2822,Z6029,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3976 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z4837,Z1553,Z1553⟩,⟨(R u109 Z2316 109),Z5338,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z6212,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3315 u124 124),Z6576,(R u65 Z30 65)⟩,⟨(R u83 Z1023 83),(R Z4184 u78 78),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1846,(R (R Z4964 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z5508,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z6832,(R u65 Z232 65)⟩,⟨(R u24 Z1224 24),Z4564,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5042 u12 12) u76 76),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2714 113),Z5839,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,Z7734,(R u1 Z414 1)⟩,⟨(R u83 Z1404 83),(R Z4764 u78 78),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2212,(R Z5160 u78 78),Z2212,Z2212⟩,⟨Z2867,Z6076,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z811 80),Z4032,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1591 93),Z4888,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2333 45),(R Z5379 u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3049 u124 124),Z6270,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z6634,(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z4251,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1864,(R (R Z4981 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2556 113),Z5593,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3620,Z6910,Z289⟩,⟨Z1310,Z4651,Z1310,Z1310⟩,⟨Z2083,(R Z5060 u78 78),Z2083,Z2083⟩,⟨Z2770,Z5875,Z2770,Z2770⟩⟩,⟨⟨Z495,Z3829,Z7825,Z495⟩,⟨Z1450,Z4792,Z1450,Z1450⟩,⟨Z2239,Z5193,Z2239,Z2239⟩,⟨(R u113 Z2928 113),Z6126,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z905,(R (R Z4065 u12 12) u76 76),Z905,Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),(R Z5409 u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3077 u64 64),Z6376,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3395,Z6668,(R u65 Z115 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4319,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1945 u40 40),(R (R (R Z4999 u12 12) u76 76) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2613 113),Z5646,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3671,(R Z7052 u64 64),(R Z325 u39 39)⟩,⟨Z1342,Z4719,Z1342,Z1342⟩,⟨Z2151,(R Z5086 u78 78),Z2151,Z2151⟩,⟨Z2787,Z5994,Z2787,Z2787⟩⟩,⟨⟨Z550,Z3875,Z550,Z550⟩,⟨(R u93 Z1493 93),Z4813,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2268 u12 12),Z5317,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2982,Z6162,Z2982,Z2982⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4088 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1755,(R (R Z4930 u12 12) u76 76),Z1755,Z1755⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5430,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3206 u94 94),Z6500,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3294,Z6552,(R u1 Z11 1)⟩,⟨(R u24 Z1001 24),(R Z4128 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1820,(R (R Z4951 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2507 113),(R Z5478 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z183,Z3493,(R Z6706 u64 64),Z183⟩,⟨(R u24 Z1212 24),Z4452,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5023 u12 12) u76 76),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2673,Z5775,Z2673,Z2673⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3759,Z7559,(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1386 u19 19),(R (R Z4746 u12 12) u76 76),(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2183,(R Z5133 u78 78),Z2183,Z2183⟩,⟨(R u103 Z2829 103),Z6038,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z695 u16 16),Z3984,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),Z4847,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2320 109),Z5347,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,Z6224,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,Z6584,(R u1 Z36 1)⟩,⟨Z1030,Z4200,Z1030,Z1030⟩,⟨(R u104 Z1851 104),(R (R Z4968 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2528 49),Z5515,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3585,Z6842,Z262⟩,⟨Z1254,Z4583,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5046 u12 12) u76 76),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2737,Z5845,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z441 65),Z3800,Z7752,(R u65 Z441 65)⟩,⟨Z1414,Z4771,Z1414,Z1414⟩,⟨Z2220,(R Z5174 u78 78),Z2220,Z2220⟩,⟨(R u104 Z2872 104),Z6084,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4043,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1595 93),Z4899,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2337 45),(R Z5387 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3055,Z6278,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,Z6644,(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),Z4273,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1880 45),(R (R Z4986 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2575,(R Z5614 u124 124),Z2575,Z2575⟩⟩,⟨⟨Z296,Z3637,Z6996,Z296⟩,⟨Z1321,Z4672,Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R Z5069 u78 78),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,Z5958,Z2775,Z2775⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3848,(R Z7831 u64 64),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1468 29),Z4799,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,Z5213,Z2243,Z2243⟩,⟨Z2946,Z6134,Z2946,Z2946⟩⟩,⟨⟨Z920,(R (R Z4072 u12 12) u76 76),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5415 u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6384,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,Z6676,(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),Z4336,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1950 u40 40),(R (R Z5003 u12 12) u76 76),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z5654,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z334,Z3677,(R Z7214 u64 64),Z334⟩,⟨Z1353,(R Z4727 u124 124),Z1353,Z1353⟩,⟨Z2159,(R Z5090 u78 78),Z2159,Z2159⟩,⟨Z2805,Z6006,Z2805,Z2805⟩⟩,⟨⟨Z556,Z3879,Z556,Z556⟩,⟨(R u93 Z1497 93),Z4817,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5322,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2992,Z6172,Z2992,Z2992⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z4099 u12 12) u76 76),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1760,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1760,Z1760⟩,⟨Z2473,Z5439,Z2473,Z2473⟩,⟨Z3211,Z6514,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3304,Z6560,(R u65 Z19 65)⟩,⟨Z1005,(R Z4155 u78 78),Z1005,Z1005⟩,⟨Z1827,(R (R Z4955 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2512 113),Z5493,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z190,Z3531,Z6724,Z190⟩,⟨(R u24 Z1216 24),Z4515,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2016 103),(R (R Z5027 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2678 u124 124),Z5785,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u80 Z384 80),Z3763,Z7712,(R u80 Z384 80)⟩,⟨Z1393,(R (R Z4750 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2187,(R Z5141 u78 78),Z2187,Z2187⟩,⟨(R u103 Z2833 103),Z6058,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z746 u16 16),Z3995,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R Z4856 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2324 109),Z5353,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6238,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,Z6592,(R u1 Z40 1)⟩,⟨Z1042,Z4219,Z1042,Z1042⟩,⟨(R u104 Z1855 104),(R (R Z4973 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2532 49),Z5553,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3595,(R Z6855 u64 64),Z267⟩,⟨(R u93 Z1286 93),Z4596,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2069 104),(R (R Z5050 u12 12) u76 76),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2750,(R Z5857 u124 124),Z2750,Z2750⟩⟩,⟨⟨Z455,Z3813,(R Z7762 u64 64),Z455⟩,⟨Z1424,(R Z4781 u124 124),Z1424,Z1424⟩,⟨Z2225,(R (R Z5180 u78 78) u124 124),Z2225,Z2225⟩,⟨(R u104 Z2880 104),Z6094,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2358 109),(R Z5400 u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3062,(R Z6292 u64 64),Z3062,Z3062⟩⟩⟩,⟨⟨⟨Z87,Z3372,(R Z6652 u64 64),Z87⟩,⟨Z1127,Z4300,Z1127,Z1127⟩,⟨(R u109 Z1906 109),(R (R Z4990 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),(R Z5635 u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3644,Z7017,Z300⟩,⟨Z1328,Z4691,Z1328,Z1328⟩,⟨(R u109 Z2122 109),(R Z5074 u78 78),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2779,Z5966,Z2779,Z2779⟩⟩,⟨⟨Z512,Z3856,Z7846,Z512⟩,⟨(R u29 Z1475 29),Z4804,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2248,Z5283,Z2248,Z2248⟩,⟨Z2958,Z6146,Z2958,Z2958⟩⟩,⟨⟨Z924,(R (R Z4077 u12 12) u76 76),Z924,Z924⟩,⟨Z1735,(R (R Z4921 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2421 109),Z5419,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6392,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3452,Z6682,(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1193 83),Z4364,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u104 Z1962 104),(R (R Z5008 u12 12) u76 76),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2647,Z5674,Z2647,Z2647⟩⟩,⟨⟨(R u103 Z341 103),Z3715,(R Z7277 u64 64),(R u103 Z341 103)⟩,⟨(R Z1358 u94 94),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2170,(R Z5096 u78 78),Z2170,Z2170⟩,⟨(R Z2812 u39 39),Z6014,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z561 u76 76),Z3883,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),Z4824,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2299 45),Z5326,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),Z6192,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u83 Z972 83),(R (R Z4107 u12 12) u76 76),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1765,(R (R Z4938 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5444,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R Z3235 u64 64),Z6522,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3311 u124 124),(R Z6566 u64 64),(R u65 Z24 65)⟩,⟨Z1009,(R Z4175 u78 78),Z1009,Z1009⟩,⟨Z1834,(R (R Z4960 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2518 113),Z5501,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3555,Z6742,Z194⟩,⟨(R u24 Z1220 24),Z4536,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5038 u12 12) u76 76),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u49 Z2687 49),Z5800,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3769,Z7725,(R u104 Z392 104)⟩,⟨(R u83 Z1400 83),(R Z4757 u78 78),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2198,(R Z5155 u78 78),Z2198,Z2198⟩,⟨(R u24 Z2844 24),Z6066,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z757 80),Z4012,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),Z4874,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,Z5375,Z2329,Z2329⟩,⟨Z3045,Z6256,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z6599 u64 64),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z4240,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,(R (R Z4977 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z5577,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z277,Z3615,(R Z6873 u64 64),Z277⟩,⟨(R u93 Z1299 93),Z4615,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2074 104),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2762,Z5864,Z2762,Z2762⟩⟩,⟨⟨Z476,Z3820,Z7789,Z476⟩,⟨(R Z1437 u12 12),Z4785,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2235,(R Z5186 u78 78),Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z6102,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4060 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1659,(R (R (R Z4908 u12 12) u76 76) u78 78),Z1659,Z1659⟩,⟨(R Z2381 u78 78),(R Z5405 u124 124),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3072,Z6364,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3384,Z6660,(R u1 Z92 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4312,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1930,(R (R Z4995 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2603 113),Z5642,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z3651,Z7029,Z321⟩,⟨Z1335,(R Z4709 u124 124),Z1335,Z1335⟩,⟨Z2144,(R Z5082 u78 78),Z2144,Z2144⟩,⟨Z2783,Z5986,Z2783,Z2783⟩⟩,⟨⟨Z530,Z3866,Z530,Z530⟩,⟨(R u93 Z1489 93),Z4809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2256,Z5313,Z2256,Z2256⟩,⟨Z2965,Z6154,Z2965,Z2965⟩⟩,⟨⟨Z928,(R (R Z4083 u12 12) u76 76),Z928,Z928⟩,⟨Z1750,(R (R Z4925 u12 12) u76 76),Z1750,Z1750⟩,⟨Z2435,Z5425,Z2435,Z2435⟩,⟨Z3183,(R Z6400 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3458,(R Z6688 u64 64),(R Z163 u12 12)⟩,⟨(R u24 Z1204 24),Z4385,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,(R (R Z5012 u12 12) u76 76),Z1969,Z1969⟩,⟨Z2651,(R Z5722 u124 124),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z345 103),Z3729,(R Z7291 u64 64),(R u103 Z345 103)⟩,⟨Z1364,(R (R Z4737 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2175,(R Z5101 u78 78),Z2175,Z2175⟩,⟨Z2818,Z6022,Z2818,Z2818⟩⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,⟨(R u29 Z1507 29),Z4828,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2312 45),Z5331,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3005,Z6200,Z3005,Z3005⟩⟩,⟨⟨(R u83 Z982 83),(R (R Z4113 u12 12) u76 76),(R u83 Z982 83),(R u83 Z982 83)⟩,⟨(R Z1788 u39 39),(R (R Z4942 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2491 49),Z5464,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3245,(R Z6532 u64 64),Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z6546,(R u1 Z8 1)⟩,⟨(R u83 (R Z988 u81 81) 83),(R (R Z4120 u12 12) u76 76),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u103 Z1809 103),(R (R Z4948 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2498 49),Z5475,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z177,Z3488,(R Z6698 u64 64),Z177⟩,⟨(R u24 Z1209 24),(R Z4412 u124 124),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5019 u12 12) u76 76),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2664,Z5768,Z2664,Z2664⟩⟩,⟨⟨(R u24 Z356 24),Z3739,(R Z7530 u64 64),(R u24 Z356 24)⟩,⟨Z1383,(R (R Z4742 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2180,(R Z5123 u78 78),Z2180,Z2180⟩,⟨(R u103 Z2823 103),Z6030,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3979 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z4839,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z5342,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3016,Z6214,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3316 u124 124),Z6578,(R u65 Z32 65)⟩,⟨(R u83 Z1024 83),(R Z4187 u78 78),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1847,(R (R Z4965 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z5511,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3574,(R Z6838 u64 64),Z244⟩,⟨(R u24 Z1225 24),Z4573,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5043 u12 12) u76 76),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2720 113),(R Z5840 u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3795,Z7735,(R u1 Z421 1)⟩,⟨(R u83 Z1406 83),(R (R Z4765 u78 78) u124 124),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2217,(R (R Z5162 u78 78) u124 124),Z2217,Z2217⟩,⟨Z2868,Z6078,Z2868,Z2868⟩⟩,⟨⟨(R u80 Z812 80),Z4035,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1592 93),(R Z4891 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),Z5380,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3050 u124 124),Z6272,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,Z6636,(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),Z4252,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1868,(R (R Z4982 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2557 113),(R Z5595 u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3632,(R Z6916 u64 64),Z292⟩,⟨Z1315,Z4656,Z1315,Z1315⟩,⟨(R u45 Z2084 45),(R Z5063 u78 78),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2771,Z5953,Z2771,Z2771⟩⟩,⟨⟨Z505,Z3830,(R Z7826 u64 64),Z505⟩,⟨(R (R Z1462 u76 76) u124 124),Z4795,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2240,Z5196,Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z6128,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z906,(R (R Z4067 u12 12) u76 76),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),Z5410,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3078 u64 64),Z6378,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R Z6670 u64 64),(R u65 Z116 65)⟩,⟨Z1148,Z4332,Z1148,Z1148⟩,⟨(R Z1946 u40 40),(R (R Z5000 u12 12) u76 76),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z5647 u124 124),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z329,Z3672,(R Z7127 u64 64),Z329⟩,⟨Z1347,Z4720,Z1347,Z1347⟩,⟨Z2152,(R Z5087 u78 78),Z2152,Z2152⟩,⟨Z2791,Z5996,Z2791,Z2791⟩⟩,⟨⟨Z551,Z3876,Z551,Z551⟩,⟨(R u93 Z1494 93),Z4814,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2269,Z5318,Z2269,Z2269⟩,⟨Z2989,(R Z6165 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4095 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1756,(R (R Z4931 u12 12) u76 76),Z1756,Z1756⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5433,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3207 u94 94),Z6508,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3298,Z6554,(R u1 Z12 1)⟩,⟨(R u24 Z1002 24),(R Z4132 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,(R (R Z4952 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z5479,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z186,Z3495,(R Z6708 u64 64),Z186⟩,⟨(R u24 Z1213 24),Z4468,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5024 u12 12) u76 76),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R Z2675 u124 124),(R Z5776 u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z380,Z3760,Z7691,Z380⟩,⟨(R u83 Z1388 83),(R (R Z4747 u12 12) u76 76),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2184,(R (R Z5135 u78 78) u124 124),Z2184,Z2184⟩,⟨(R u103 Z2830 103),Z6040,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z696,Z3988,Z696,Z696⟩,⟨(R u29 Z1564 29),Z4848,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),(R Z5349 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3025,Z6226,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,Z6586,(R u1 Z37 1)⟩,⟨Z1031,Z4212,Z1031,Z1031⟩,⟨Z1852,(R (R Z4969 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2529 49),Z5517,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3589,(R Z6847 u64 64),Z263⟩,⟨(R u29 Z1255 29),Z4584,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5047 u12 12) u76 76),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2743,(R Z5847 u124 124),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z3801,(R Z7753 u64 64),(R u65 Z446 65)⟩,⟨Z1417,Z4772,Z1417,Z1417⟩,⟨Z2222,(R Z5176 u78 78),Z2222,Z2222⟩,⟨(R u104 Z2874 104),Z6086,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4044,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1606,(R Z4901 u124 124),Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z5397,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3056,Z6284,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3353,Z6648,(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),Z4276,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1894 u39 39),(R (R Z4987 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2576 49),Z5615,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3639,(R Z7000 u64 64),(R Z297 u78 78)⟩,⟨Z1322,Z4676,Z1322,Z1322⟩,⟨(R u109 Z2115 109),(R Z5071 u78 78),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,Z5960,Z2776,Z2776⟩⟩,⟨⟨(R Z509 u76 76),Z3850,(R Z7832 u64 64),(R Z509 u76 76)⟩,⟨(R u29 Z1471 29),Z4801,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,Z5218,Z2244,Z2244⟩,⟨Z2947,Z6136,Z2947,Z2947⟩⟩,⟨⟨Z921,(R (R Z4073 u12 12) u76 76),Z921,Z921⟩,⟨Z1712,(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),Z1712,Z1712⟩,⟨(R u109 Z2411 109),(R Z5416 u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3424,Z6678,(R u83 (R u65 Z126 65) 83)⟩,⟨(R u83 Z1187 83),Z4344,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u104 Z1951 104),(R (R Z5005 u12 12) u76 76),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2628,Z5666,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z335 103),Z3679,(R Z7256 u64 64),(R u103 Z335 103)⟩,⟨(R Z1354 u94 94),(R Z4728 u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2164,(R Z5092 u78 78),Z2164,Z2164⟩,⟨Z2809,Z6008,Z2809,Z2809⟩⟩,⟨⟨Z557,Z3880,Z557,Z557⟩,⟨(R (R u93 Z1499 93) u94 94),Z4820,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5323,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z6178,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u83 Z969 83),(R (R Z4100 u12 12) u76 76),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1761,(R (R Z4935 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z5440 u124 124),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3232 u64 64),Z6516,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3305,Z6562,(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),(R Z4156 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,(R (R Z4956 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2513 113),Z5495,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3546,Z6725,(R Z191 u76 76)⟩,⟨(R u24 Z1217 24),Z4516,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2021 103),(R (R Z5028 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2679 u124 124),(R Z5786 u124 124),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z3764,Z7715,(R u104 Z386 104)⟩,⟨(R u83 Z1394 83),(R Z4753 u78 78),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2188,(R (R Z5145 u78 78) u124 124),Z2188,Z2188⟩,⟨Z2835,Z6060,Z2835,Z2835⟩⟩,⟨⟨(R Z747 u16 16),Z3996,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),Z4862,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2325 109),Z5357,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6240,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z6594,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4220,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1856 104),(R (R Z4974 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2549 113),Z5555,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z268,Z3596,Z6863,Z268⟩,⟨(R u93 Z1287 93),Z4604,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2070 104),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2752,Z5859,Z2752,Z2752⟩⟩,⟨⟨Z459,Z3816,Z7776,Z459⟩,⟨Z1426,Z4782,Z1426,Z1426⟩,⟨Z2230,(R Z5181 u78 78),Z2230,Z2230⟩,⟨(R u104 Z2883 104),(R Z6098 u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2360 109),Z5402,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3066,Z6358,Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z6654,Z88⟩,⟨Z1128,(R Z4301 u124 124),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4991 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2587 49),Z5638,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z3645,Z7019,Z308⟩,⟨Z1329,Z4692,Z1329,Z1329⟩,⟨(R u109 Z2128 109),(R Z5076 u78 78),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2780,Z5968,Z2780,Z2780⟩⟩,⟨⟨Z524,Z3860,(R Z7847 u64 64),Z524⟩,⟨(R u29 Z1476 29),Z4806,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2250,Z5302,Z2250,Z2250⟩,⟨Z2959,Z6148,Z2959,Z2959⟩⟩,⟨⟨Z925,(R (R Z4079 u12 12) u76 76),Z925,Z925⟩,⟨Z1736,(R (R Z4922 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5420,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3158,Z6394,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z141,Z3454,Z6683,Z141⟩,⟨(R Z1198 u88 88),Z4367,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1963 104),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2648,Z5694,Z2648,Z2648⟩⟩,⟨⟨(R u103 Z342 103),Z3716,(R Z7282 u64 64),(R u103 Z342 103)⟩,⟨(R Z1359 u94 94),(R (R Z4734 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2171,(R Z5097 u78 78),Z2171,Z2171⟩,⟨Z2815,Z6016,Z2815,Z2815⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),Z4825,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2302 45),Z5327,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,Z6194,Z2997,Z2997⟩⟩,⟨⟨(R u83 Z979 83),(R (R Z4108 u12 12) u76 76),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1773,(R (R Z4939 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u80 Z2480 80),Z5445,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3237,Z6524,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u124 124),(R Z6567 u64 64),(R u65 Z25 65)⟩,⟨(R u83 Z1017 83),(R Z4176 u78 78),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1838,(R (R Z4961 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5503 u124 124),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3559,(R Z6747 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1221 24),Z4539,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2705,Z5801,Z2705,Z2705⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3771,(R Z7726 u64 64),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u83 Z1401 83),(R Z4759 u78 78),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2199,(R Z5156 u78 78),Z2199,Z2199⟩,⟨(R u24 Z2847 24),Z6068,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 Z758 80),Z4015,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1582 93),Z4885,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2330 45),Z5376,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u124 124),Z6258,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,(R Z6600 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R Z4244 u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1861 104),(R (R Z4978 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2553 113),(R Z5581 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3616,Z6876,Z283⟩,⟨(R Z1304 u81 81),Z4616,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u104 Z2075 104),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2764,(R Z5866 u124 124),Z2764,Z2764⟩⟩,⟨⟨Z477,Z3821,Z7820,Z477⟩,⟨Z1440,Z4787,Z1440,Z1440⟩,⟨Z2236,(R (R Z5190 u78 78) u124 124),Z2236,Z2236⟩,⟨(R u49 Z2907 49),Z6106,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z883,(R (R Z4061 u12 12) u76 76),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z5406,Z2382,Z2382⟩,⟨(R Z3073 u64 64),Z6366,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,Z6662,(R u1 Z99 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4313,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1931,(R (R Z4996 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z5643,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3654,(R Z7030 u64 64),(R Z322 u39 39)⟩,⟨Z1336,(R Z4712 u124 124),Z1336,Z1336⟩,⟨Z2145,(R Z5083 u78 78),Z2145,Z2145⟩,⟨Z2784,Z5988,Z2784,Z2784⟩⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨(R u93 Z1490 93),(R Z4810 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2259,Z5314,Z2259,Z2259⟩,⟨Z2970,Z6156,Z2970,Z2970⟩⟩,⟨⟨Z929,(R (R Z4084 u12 12) u76 76),Z929,Z929⟩,⟨Z1752,(R (R Z4926 u12 12) u76 76),Z1752,Z1752⟩,⟨(R (R Z2456 u40 40) u64 64),Z5427,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3195,Z6494,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z164,Z3460,Z6690,Z164⟩,⟨(R u24 Z1205 24),Z4387,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1975,(R (R Z5014 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2652,Z5723,Z2652,Z2652⟩⟩,⟨⟨(R u103 Z346 103),Z3730,(R Z7382 u64 64),(R u103 Z346 103)⟩,⟨Z1370,(R (R Z4738 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2176,(R Z5109 u78 78),Z2176,Z2176⟩,⟨(R u103 Z2819 103),Z6024,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3958,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z4831,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2313 109),Z5333,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,Z6206,Z3006,Z3006⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z4115 u12 12) u76 76),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1789,(R (R Z4943 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2492 49),Z5467,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3258,Z6534,Z3258,Z3258⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41981 ok41981)
