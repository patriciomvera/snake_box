import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s24919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 7527055302971760164908) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565911115726917) (lf 6789140490831622602772) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1826975)) (node (node (lf 110511187370119) (lf 3211609) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 109964048269376) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 127555697705016) (lf 128107132035269) (lf 128107132035269)) (lf 6912794663)) (node (node (lf 29139004465171) (lf 94568200896536) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 6789041405042750504968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771796639890) (lf 7305739406784581795878) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16040960209)) (node (node (lf 48929945329673) (lf 123155772080156) (lf 48929945329673) (lf 48929945329673)) (node (lf 516157) (lf 8781388846397831544844) (lf 516157) (lf 516157)) (lf 12691792317210438565912) (lf 1139544861982818492))) (node (node (node (lf 2483134469) (lf 3359023) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 112161729380396) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 90170020102166) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1153045214564942040)) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 116561655005256) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 135253218738246) (lf 13758980235) (lf 13758980235)) (lf 1621353597059530792)) (node (node (lf 117108525703317) (lf 138548666662936) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 8707601867903835865096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 8560226100085774745656) (lf 119311307415701) (lf 119311307415701)) (lf 2105553)) (node (node (lf 828746454143238280) (lf 9297969747952281223198) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1400987) (lf 82472901722126) (lf 1400987) (lf 1400987)) (lf 1008925627905638552) (lf 2105537))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 9298077843139431333934) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 8560117995003019984918) (lf 1646665) (lf 1646665)) (lf 1876069)) (node (node (lf 774704907278172292) (lf 3277173) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564794618024) (lf 138553498501216) (lf 105564794618024) (lf 105564794618024)) (node (lf 130305886871693) (lf 135255768875116) (lf 130305886871693) (lf 130305886871693)) (lf 59930564993069)) (node (node (lf 47830836387863) (lf 92369446043676) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7674737322161552801800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 9002983994349209714758) (lf 65426915254295) (lf 65426915254295)) (lf 13724904574675183108148)) (node (node (lf 103914386137229) (lf 117658348077086) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 135249460641806) (lf 12685058221) (lf 12685058221)) (lf 1826971) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 11745468587) (lf 112162266251316) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 135250937036836) (lf 57729259970569) (lf 57729259970569)) (lf 15906676933)) (node (node (lf 5435940877) (lf 7526974227183351070744) (lf 5435940877) (lf 5435940877)) (node (lf 64325524299813) (lf 12349300792) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 8781478931584518651940) (lf 5436448841) (lf 5436448841)) (lf 139104127590605)) (node (node (lf 118208171532423) (lf 7822284264148849655836) (lf 118208171532423) (lf 118208171532423)) (node (lf 11511025036863824265240) (lf 6789068428839538032652) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8191327264458147414166) (lf 16577781975)) (node (node (lf 8191210140077751713934) (lf 109962437656616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 8560172033800502018062) (lf 12819292335) (lf 12819292335)) (lf 16980386013) (lf 3326231)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 98967589650476) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940565911115702276) (lf 8707601874500905631764) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 12986944728738600517712)) (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992653) (lf 123158187999296) (lf 12684992653) (lf 12684992653)) (node (lf 128106595131529) (lf 108864805060676) (lf 128106595131529) (lf 128106595131529)) (lf 15638257831)) (node (node (lf 29139004465157) (lf 7084360455804573614104) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 101164197019656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610133) (lf 9002839861568947552294) (lf 64327403610133) (lf 64327403610133)) (lf 1958121)) (node (node (lf 10330573028832560988168) (lf 92369580261406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516147) (lf 7674674273965792755724) (lf 516147) (lf 516147)) (lf 123709622509781) (lf 140753999085790))) (node (node (node (lf 4630814725) (lf 3506479) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 116559775957036) (lf 31338833174537) (lf 31338833174537)) (node (lf 56630687883271) (lf 118757322850326) (lf 56630687883271) (lf 56630687883271)) (lf 843877)) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 117661435084876) (lf 16040452239) (lf 16040452239)) (node (lf 42336231399437) (lf 129756331606096) (lf 42336231399437) (lf 42336231399437)) (lf 15638241449)) (node (node (lf 99516339626117) (lf 6198817663272125448220) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669491) (lf 7969741112153366380552) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 9003056044246666379320) (lf 134704470204565) (lf 134704470204565)) (lf 111830139851395719213236274)) (node (node (lf 972878684850667656) (lf 105563719991326) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 9445408583757311688718) (lf 4362575917) (lf 4362575917)) (lf 761939) (lf 141304224555201))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 11342749833) (lf 138550143057966) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 9076734915458884042774) (lf 40136939708425) (lf 40136939708425)) (lf 7047258149)) (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 138552693194836) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 140753998184566) (lf 130306155323533) (lf 130306155323533)) (lf 13429788191944845590572)) (node (node (lf 84023517546408279848181766) (lf 7895981168451274506268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 8560226073697495678984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 103367511432038939215052822) (lf 139104664461525)) (node (node (lf 990895282651873420) (lf 94569274638376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091053) (lf 7231862345302922264590) (lf 16980091053) (lf 16980091053)) (lf 1810525) (lf 3293449))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 15772016811) (lf 116560312827956) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 108862791794726) (lf 57730333745161) (lf 57730333745161)) (lf 15369543845)) (node (node (lf 149538950201356) (lf 6198817661073102192664) (lf 149538950201356) (lf 149538950201356)) (node (lf 93091568025198314593337364) (lf 14496522328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 7969876235535350530084) (lf 123709085556937) (lf 123709085556937)) (lf 1957999)) (node (node (lf 7896026205551489900690) (lf 109961632350236) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 90169349013516) (lf 101717107974297) (lf 101717107974297)) (lf 9076798001593970114710) (lf 1024123)) (node (node (lf 10773348927599102173188) (lf 112161460944936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564847) (lf 9445705821332718682126) (lf 1564847) (lf 1564847)) (lf 14832803997) (lf 3490073)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 100067101294636) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377215173) (lf 7305739396888977145876) (lf 125908377215173) (lf 125908377215173)) (lf 12987084341976316444752)) (node (node (lf 7379454317793297612932) (lf 3408225) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9298113881832055013440) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 129755526299716) (lf 128107668906121) (lf 128107668906121)) (lf 16577781959)) (node (node (lf 86321931657363) (lf 100065759117336) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 118756383326216) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 8560226090190170095654) (lf 119311307530437) (lf 119311307530437)) (lf 17248919785)) (node (node (lf 119307280507029) (lf 7527046288075924013086) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564861) (lf 8560226075896518934540) (lf 1564861) (lf 1564861)) (lf 123709622509721) (lf 135255903944894))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 138550008840236) (lf 57728185999397) (lf 57728185999397)) (node (lf 1468229559387742214) (lf 6789140491931134230550) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1594336947366314084)) (node (node (lf 5167751181) (lf 3244397) (lf 5167751181) (lf 5167751181)) (node (lf 11745468585) (lf 9298113888429124780108) (lf 11745468585) (lf 11745468585)) (node (lf 59928820162573) (lf 127557845188696) (lf 59928820162573) (lf 59928820162573)) (lf 7449976939)) (node (node (lf 6641530511650192507012) (lf 7379409283991684235292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 9445480638052814864392) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 8560181070686570725444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880275)) (node (node (lf 1286299) (lf 112160789856286) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 107761669537806) (lf 4094074909) (lf 4094074909)) (lf 778315) (lf 3195139))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 128104447385737) (lf 100067638165556) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 107763145932836) (lf 57730333745223) (lf 57730333745223)) (lf 7852564549)) (node (node (lf 96217938911371) (lf 3441021) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482805) (lf 10403037198) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132676) (lf 8560036937906308562980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980484331)) (node (node (lf 100615985504407) (lf 7527055294175667142684) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 8707908112678497615880) (lf 31339772813337) (lf 31339772813337)) (lf 122610110881991) (lf 1135041812513980628)) (node (node (lf 10551960965571011592206) (lf 95668786282536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 9002749776382260445198) (lf 4362592303) (lf 4362592303)) (lf 6510321693) (lf 3457297))) (node (node (node (lf 2751537159) (lf 3457357) (lf 2751537159) (lf 2751537159)) (node (lf 59927477723173) (lf 109963377180726) (lf 59927477723173) (lf 59927477723173)) (node (lf 110514274869385) (lf 129753513033766) (lf 110514274869385) (lf 110514274869385)) (lf 7986815079)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 16509788278) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 8560181053094384680996) (lf 123159329734856) (lf 123159329734856)) (lf 16040943791)) (node (node (lf 1253401) (lf 7896125283639350624284) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 114358605185036) (lf 106115288703129) (lf 106115288703129)) (lf 53332287348809) (lf 114852675792889672658288700)) (node (node (lf 125906229469349) (lf 123156577386536) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705601592) (lf 107762072190996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 6510338135) (lf 3473693)))) (node (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531660455) (lf 109962706092076) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 8707691946493453205524) (lf 117111747289221) (lf 117111747289221)) (lf 141302345474257)) (node (node (lf 2885804043) (lf 3514795) (lf 2885804043) (lf 2885804043)) (node (lf 11142112669538808283150) (lf 112163608428616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769480) (lf 114362497499206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1621353597059760200)) (node (node (lf 117108525670547) (lf 112160387203096) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 6125057697579801018376) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 9445777892120896274470) (lf 121510599237829) (lf 121510599237829)) (lf 1941713)) (node (node (lf 101715094446217) (lf 95668115193886) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 9445705820233207054348) (lf 1564851) (lf 1564851)) (lf 119311307448473) (lf 2105597))) (node (node (node (lf 11074183301) (lf 3211577) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 105564793733166) (lf 101716168335525) (lf 101716168335525)) (node (lf 117661167575174) (lf 8560027923010472411158) (lf 117661167575174) (lf 117661167575174)) (lf 1925351)) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953428137) (lf 1736788) (lf 12953428137) (lf 12953428137)) (node (lf 114912724082885) (lf 135254426697816) (lf 114912724082885) (lf 114912724082885)) (lf 15906726059)) (node (node (lf 7822230220957683957892) (lf 86871887822876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 7305793433487435923464) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 7969930297422576746566) (lf 48934106587159) (lf 48934106587159)) (lf 68727329415221)) (node (node (lf 10478164980977407000588) (lf 1294366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 127552879132686) (lf 8389107741) (lf 8389107741)) (lf 1810643) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 109963242962996) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 127554355527716) (lf 57729796874309) (lf 57729796874309)) (lf 16443580645)) (node (node (lf 95667109314694) (lf 3383707) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538930286629) (lf 11006148635) (lf 33538930286629) (lf 33538930286629)) (node (lf 8707854107422429315212) (lf 7231952429390097743908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941)) (node (node (lf 118209782161559) (lf 100066027552796) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542185) (lf 6789041407241773760524) (lf 35737953542185) (lf 35737953542185)) (lf 135804250415255) (lf 1135041811574325428)) (node (node (lf 122606218043535) (lf 100066832859176) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228243487) (lf 7674674275065304383502) (lf 4228243487) (lf 4228243487)) (lf 6241755165) (lf 3277077))) (node (node (node (lf 4899282953) (lf 3539285) (lf 4899282953) (lf 4899282953)) (node (lf 11068532865973856059404) (lf 1490998) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 107764488110136) (lf 128107668906183) (lf 128107668906183)) (lf 7449927751)) (node (node (lf 12013723795) (lf 92369177608216) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 9002641686692668473352) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 9003056033251550101540) (lf 14430150867) (lf 14430150867)) (lf 16040943791)) (node (node (lf 31337759301641) (lf 138548935098396) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 134149814779916) (lf 864792845495992472) (lf 864792845495992472)) (lf 53332287332377) (lf 1153060609204256988)) (node (node (lf 810742502202318980) (lf 116559507521576) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1441222253865304120) (lf 127553281785876) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1843423) (lf 3408159))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 95669054717996) (lf 1368103) (lf 1368103)) (node (lf 11953868503918762827780) (lf 7231862348601457147924) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1843297)) (node (node (lf 110512261111943) (lf 3277145) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992677) (lf 112163071557696) (lf 12684992677) (lf 12684992677)) (node (lf 114912455598217) (lf 129754720993336) (lf 114912455598217) (lf 114912455598217)) (lf 16040927463)) (node (node (lf 29139004497941) (lf 9297933715856727310360) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 8559928836122088685576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 7674674288259443916838) (lf 1744981) (lf 1744981)) (lf 1958125)) (node (node (lf 48932092846101) (lf 138548935098396) (lf 48932092846101) (lf 48932092846101)) (node (lf 499763) (lf 9445471633052583362572) (lf 499763) (lf 499763)) (lf 12691760790363645214744) (lf 17249001711))) (node (node (node (lf 4630618117) (lf 3408175) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 9298077842039919706156) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276696404100) (lf 91269531746326) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1153045214564942032)) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 12819226791) (lf 117661166649416) (lf 12819226791) (lf 12819226791)) (node (lf 128656552321162) (lf 140750776959046) (lf 128656552321162) (lf 128656552321162)) (lf 1621353596925313064)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 9002749773083725561864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 8707800052675719594040) (lf 134704738771093) (lf 134704738771093)) (lf 1153052362330144976)) (node (node (lf 972861642219094152) (lf 7084369466302363254814) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855787295240175770) (lf 6051207674188580175886) (lf 855787295240175770) (lf 855787295240175770)) (lf 977398781112287384) (lf 17248821441))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 116559910174766) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 7674737329858134196246) (lf 44535120453701) (lf 44535120453701)) (lf 7315726437)) (node (node (lf 918820095354028164) (lf 3252619) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3691421747) (lf 2064508) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 135255903092846) (lf 121510062301381) (lf 121510062301381)) (lf 59930162339885)) (node (node (lf 47832447000599) (lf 6420241642551826022428) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7969885227341442498568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 8560262142076933308496) (lf 65426780905495) (lf 65426780905495)) (lf 139104664576213)) (node (node (lf 846763051944411276) (lf 123155906297886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 140747018862606) (lf 12685058205) (lf 12685058205)) (lf 1728715) (lf 3490055))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 11611234443) (lf 116560312827956) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 140748495257636) (lf 57730333810761) (lf 57730333810761)) (lf 15906676901)) (node (node (lf 5435940873) (lf 7895909108658213191704) (lf 5435940873) (lf 5435940873)) (node (lf 64324987297813) (lf 13154607172) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 9002839860469435924516) (lf 6510223437) (lf 6510223437)) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 105563585773596) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710483300376) (lf 7231790286609372577804) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 9076798002144061571222) (lf 16577781943)) (node (node (lf 1351717) (lf 7822320299542938452008) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7969885230639977381902) (lf 12819292319) (lf 12819292319)) (lf 15101304989) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 10847144912192706764806) (lf 98967589650476) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 117111747322053) (lf 9076536755975767752724) (lf 117111747322053) (lf 117111747322053)) (lf 12987084341976450695256)) (node (node (lf 756688309476966532) (lf 3539291) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218125) (lf 1572928) (lf 15906218125) (lf 15906218125)) (node (lf 128107668971721) (lf 114362363281476) (lf 128107668971721) (lf 128107668971721)) (lf 16577847527)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 107761266884616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 9445561719338782097446) (lf 64327135043605) (lf 64327135043605)) (lf 17248936145)) (node (node (lf 10330573028832560971784) (lf 9297915704756752678942) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 516139) (lf 8707691942095406694412) (lf 516139) (lf 516139)) (lf 119311441764553) (lf 140753999085758))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 9298113870836938735660) (lf 57728185999399) (lf 57728185999399)) (node (lf 1468220762355195910) (lf 135249997512726) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 876645)) (node (node (lf 1946263563) (lf 3342697) (lf 1946263563) (lf 1946263563)) (node (lf 131403384971407) (lf 1671244) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 134154378182736) (lf 59928820162629) (lf 59928820162629)) (lf 15638012073)) (node (node (lf 117108525670533) (lf 6346391615862070296604) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091751) (lf 8560036922513145774088) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 9445777902016500924472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16577896691)) (node (node (lf 972878684850651272) (lf 105563719991326) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 90169483231246) (lf 4362575901) (lf 4362575901)) (lf 761931) (lf 17248821441))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 15637749925) (lf 116559910174766) (lf 15637749925) (lf 15637749925)) (node (lf 48933703852103) (lf 9445705825730765193238) (lf 48933703852103) (lf 48933703852103)) (lf 7852630117)) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 138553498501216) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 6789149506826970382372) (lf 130306960629957) (lf 130306960629957)) (lf 13429720636300764741676)) (node (node (lf 87421443301523) (lf 94568469331996) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 8781587002582412951560) (lf 1515577) (lf 1515577)) (lf 119311441748167) (lf 139104664461493)) (node (node (lf 8117414155484147122316) (lf 94569274638376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 7305649321597894688782) (lf 16980091037) (lf 16980091037)) (lf 6510321749) (lf 3326217))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 1053937981860438154) (lf 123157382692916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614661) (lf 114360350015526) (lf 114912455614661) (lf 114912455614661)) (lf 9003074085041038983332)) (node (node (lf 149538950201352) (lf 6346391613663047041048) (lf 149538950201352) (lf 149538950201352)) (node (lf 101716973740197) (lf 15570526312) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 8560172045895129923620) (lf 14027432137) (lf 14027432137)) (lf 1648378493627318318)) (node (node (lf 7896026202252887867526) (lf 9298059818845317169180) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719513) (lf 101164465455116) (lf 106115288719513) (lf 106115288719513)) (lf 1777753) (lf 1007731)) (node (node (lf 10773348927599370608644) (lf 7822338313941447966760) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564831) (lf 6051207677487115059220) (lf 1564831) (lf 1564831)) (lf 16980353229) (lf 3375389)))) (node (node (node (node (lf 80273610948740) (lf 3260711) (lf 80273610948740) (lf 80273610948740)) (node (lf 100616656707719) (lf 105564659515436) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111478853765) (lf 7674674278363839266836) (lf 117111478853765) (lf 117111478853765)) (lf 123710025179345)) (node (node (lf 900812294652502150) (lf 3440993) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637770711055) (lf 117660629778496) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 134153572876356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781927)) (node (node (lf 99516071190675) (lf 7822284261949826400280) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 127552476479496) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771155) (lf 8560262118987189125158) (lf 134704738771155) (lf 134704738771155)) (lf 1941737)) (node (node (lf 101715094462601) (lf 94568603549726) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 9002947933666353479692) (lf 1548467) (lf 1548467)) (lf 119311441666201) (lf 2105473))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 98967723868206) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 7231862349700968775702) (lf 127008023060679) (lf 127008023060679)) (lf 1892581)) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433773) (lf 117661435084876) (lf 1433773) (lf 1433773)) (node (lf 59928551661581) (lf 129756868477016) (lf 59928551661581) (lf 59928551661581)) (lf 7315742763)) (node (node (lf 7822122132367603810436) (lf 7526983236581629083676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 7674674271766769500168) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 7969930296323065118788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880243)) (node (node (lf 1302683) (lf 7822338308443889827870) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 108861181181966) (lf 8389107765) (lf 8389107765)) (lf 680011) (lf 3219847))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 12416524425) (lf 100067638165556) (lf 12416524425) (lf 12416524425)) (node (lf 48933166964745) (lf 108862657576996) (lf 48933166964745) (lf 48933166964745)) (lf 7852564517)) (node (node (lf 96217938911367) (lf 3473789) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638579237) (lf 9530466318) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117504253868195217548) (lf 8707610890496253411364) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726093)) (node (node (lf 118208171548823) (lf 95667980976156) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558569) (lf 9003056017858387312648) (lf 35737953558569) (lf 35737953558569)) (lf 122610110881943) (lf 1135041812513980596)) (node (node (lf 10551960982613777399830) (lf 98967321215016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9076536752677232869390) (lf 4362592287) (lf 4362592287)) (lf 8389369941) (lf 3490065))) (node (node (node (lf 4899020807) (lf 3244369) (lf 4899020807) (lf 4899020807)) (node (lf 59926403915789) (lf 112162400469046) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 130853024677926) (lf 119311039013063) (lf 119311039013063)) (lf 7047274567)) (node (node (lf 10134659219) (lf 9297870665461944008728) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 747687706351681572) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 8560262117887677497380) (lf 1728595) (lf 1728595)) (lf 1958119)) (node (node (lf 13745439023113) (lf 112160655638556) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973658265) (lf 118756651761676) (lf 101716973658265) (lf 101716973658265)) (lf 53332287348761) (lf 114852675792889672121417788)) (node (node (lf 99517413499013) (lf 1376296) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 108861583835156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 6510338079) (lf 3490077)))) (node (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583082487942) (lf 112161729380396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125907840311429) (lf 7969885233938512265236) (lf 125907840311429) (lf 125907840311429)) (lf 141302345441489)) (node (node (lf 5033287691) (lf 3539297) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594852390) (lf 117661166649416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443753096) (lf 118760544075846) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1621353597059760168)) (node (node (lf 117110136283283) (lf 7896125281440327368728) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 6789140484234552836104) (lf 34638307581975) (lf 34638307581975)) (node (lf 134705007239381) (lf 7674728341350577111096) (lf 134705007239381) (lf 134705007239381)) (lf 17248886993)) (node (node (lf 119307280490633) (lf 7527082316872943042590) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 9003056020057410568204) (lf 1564843) (lf 1564843)) (lf 123709622395033) (lf 17249050849))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (node (lf 126457260597382) (lf 9076536757075279380502) (lf 126457260597382) (lf 126457260597382)) (lf 1990887)) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417385) (lf 138552693194836) (lf 1417385) (lf 1417385)) (node (lf 114912724082829) (lf 140751984918616) (lf 114912724082829) (lf 114912724082829)) (lf 16040943819)) (node (node (lf 7822230220957885309060) (lf 9297870667660967264284) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802505322663) (lf 7674728314962298044424) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 8560226107782356140102) (lf 52232775720983) (lf 52232775720983)) (lf 64329148440629)) (node (node (lf 10478164998020038606868) (lf 138549069316126) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 129751902421006) (lf 12953559221) (lf 12953559221)) (lf 1810635) (lf 3449251))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 129753378816036) (lf 44535120437257) (lf 44535120437257)) (lf 15638241477)) (node (node (lf 95668115988618) (lf 3277185) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339638464533) (lf 11007123492) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 7305739405685070168100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676909)) (node (node (lf 100615985488019) (lf 7822239228152575868956) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 7674485122781442850828) (lf 35737953542169) (lf 35737953542169)) (lf 118211661586583) (lf 2023543)) (node (node (lf 855771350710796430) (lf 7379562412976084877352) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575607) (lf 8560117990604973473806) (lf 12953575607) (lf 12953575607)) (lf 8389369885) (lf 3162391))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234469) (lf 116560447045686) (lf 11611234469) (lf 11611234469)) (node (lf 119310502125705) (lf 108863999754296) (lf 119310502125705) (lf 119310502125705)) (lf 7449927719)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 78074452492296) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309199059) (lf 9076843009546522525732) (lf 16309199059) (lf 16309199059)) (lf 16040911023)) (node (node (lf 48929945346057) (lf 116558702215196) (lf 48929945346057) (lf 48929945346057)) (node (lf 833265998702641304) (lf 135249326424076) (lf 833265998702641304) (lf 833265998702641304)) (lf 48933972287513) (lf 1153060609204256956)) (node (node (lf 1026919682631073957) (lf 8265105207707556298792) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17248559289) (lf 134150351650836) (lf 17248559289) (lf 17248559289)) (lf 15101321375) (lf 3440927))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3195173) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 30239724216359) (lf 7895990184446622285868) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755716) (lf 7969732111551181389844) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 70925010280529)) (node (node (lf 92919001325701) (lf 3293529) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611185293) (lf 112163071557696) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906181) (lf 135252279214136) (lf 128107668906181) (lf 128107668906181)) (lf 16577798375)) (node (node (lf 46731190542357) (lf 95667712540696) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 90169080578056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610181) (lf 7969822193439333613606) (lf 64327403610181) (lf 64327403610181)) (lf 17248936169)) (node (node (lf 48932092846089) (lf 7379454321087469649950) (lf 48932092846089) (lf 48932092846089)) (node (lf 499755) (lf 7674593209172499939340) (lf 499755) (lf 499755)) (lf 12691792317210438467608) (lf 17249001663))) (node (node (node (lf 2483200005) (lf 3440943) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 116559775957036) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276964839556) (lf 101165136543766) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1153045214564909264)) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 138551887888456) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 118761215164496) (lf 1679437) (lf 1679437)) (lf 15638257865)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 9445471630853560107016) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 9002947957855609290808) (lf 121510330671253) (lf 121510330671253)) (lf 1990771)) (node (node (lf 972878684850667668) (lf 100066161770526) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 6789077437138304417806) (lf 1548349) (lf 1548349)) (lf 1008925627905540248) (lf 17249050849))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 117659421818926) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 7969885235038023893014) (lf 48933166964805) (lf 48933166964805)) (lf 7852597349)) (node (node (lf 918828891447050372) (lf 3449251) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7717953587) (lf 117661971955796) (lf 7717953587) (lf 7717953587)) (node (lf 130306155323589) (lf 140753461313646) (lf 130306155323589) (lf 130306155323589)) (lf 68726792233005)) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8560181037701221892104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 9076770976141740277840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576181)) (node (node (lf 990878240020267148) (lf 138549069316126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091061) (lf 6125057700878335901710) (lf 16980091061) (lf 16980091061)) (lf 1663131) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 101166210285606) (lf 48933703852041) (lf 48933703852041)) (lf 16443547845)) (node (node (lf 5435924489) (lf 85772107743256) (lf 5435924489) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 13288824902) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223433) (lf 9076626836764408348708) (lf 6510223433) (lf 6510223433)) (lf 139104127393965)) (node (node (lf 6715326495144419672198) (lf 9298023790048298139676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 82472767504396) (lf 106115288719541) (lf 106115288719541)) (lf 9076770979996205891734) (lf 16577650871)) (node (node (lf 29140078370853) (lf 7896107275837910876200) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564855) (lf 8560181040999756775438) (lf 1564855) (lf 1564855)) (lf 14832804045) (lf 3408153)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109417990) (lf 9297969755648862617644) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 7305658332095684329492) (lf 125907840344261) (lf 125907840344261)) (lf 12987084341976450695248)) (node (node (lf 900803497552822404) (lf 3318163) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 138551351017536) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 118760409858116) (lf 119311039013001) (lf 119311039013001)) (lf 16040911047)) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424645268) (lf 108860778528776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762089264516544363790356) (lf 7969885243834116915238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2105583)) (node (node (lf 84122774184073) (lf 6641602572536254922782) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 9445615748240659480588) (lf 417835) (lf 417835)) (lf 119311441764505) (lf 140753998954686))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468229558448218118) (lf 140747555733526) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 942183)) (node (node (lf 3020136461) (lf 3178861) (lf 3020136461) (lf 3020136461)) (node (lf 131403384938639) (lf 138552156323916) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 135253889826896) (lf 44535388872717) (lf 44535388872717)) (lf 1049465172316979368)) (node (node (lf 117110136348821) (lf 6715326497336932417564) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505339063) (lf 8707610875103090622472) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 7674737355146901635140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662547)) (node (node (lf 237595) (lf 7527172388865490616350) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 91268994875406) (lf 8389140541) (lf 8389140541)) (lf 1007709) (lf 3162371))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 123156980039726) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 91270471270436) (lf 57729796874311) (lf 57729796874311)) (lf 7315693637)) (node (node (lf 3154239499) (lf 3391869) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 10402988040) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 7305658340891777351716) (lf 121509793800333) (lf 121509793800333)) (lf 13429788191944845393964)) (node (node (lf 118207768879251) (lf 9297933718055750565916) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 8560262102494514708488) (lf 35737953558581) (lf 35737953558581)) (lf 135804250415315) (lf 139104664330421)) (node (node (lf 1302559) (lf 7527055300772736909352) (lf 1302559) (lf 1302559)) (node (lf 9298023808193998979228) (lf 7969732108252646506510) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 6510321741) (lf 3375377))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 118758396592166) (lf 119310502125765) (lf 119310502125765)) (lf 1892455)) (node (node (lf 149538950184968) (lf 6715326495137909162008) (lf 149538950184968) (lf 149538950184968)) (node (lf 101716973740181) (lf 16509747227) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206733) (lf 9076680879959936892964) (lf 15101206733) (lf 15101206733)) (lf 1648378493627318318)) (node (node (lf 7896026205551489900678) (lf 112160655638556) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107875993) (lf 107761535320076) (lf 101717107875993) (lf 101717107875993)) (lf 53332287348821) (lf 2072701)) (node (node (lf 99517413531813) (lf 112161460944936) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 90169885884436) (lf 1581121) (lf 1581121)) (lf 14832738461) (lf 3391773)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 7969822183543728963604) (lf 125907571875973) (lf 125907571875973)) (lf 141302345490649)) (node (node (lf 900812294652502148) (lf 3473761) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61027123585063) (lf 123158187999296) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560226109437932765320) (lf 135253084520516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15503777959)) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 135249057988616) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 8707908129171172032550) (lf 119311307530389) (lf 119311307530389)) (lf 17248919761)) (node (node (lf 119307280507017) (lf 94568603549726) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548459) (lf 9445669791436188024844) (lf 1548459) (lf 1548459)) (lf 123709622493385) (lf 70926889394241))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 100067235512366) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 7305649325995941199894) (lf 118210990497927) (lf 118210990497927)) (lf 1925349)) (node (node (lf 95118293049483) (lf 3211631) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433769) (lf 123158993305676) (lf 1433769) (lf 1433769)) (node (lf 100344237589254090412032012) (lf 130856380121176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040960235)) (node (node (lf 7822230220957885309074) (lf 86871887822876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418983) (lf 8560117987306438590472) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 8560226106682844512324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1108019665060905138)) (node (node (lf 1269907) (lf 112160789856286) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 114358739402766) (lf 4094009373) (lf 4094009373)) (lf 104576584825608356753915930) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 15637881001) (lf 7822284277342989189172) (lf 15637881001) (lf 15637881001)) (node (lf 57729259986953) (lf 114360215797796) (lf 57729259986953) (lf 57729259986953)) (lf 6778560549)) (node (node (lf 783713206178758790) (lf 3506557) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 747675606019432462) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 9002758795676143108132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127639757)) (node (node (lf 100615582834823) (lf 7527082315773431414812) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 9445777875628221857800) (lf 35737953558553) (lf 35737953558553)) (lf 135804250415303) (lf 1135041812513849524)) (node (node (lf 10551960982613777399822) (lf 7379517376979811090472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 6789149494732342476814) (lf 4228309039) (lf 4228309039)) (lf 6241820701) (lf 3522833))) (node (node (node (lf 2751668233) (lf 3391829) (lf 2751668233) (lf 2751668233)) (node (lf 11068316684945203691532) (lf 112162400469046) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035271) (lf 135251071254566) (lf 128107132035271) (lf 128107132035271)) (lf 7047274535)) (node (node (lf 12013707411) (lf 6715371531134182948888) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 76974940848136) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 9076770951952484466724) (lf 5839167571) (lf 5839167571)) (lf 16040911023)) (node (node (lf 31337759301653) (lf 9298077833243826683932) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288604825) (lf 127552744914956) (lf 106115288604825) (lf 106115288604825)) (lf 48934106505241) (lf 114852565098911132447113276)) (node (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441222253865320508) (lf 114359142055956) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 6376054815) (lf 3522845)))) (node (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981128999046) (lf 7822338316140471222316) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276964864197) (lf 9002947938064399990804) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9445746397716005191888)) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 1638472) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1486246156249423882) (lf 127556637229126) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 13282128667113555558440)) (node (node (lf 86321931657349) (lf 112160387203096) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 7969732104954111623176) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237781) (lf 8707746009480191049784) (lf 121510599237781) (lf 121510599237781)) (lf 2105577)) (node (node (lf 119309428007061) (lf 98966650126366) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466539) (lf 81373390077966) (lf 1466539) (lf 1466539)) (lf 1008925627905638600) (lf 17249050817))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 12416524455) (lf 112161863598126) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 6789149499130388987926) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1990891)) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 1581229) (lf 1753174) (lf 1581229) (lf 1581229)) (node (lf 130305886871749) (lf 135255500439656) (lf 130305886871749) (lf 130305886871749)) (lf 1071986469458493610)) (node (node (lf 1237015) (lf 7379454319987958022172) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7969876220142187741192) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 9076734941847163109446) (lf 65426915254343) (lf 65426915254343)) (lf 68727329300533)) (node (node (lf 10478164998020038606860) (lf 116558836432926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559197) (lf 130851414065166) (lf 12953559197) (lf 12953559197)) (lf 1827027) (lf 3482023))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 130852890460196) (lf 57730333745221) (lf 57730333745221)) (lf 15638241445)) (node (node (lf 95668115988614) (lf 6346382606463792283672) (lf 95668115988614) (lf 95668115988614)) (node (lf 64325255864357) (lf 11006861348) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 7969822192339821985828) (lf 1712209) (lf 1712209)) (lf 16980484301)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638497305) (lf 8707502790911056789516) (lf 31339638497305) (lf 31339638497305)) (lf 135804116066455) (lf 16577880279)) (node (node (lf 999903581552459926) (lf 105564391079976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 7305793436785970806798) (lf 12953575583) (lf 12953575583)) (lf 15101305045) (lf 3211543))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234445) (lf 123157516910646) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 114361557975096) (lf 128106595147913) (lf 128106595147913)) (lf 7986798663)) (node (node (lf 7748434236364146507923) (lf 7527046284777389129752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 6051171642093026263048) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916691) (lf 9003074047650059616292) (lf 14295916691) (lf 14295916691)) (lf 16040960233)) (node (node (lf 48932092846103) (lf 9298113862040845713436) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495894168) (lf 140746884644876) (lf 864792845495894168) (lf 864792845495894168)) (lf 53332287234073) (lf 1153060609204125884)) (node (node (lf 1026915284316102788) (lf 123156577386536) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1153027620231151800) (lf 135249863294996) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1827031) (lf 3473695))))) (node (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 56628003266567) (lf 95669054717996) (lf 56628003266567) (lf 56628003266567)) (node (lf 11953940565910847266820) (lf 8560027921910960783380) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 106390194929471084095537232)) (node (node (lf 110511187370117) (lf 3342681) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 140749837434936) (lf 119310502109321) (lf 119310502109321)) (lf 15638257863)) (node (node (lf 46732801155093) (lf 95667712540696) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 91268592222216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 8560118003799113007142) (lf 48933972254741) (lf 48933972254741)) (lf 16040927441)) (node (node (lf 10330573028832560988180) (lf 92369580261406) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1007677) (lf 7231952416195958210572) (lf 1007677) (lf 1007677)) (lf 12691792317210304249880) (lf 17248936159))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 1409068) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 108861718052886) (lf 1630279) (lf 1630279)) (lf 1153045214430691536)) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 116561923440716) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 127557308317776) (lf 44535388921925) (lf 44535388921925)) (lf 15638241481)) (node (node (lf 117110136316053) (lf 138548666662936) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957911) (lf 6789149491433807593480) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206549) (lf 8560262128882793775160) (lf 134705007206549) (lf 134705007206549)) (lf 7852679219)) (node (node (lf 7969822186296669536392) (lf 100066161770526) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 8559964868217642598414) (lf 4362575925) (lf 4362575925)) (lf 778333) (lf 17249050817))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 12416524453) (lf 1425454) (lf 12416524453) (lf 12416524453)) (node (lf 57729259987013) (lf 7969930271034297679894) (lf 57729259987013) (lf 57729259987013)) (lf 7047258181)) (node (node (lf 918828892453707914) (lf 3187075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282405043) (lf 123159530176596) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 135256305746036) (lf 114912724033677) (lf 114912724033677)) (lf 13429788191944845590604)) (node (node (lf 84023517546404981246148614) (lf 7822194192156302082076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7969930263337716285448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 8781695128555888640080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 134706483601589)) (node (node (lf 990895282651873428) (lf 7379472340983537303592) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 6789140487533087719438) (lf 12684992669) (lf 12684992669)) (lf 999920077649821850) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 1474612) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 107763280150566) (lf 57729796874249) (lf 57729796874249)) (lf 16443547813)) (node (node (lf 149534520999944) (lf 9297861658262689251352) (lf 149534520999944) (lf 149534520999944)) (node (lf 93091568025198314593337380) (lf 13959913552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513262256791060552) (lf 9445561718239270469668) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 9298226494919463764140)) (node (node (lf 7895918115861830975622) (lf 7527172387765978988572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107974313) (lf 6789077436038792790028) (lf 101717107974313) (lf 101717107974313)) (lf 9076798002144061472918) (lf 1112522164304265398)) (node (node (lf 10773348923201055662084) (lf 109962437656616) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12819226783) (lf 8560262105793049591822) (lf 12819226783) (lf 12819226783)) (lf 16980353237) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 100067101294636) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 7231952420594004721684) (lf 112713432342661) (lf 112713432342661)) (lf 12987084341976450662480)) (node (node (lf 900812293645844612) (lf 3375457) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709974640019669132) (lf 116561118134336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 127556503011396) (lf 128107132035209) (lf 128107132035209)) (lf 16040911015)) (node (node (lf 83418980840614172431630340) (lf 7379517368183718068248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 114358336749576) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 8560181054193896308774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1958097)) (node (node (lf 101715094462613) (lf 7084324430306089467934) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 7969885229540465754124) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 123709622509769) (lf 140753462083774))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 123156845821996) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504451858438) (lf 6125057705276382412822) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 942187)) (node (node (lf 5167620109) (lf 3195245) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959233624260750) (lf 116561923440716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59929625501773) (lf 140751448047696) (lf 59929625501773) (lf 59929625501773)) (lf 1925227)) (node (node (lf 117110136283269) (lf 7084261378811794538524) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 9002758780282980319240) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 7969885260326791331908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662515)) (node (node (lf 253979) (lf 109961766567966) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 101164599672846) (lf 4094074925) (lf 4094074925)) (lf 778323) (lf 3187075))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 138550143057966) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 101166076067876) (lf 44535120453641) (lf 44535120453641)) (lf 7315693605)) (node (node (lf 3154370575) (lf 3416479) (lf 3154370575) (lf 3154370575)) (node (lf 1089971177462849682) (lf 10403020812) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130305886822541) (lf 7969741127546529169444) (lf 130305886822541) (lf 130305886822541)) (lf 13429788191944442740780)) (node (node (lf 87421443301511) (lf 7379481341585722294300) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813353) (lf 9445705818034183798792) (lf 31339772813353) (lf 31339772813353)) (lf 119311441748119) (lf 134705544077493)) (node (node (lf 10551816850382935736334) (lf 95668786282536) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 8560027918612425900046) (lf 4362592311) (lf 4362592311)) (lf 8389402717) (lf 3408145))) (node (node (node (lf 1677795335) (lf 3440973) (lf 1677795335) (lf 1677795335)) (node (lf 59926403964965) (lf 105565330604086) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147973) (lf 127554489745446) (lf 128106595147973) (lf 128106595147973)) (lf 7449944167)) (node (node (lf 1204243) (lf 86871619387416) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 16510050422) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 7969885242734605287460) (lf 15101206729) (lf 15101206729)) (lf 1958123)) (node (node (lf 7896026205551422750854) (lf 7822338307344378200092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 108861046964236) (lf 106115288703145) (lf 106115288703145)) (lf 48934106603545) (lf 70926889558125)) (node (node (lf 99517145063557) (lf 117659019165736) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 101165002326036) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16980353181) (lf 3440925)))) (node (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 819750800968704134) (lf 9298023798844391161900) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377247941) (lf 8560117993903508357140) (lf 125908377247941) (lf 125908377247941)) (lf 123709890961617)) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 138551351017536) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 140750642741316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1908841)) (node (node (lf 99516339626131) (lf 109961363914776) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 140746616209416) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 9003056034351061729318) (lf 117112149942421) (lf 117112149942421)) (lf 2105581)) (node (node (lf 119309428007063) (lf 95668115193886) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548443) (lf 9002983962463372509196) (lf 1548443) (lf 1548443)) (lf 123709622493337) (lf 211114890362944))) (node (node (node (lf 13221601413) (lf 3178809) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 105564793733166) (lf 11342766245) (lf 11342766245)) (node (lf 126458200129735) (lf 7969732112650693017622) (lf 126458200129735) (lf 126458200129735)) (lf 1990885)) (node (node (lf 112710479093899) (lf 3244399) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581231) (lf 138552156323916) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 134154915053656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726091)) (node (node (lf 7822230218758660702340) (lf 7822131141761518780444) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418967) (lf 9445561702846107680776) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 8560262135479863541828) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 1269899) (lf 117658348077086) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 118756785979406) (lf 8389107757) (lf 8389107757)) (lf 1827037) (lf 3326211))) (node (node (node (lf 79187223900077411688054791) (lf 3227973) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15637749897) (lf 105565196386356) (lf 15637749897) (lf 15637749897)) (node (lf 48933703852101) (lf 118758262374436) (lf 48933703852101) (lf 48933703852101)) (lf 15906709733)) (node (node (lf 86871016292486) (lf 3539325) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987412501) (lf 10403102742) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132620) (lf 9445480653445977653284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980484325)) (node (node (lf 118207768879239) (lf 98966515908636) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772715033) (lf 78074720927756) (lf 31339772715033) (lf 31339772715033)) (lf 119311441649815) (lf 1103514964915290292)) (node (node (lf 105014031999119) (lf 7896026211044618059816) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 8560036925811680657422) (lf 4228309023) (lf 4228309023)) (lf 8389369933) (lf 3195157))) (node (node (node (lf 4899151881) (lf 3424597) (lf 4899151881) (lf 4899151881)) (node (lf 11068532865973856059428) (lf 116560447045686) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614601) (lf 140748629475366) (lf 114912455614601) (lf 114912455614601)) (lf 7986864231)) (node (node (lf 14161191059) (lf 7379454317788934766616) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 6789032397843495747592) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718215763) (lf 8707908128071660404772) (lf 7718215763) (lf 7718215763)) (lf 1958063)) (node (node (lf 48929945346069) (lf 1277980) (lf 48929945346069) (lf 48929945346069)) (node (lf 864792845495992488) (lf 129751768203276) (lf 864792845495992488) (lf 864792845495992488)) (lf 53332287332425) (lf 141304224719085)) (node (node (lf 125906229436549) (lf 7896161319033439420456) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441222253865320504) (lf 118757188632596) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 15101321431) (lf 3359007)))) (node (node (node (node (lf 1409392645) (lf 3506477) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 7896125292435443646508) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 954875284611965060) (lf 9445705824631253565460) (lf 954875284611965060) (lf 954875284611965060)) (lf 1013431976714764496)) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 129755660517446) (lf 15772262603) (lf 15772262603)) (lf 13282128667113555558440)) (node (node (lf 99516339658901) (lf 1245208) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 8560027915313891016712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771141) (lf 8560181064089500958776) (lf 134704738771141) (lf 134704738771141)) (lf 1908945)) (node (node (lf 119309428007049) (lf 98966650126366) (lf 119309428007049) (lf 119309428007049)) (node (lf 1466523) (lf 6051198666989325418510) (lf 1466523) (lf 1466523)) (lf 8265118743802991411352) (lf 2105569))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766217) (lf 112161863598126) (lf 11342766217) (lf 11342766217)) (node (lf 126458200121478) (lf 7674674279463350894614) (lf 126458200121478) (lf 126458200121478)) (lf 133056612319460)) (node (node (lf 112711552966797) (lf 3195253) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581225) (lf 1835104) (lf 1581225) (lf 1581225)) (node (lf 112713566560397) (lf 140753058660456) (lf 112713566560397) (lf 112713566560397)) (lf 1941613)) (node (node (lf 30238650343447) (lf 92369446043676) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 8560172030501967134728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 8560262136579375169606) (lf 48934106488855) (lf 48934106488855)) (lf 68727329169461)) (node (node (lf 85837127663780156267462668) (lf 9298113863140357341214) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 134149948997646) (lf 16980123837) (lf 16980123837)) (lf 1827019) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 7181033515) (lf 7822338320538517733428) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 134151425392676) (lf 48933166948361) (lf 48933166948361)) (lf 16443613413)) (node (node (lf 1006739465) (lf 7084252369413516525592) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864341) (lf 11141341222) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395977) (lf 8560118002699601379364) (lf 53331750395977) (lf 53331750395977)) (lf 16980484269)) (node (node (lf 100615985488007) (lf 105563585773596) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953443865) (lf 81373255860236) (lf 35737953443865) (lf 35737953443865)) (lf 9076798002144061571270) (lf 16577880247)) (node (node (lf 999903581552459918) (lf 7527172394363048755240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581247) (lf 7969876223440722624526) (lf 1581247) (lf 1581247)) (lf 15101305037) (lf 3277079))) (node (node (node (lf 92919001325703) (lf 3178841) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013061) (lf 118759604551736) (lf 119311039013061) (lf 119311039013061)) (lf 7986798631)) (node (node (lf 1220629) (lf 7895981166252251250712) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 6124958618387998687240) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 7231952430489609371686) (lf 14430134419) (lf 14430134419)) (lf 17248936173)) (node (node (lf 31337759285257) (lf 117658213859356) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845361676440) (lf 7969732107153134878732) (lf 864792845361676440) (lf 864792845361676440)) (lf 12691792317210438565960) (lf 1153060608667254972)) (node (node (lf 1026919682362613892) (lf 138549740404776) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 140747421515796) (lf 46734412161093) (lf 46734412161093)) (lf 14967038111) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p24919 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36b60d783d7027e074a6cfc3d11bed365e3a487430c7d32ae1db86c50ee531ce1d685cf0be231c63068c6b87ea2fd644b8899109907760d981dc95cf17e43d18adf87be1e3a56bc5f5035e05040e8890f8a8a1eec3fd47e7835a182c28481ba849b17ac3bf413b8efa1dfc395865f0c7d04d609a800b02750256017866705f209340ff4093812a001c04947b380b6024a3d8c03b083d035e008800f0bfe035a3d7c0050f661ec233bc6bb09450ce605084bb018901ce034807281bb23143f340738aba370a038c3e90f2101be32d841c808301140238049008601cc03880e500de32645d98c2718d2010415286770cda1a4c34787af042e0ce406e480d8c92079a06ec0dd03b21e423d7c0411c0a327400082371bad19de0208e05193a000410d821f046e0cf46298ca10c9219c456f406f808a011c021804100de2b5c5d08c23054a1a5406e843f1b7e17fc1f181dc80df03940238043008201bc3d78bb518d619dc63847af80de01c403980470086010433b87af18e61a346cf843b08d6319a3d7c04118e21c3c5de46778cee2eb41548c728cef0a9c1528bbc80df039403880730152011c0218041000201bc5da8c6b15ce0a9434a8e051b7e086c653832f046e19bc63e8c550c92203434f8c8b11461ecc40281e903ce0b4416d82dd04e62fd46558ca901e600ec29481390cca379c6cb875880df01c40378073008e010c0208677121e1ebc7028c711771243e6ed8c6e8f5f1a541528bb908ea09046dd8dfe8cef19dc038806f00e6011c02180410f5e36b45d68d9f01ba319c235843902c6054c4874dad80821a546d68c719b7e1a5406e8163087d1ebe337807100e6011c02182911bda1c643d78c709bdb0a9434a80411b5b36b421d4dbb9bda08726d6c47308d62edc5d8880d1b7636b45d584b3173a08dc5dd8e0d8072382e1438e098cc607f2703c3e50f15381634482410435380e28885190b8d38062f284d69bff11d46fec687087937ee16383409bf300ec09b4df7875a0fd241ccddf107137d646388a09be7353c4b98df18162252a6f7c0f302d537b60ac88f6907722e441d4677808a011c0218041061e37b433b8ba118460a946df4ded861e03940388073008e01240218041000232645d98c69054a087c10b866d0d1208dc64e8dd798a6192456fc69f11461ecc40281e704e61c6464f467781ca01c40398047008601046f68c6b15be2eb433b80dd01b2076400480a51b3e319c235843b087218cc2ad84210986171a33bcded008e01040728c6b00862eb46ed8c6f00e201cc14882a918e6367c6eb846b08761c643488c710cee31d26cfc0411bb631bc6f7843f0d22367a6f7c0411bb631bc2ae8d9f98ea367c259871918e137b618780e5008601046df8ded054a2ed26f6c041061e36fc34a8047008637b46eb846b087537b618780410d2a08746df807100e6010c15382a5048208dc5de8bb9101a2eaa6f5c03d002537a627c85c69bcf198426584249bcb378c34f47d791921f5a459c8c71165378e6ef88a29bc319a401e84208cef19dc3d7c6430d621a7c45087af11661baa42dc88d10b522064408ddf919220126eec72b0ecd376e23a86870875376601c8301026d20363378647000236ec34f80b11156079c3dcc7b91019029e0db80a69b5b141c6d642a385460a7c1d14dad8002191c337869f1107366420348019172220a3fbcdad0fed1f06400860d0f82226a6e4cdc90fed367e3388d9e9baf2ec41528c669bab0a9412d4dd3843e1a3c34987909ba31a5421d4dcf8d2608726e6c0f302c935762f18d5c9b970f1c0e34dc991b2223a6e3c12b0232004a092c115024a004a0e3c5e9038d37162f2852c9b871a4421f4dc18d2a10fa6d5c1b11b5536fe34a821e9b7b13e42994dbb8cde367a6d4c1b11b511f6645c87d89163230c4584db98e561d426dbc8c910a936d634a821c9b67223c43dc8d910f536c63f688909037233c40d4daf919a22426d6c8d9119521f63cc8a968f771eec43e4da1836236826d5c5ed1b530ef40e44da790b622344054da58bd613626d1c58310aa23244404d5f8bda357a6d0c5ef1b2d367e00086471b3b10146cdc69f1b33215446488a29b2f0f2c0e44d95905a23144684d938fe623526c8c4a10b8d363e1e486e50f0135ee3b48d7a9b1b089c6304d7d879e35f23dec7bd0fa203a26c5c8490fdb233c3f647d39b060fc23dfc7bf0fa5077e06981de9057233c4154d8989ea15126c3c0ff0e6e14ba130c2c704c20f041d14d85835a176c0dd4d83919a21226c0c3c3023e0fda6bfc1c9038a0f0c09b4d7d85860c8a6bdc5db0ee135e609381aa9aef06cc0a881dc9aeb19942114d73918e203a06dc0db001a03726b8c3f1109f1f04427489d8f5e227431848279176209a410c8d9104135be07980129adb06cc0ef4d6b89f214ba6b4c1ef04b5233646788cc9acf06bc1e983f503aa35964238d6391b21fda3ffc8990ffd358631888a1118e22726afc1b1017e35761e381c89ab717cc4dc4d5987a2355e1d581ad07ea02b442681bd0fe71efc3f94d55835a02b40de8d5381d235463f688cf0f9d353e05680af1441071e0d88121038d0fe631e8639036607740a981510ecd0fde0d881c687030fe41c083f69a9b06b42e883ab0375352e0d785f307a6074a308c49f09a1183e30885a70c1d35261aa83cf07ed) (q (ReplayFast.packedGroup 6 0x236a3e1c8c310e51276463849c8f5b231c3d64729917a1ca22dac8890b691276435849c871f21041c747b5907e0e3a02bc7c300ad00163da80048f5b1eb400247b78f6e0012762c1b11d893c3e34684369d97013c7654e698b1239a2753c0551d4d38e63278e389c5301547144b63804a2d8a6fbc1b31bed384e1188e129abb06c46ae40fd836a03f20e1c1b1038507160d881c4839706c40e541e1836607820edc1b303b535ee1dc8d7a867b019c19e4ee18d223b82702c0631c0936ee1f28dba9b7f01ac6df4d8f8bd6363a77fc4c708413b8e1ce839b06811ece11f87b29d2f052c009488b847e023a421c45d1dfd1f5e33a8e21041514ee0798e968637228c3eb810e86330ec418c831b071e210c428888b0b06161c29d85390ba216d2737c05f087d204e0288ee3102639ba77bc45d1ded3c360138ef69d07017c6fac68d087519c63388e211d05203e339880f1bea392275ac6611d6909861f082609e170b4409b4f0980ba090c7564817908a205a35cc22b0d71217e2dc855e901f203c42f820b085e0c3c29b816a864b0c941d14f07847e022a782c25301153c0e0188487068d3c0602d816b0016022a77fc0271c22366477b4837845620da715c22b1c563886710869e9b9f022c00480d8867b0cf46e747af8f5e218277ec69304313bee10e821b064a0a8a729c5ed1ca539863488e609df3224443ac8cf10e93bde3238e849dd708f477548ab808e1a7c4558eee9deb362c1f74ef38d260cc46ee472d8e5a171c07d85009b830a9471b452580d6370228bc5250a2d3bc6322869e8d7319d475e427f8d7209fa751cecb052e3a8a10fc067067a087a777c019030201f2776c53f085d3bae1978db49dd3019421f4ee78c8a3922756c6931d5922ae45587ca9dcb215403e4ee381e205dc0a34ed583323b52739c0691ce5145628a85c69dc301a42ae843c9cdb01447364edf8bca14ba76ec6871db7017c21d4e6b8aee248a464c19f1cd522be46488ae916f230c45b4ed984ae023a76bc19b1dab00b40484ed38a3e168a752c65b1d493b463cf8ecf8bf2188a752c5211d4920f646c883d071d3b3607881770a0e009c0874ecb8cf210b20a4c0cf02913b2618a8ea69d8f066c016808c90ff217c463887f0b05221e343847d087514d60c680908a6314c42dc85348fc303c428381470b061f8442288869d8b17a40e24ec38056023a760c689048a3abe2448eae9d7f009c28380f1080e051c42987db918e1f6a75ec31504153ad601b8eb485430a841d142ed85ea0bb41d1432d8d621b2a194c329065a0a2275dc73307453ae607881469ce71a1c23c8e729c0b0a947024eb78522036233ec31d0cfa3a9c74ace9510cd3ad626784209d67133425f85c684ff0a8413f889f814609aa19dc18f06f50cd619a833b074518c6464889f0c613ac6343846f1d5f196c3564e2b8cfe38aa756c33104393aae00e84069bdf063c6f74e238fda1fe242ace2310a93aa600e85669d4b00ec7524ea78d02082a752c48508453a8e4338e9504113a860cf825301253a7e1f5860103b93a76454869e906f0c5416f88371cdd3a6e00386650a3e108a2a9c675062a39bc710855285130a2413e83a29d3336dc4304e9785f604da74ac88d10293a4e2df84d09d230a2c26780c48aa7190c34f454f8aa6153c2e34e8f8d3e38644504e8d8c7a1d422b3c6510a0a101a2b2c5650b7a159a6e8c06b1ba13a2e2c68e8989f2158a743c72b0cca18fa742c507080d3876332851f1c393a0e18e8e6e8cfb19f42a1842e9d0339240248e7f915239f603e87c9911a1f221a3c19500b602421a2c34507320d1a73dc02b1c6139e632c86ac9cef0c5c1158e75841638843504e738aae10f2738c00702cd39be33a8051041539b60788175062a082c0a3881390261f7e45c87de9cd709642488092861b019421d4309861a0e4c1844e698bba399e2fb861e9b6b01ac6da4e6582a617fc2b14e63824217a42974e618aaa10da506c3ad074e0ea45064e5f8b6e39761f2878c82db00ac045800d018905a60b6800f02d10d661ac8e549cb7396c72e8c59045e320272ec233046a313a72dcb13161208c45824e59806a07e272bc3d30be6379a72ac90d06be295a3acc0f302611d563ac86370ea9394e00880b71afd39462f084ef1c9f1e943114e4d8ed2175c0588cab0d8a09e4725c8d3103b22ec40e4e498ce61a7a723c25d0539391633482008a2f145c2e34e43813a0302720c72b0ea538fe39586650ea538f61f0833e9c7703cc0b348ab908a22aa71cc02104e6079a71bc09d01b138c604e80c482330464718421f8d26087a71ac0d904c6027414746278bba177c21246258c4e16dc3124e33871e21444214833918a20ca718c5e907ed07260d881c89c5f13ec39a48bf919222fa716c263002538ae18b820a9c531a042164e2780aa10ba460c8b91181389616383a2900b2014711c8c90f8d38866b988a09c3f217c46387c490ef231443b4e1d890e386e018842287e30f441f84b63804200a45b14e19918e217a70bc05b01193856323845908091cb639685c69c270b6c324802503d13846323845d0d3d20de1b0880f118e20da707c74d0ef937fe07981329bef054c2ff81e0819318041f5878e818f031c00480c89bdb138c0744d7787c635da6f3cc6b0c15375e2f2840b09a536ee2fe87650f19) (ReplayFast.packedGroup 6 0x3532350c503084a19843328c090a1233f2193c193064d1a363228698864f15ac18ecf1b157904360868c588293052410643198c861a62086c09905be11046298c4f1c5208ac7974099989a02645d540cd864e05aa04dc0510d71026616f847b063a315c02f8c550d1a026444b8f0481330b7c0c9819918b205c42208675009a308456e8ad917da009c428850701e2214c42c87ad1ae61f64400809b01320334766810d06320832346c2df08e2314233fc02b01150c7662c831d0456313a18ec2df08e2017c23d844118aa19fc18e88970d1a33cc6748b7f0cea366a346c05f112e314462c804d00be19d470888a3114236dc6b98e8104120a5c5c086718d1a10fa18ec2df08e2017c23d84410326066418e8cf319d230dc3388dc319e90c7602684411b861a846758cfb18722f4c603831d0fc11a8633a86a10c8e210c3eb8beb063a302a350cc3319da300c18e8541102519fe16f847b18ae0b7c220847108f6020c33f805f1b8622f4350834511b233646728cdf0ce3191c33848d99e2605f447a48bd80be22f472689f111f215cc4f748bd91b223e233fc2df00be020c6e1804d08e2110433f8ce519f633b433a8f2710863c4c0c68c0a8cff11c4220867f0d420d1418e854113ad19fe33f804d08e211ec220818d18020c5c6288f2718b1020e12b80828cfb1774296408398b222f4129822105be11040418bc5178e014433a86b9062a205443387d7088219143238bd1179238742388bcd1dda2f2a041c8bd05be313433e8c2f04a63364323867501060884220869f0ce222846728e191c52370c66d4c2f809608842208f2d0d7119f60258253044211042388487185e336c66e867d1c5222ec6778ce51c323384187868b114222246ee8ce2985f19d418a8e74917b2eac11082df088222f461c8c2f1e6a30d47148e1911423cde22086289e6b094c041844108e2370c3504f338ce610b470c88a11d913cc61f58ea38c0235b245ec8bd05be316411084411e623a8c6664e75809a39d2796cd731e593cc6110844118a638a4797ce191e5b228431448bd84a60b7c04180890442110423d8471117a332c66f8cd9009a191c79680f302d60c3c3eb4f2d99be19d460048bd84423164626804d1e5a33a432388bd00e633d2796c675009a31443238f27108622f4187816b01e601cc6054f278c8e1f5a786c30f02d523665f68c4f0306315a16fc2df012608fc46c4ebf823603f2740c0231d7d33c6328840694cb050c21748d985be024c78b8a6511b2094c1108c2118a631347938c4e97a733cc2a08cfa94cb0b7c5328092974700c45cfc65b0841299612b8e8094b319d43408cf08d471a1435642df8d463cb478b88d914ca3c34015888b17462f140b88bcb03362e7c0cf8bc71e5e2f3c12b8bc7062a2e7c0788bcb00a638a443287df028e150c5e986851cf20c245e882df14b13cbe340805304561ae441b8d7317a2228470e8ec917913cb63518f1714ca3c3401588d91e5a067c73b8c53009e30846278c4d062a38a43408869102e083414b870918b93cb60158f2d111701744454f2d833e314c6108c4f18b2313418a822b19dd3cae1de83f69e530f740ed46a39e2e299446c8c2118ae1a8c6294f27862a33ba78dcf1b18a53c9605080c2980333646008cdf10863372532cc5514ca3c5c628844318a539de122805d011d299678b8a65033639da532cf0d00563154792819f1c3a0c24740865b0846165c5f68c4f18be0b7c2728a649d03315478b8e809e4b3c5c73bce7718a93c8e2f681c49e43179478fc52d1e3b170c2694c3b8b7e187a54dc23f00ba35fa351c53f15351a8661c8c31186630ec6178647009a22f2314c6a30c521a8278dcc570a7e308278cc5291ae93c5e02f84389e2b017c6fe40a78942029a789c315062e30ea788c4ad08093c367828c5491b3315446c802b1e0b2eac0708b689df7366476448d980b6023c46c8efa91073b24323802711053bee1298c4e9dcf19cc2164ec98c8e1a72677ce291d2a3a9a46ccc5511b2016c76c48d980b610e446c834719de315c6298c591536278429e822b18c20cf46264ebf895a385246cc8d900b610e474048d991b208845d58c5918a63a8e0278673085a386445086a091b3016c7708cab175631646268c61009a2362740cc59089a314a73bcc570896314a726c0f31c7605ac1f18e2b8bf635b26cdc4ad0046191c6cd8e149aab178c0e24cef9aaa33bc2268cf29aff0a9c6bec68f043500163ec80049aab118c2258cf099571a5421e4c7382ee3afa3f3c5d10fcd1f860bb87e091b708f477d48d98cea39da467c4551d01231e3ca8c72918b06c46bf48c3876a355245ec6751c5522ee33c8ea2917319e437645538456154a44cc3b71c99225e0158f04911b0164782488988a23b9a33ec0550cf9221602a8ec886b30fb41ac487d8ed232aa439c7a110f906ee0d681ba839f06bc0e741d5835e07523bac7690ee906f60d681bc837f06b40df41b9835a06e2438c34d1af9074e0d781d283a306bc0e841df87ce077a3b8c7690ee11dce3b4877290a3117478647f590a21fd23eac8510fa9015e44c8056908b226444b47e991321fa23dbc8450f6d1f2e42287ca90db22344424867911a219a435c8bb10e11f4645d87d0905b231441647b5919e1ed2420c8cf10d916d646c85b4905f2364417483f9172))) (q (q (ReplayFast.packedGroup 6 0xff27c7c5fd15bd3e3608f81c29f171ea43bf4f8981ee3b3e39885009b9b0cbc0338dcc907b0eec1fe48198f463b3a13bc83d103209da414c66303f51ffe3ff88289f0f13b42ef8ed09ea317747a84f858cce198c3c04f8384ba09e23bac6c50bae1dd27c0c3cb0efd3dfe2eb887c9efb0f2c0e34f7b90ee143a10ac2151c793de61d9873f0ee11e961e487a49eef1984211421384260cfa7bacd830ee53dce2fc8f718f3618826cac3b31b2a1dc23d2c5e10f493dbe33284209edb1a3c10c4f6b89fa03f243cc7f510f11e963d28f5e9ed336842f7828b0efd0c160f683049ecf13e42b04321840a0c827b2c5f70b2218827b1cc3b09ad3d860938306906b209c41a4f5f8dbe1dfa7aec8d5108a181a7adc5fb1aed3d6634884369eaf040c0dd4d959b2a0ba27aac12d07ed144e28985c69ea7178c7954f518bee16243104f4f8d223b6a7a6c66703f53d2e25185c691a7234c43584b68fcb1fb43f24f49807207e26d4c5e31b513d1e03484389e8b0f6c1b583fc9bdb02c406781d51bda1f443fe4f43808e114c340807d1c3e10ba7a0c18d1c753cfe32e8f3d805e07f279dcf1508fa05640484f1588fa3c5279cccef05ba20e2189c3131e4d35be0308d6e9e6b1a041044f2f8a463762020c04100f93cb633a80470b0e082c16183d51e4f1ed4411829c9e3701946fa4f199dca159a77bc0191dde215477b4cf18a1633c228ac0630a293c4e3e488a91e2319d434f4f0d85a207a2785c6751c21133601b84cd08413c2600c845f1d093c1e01a81fc9d333a647144dc38cd2370a127c039049d1a8632a86a09e0b17fc6b64eff8e5e0b3a776c0330a52004c21280b702710986334803d04c13b3601c8667060207fa75ec037083d3ade00c817f119d3a76334803d08493a3e05086769cf7007403e4e758c7a18d43ab4e4d81e60bdc09b4e178aae11b46554e15848e0be40ff4dc3807a108a2a8c4b90986152e2a8854b0b8d1f663ec81e89afb1f2474e4c398cde30e2240c65b090233f26b5c03b1e3133f601b8efe849f093c32e8cfb85ee07fa677c2dd19dd33d632a840488eb1a1c23a4cef8ca607a2676c6551e2133ae24f86bc99d30b1c1a1483990720d823ecc7d9021d339633d820893ab0d1418a89d488eb11d418644798d0e11e43564ce199b2236c31981ff03fa0bac13d82a307460cac10b4cd985060bcc0fc4c638d2a086a62fc27b0745317602e809098b7065470b4c399d1e10b261bc059013a147261ac31513b130ce01382db03d130c6248802f04a20d1a617c0511d792f4e014844717a607a2610c8f51145302e2db8562981318cc0fe4c01824e35aa5f6c14d01f92f26128802f00ba2f225f5c65d03f92f4e6ef88a31c912f462de861e979b00a432a8e8505b621743dc81e8979719540f38da7080d2f26344865d04c3087410d81ff04c207f25c0c66903fd2dfe0188483011d2b7633481fc95b70a140fe4ad982ee21fe19a853f10fd1ebe0788097003e1eba52cc05b0326022a3d7c7af066927c601781f893df19d44ebce130c9237923dbc7b710d210c247cc05d1e0d23d66ef81e891b3017c44347d98fb2202245ec0310912023a432c11f10b30f0c2f683f6902700a4324869d114636dc6ef840503ce12941368e7a8f87192434f46a18052101c0f485031e15161e33a822d0411160e3da88310645136e023822d1ddd135626a85bb09b515fe6b9851d1d4e00447864403804e100a28ec68100aa35cc75b82088a2b0ab46be44e78a3a1452001c00317550cd60298eec864f14fc61842cd859a38ba16fc2690c7d020e74c8eca8007020c001804f05be110462b8491090e316462886730c8e10b418ece1911421a620e0c5290849020e001842705be15ac0e0808318aa08fc02e84411e0a35fc33f8c5d02e23b2c2c38bed031a0c720e0c1c105be31442448c58838315ac001804f18aa109c041805d05be110434b8673092610b401888651c322004450831903820c9c7848f050116316c63084cf02e2066429e86a10b050c9e339804f085a3864450831910ca2004018856b00ba3c140458c5b099e0a2c06381710cc210940908503034a160c19e853d18c1070611f808280070b7c0018c5308f6315a001c08300ba0b7c2208c55047e3c1456d8c531afe19fc23e84710d2a36d462e817118b2314410d830f0cde191c148829f0d32228c45088a5114e36dc45987c3100221443768bed0d62063462d8c210516012c00184e70b0a12942a080c718c2070419a400389c6191c45188a11b6e1f6c70a8401000615b40a341499b321a6204cc4ab1c29020e5d58c4d0132020c0a483268807141c201414985be124462b8c5505be110471488651002204c0a4847d09223c14015867f001e016c6108f1b10b216142bf817d02ee140c2828c4f17da04dc17d8c5e90b3181438e8c628fbf0a2c0b64149888211f42488c5702e238a4434881710ca1f7c340804d0b0e2fb40cc818d189e308478d83150291161e432880110c236dc01385070b0e138c201481389123142193c2df013211f4629410d87ca0e8a04cc10d01320b7c1938c4d088229646298e291c32228462c8c510c8e1a62193c48718ad043662682df013215ac249808314b204341938c588fc317843bc4327864e0b7c2208c5500623c140458c53001a38a47488e1918b6228418c46b98fda) (ReplayFast.packedGroup 6 0x1fa63f4884ca0c7179420590630a55429e2f681caa14b029404e84d2a147049c83d50738ec641ca850c11700252eb65d68bab044e2ee284fc2df0745427601a8beaa13700d47214ead80c63ab284cc0630439425e6c58380a12b0b2c1d150938e9e19aa848c6370c661d9a847c8b1100d42366318daca11707746b6806101b142266b283ee98bf0f041758c5ea10f00dc2125085802205aa841c7310c7d420602c90349cdf126c7378492a0ff017410b507d8816134283dc40b0b3214c283cc2eb074541de30083eb0f2141d609681caa0e71d7c31f50538bd2414a838c5bd0f214176362905ca0df0f3c3e94fad8b323eb2836c5f503a941ae37c8cea9133211c1f7438b875a3dfc44c88d7071641a642783f4a0cf0f8c1d14adb806a2b6a7aac3c31ea941960a285f503a5418e2e184d0a0c3176c7db505f86be0e0282ec0b104f1409614e8821108d1bd61e183f68de31bc437a863e9bdb0f646f64eed8cca3bb2670c23919c1408e82d905c880f111c2034e958d023a52803c44d20453f6e33a90068b5706c47ed44a78b56129a7f9c0471fe53fb60108fec9def117477b4c39889a30e25e9c65517a5366e22c8d9a9e67111c7994e538012394a6c4c5f11b11404633783188ca7194c8124fb9809240427cbc3e51f2d3da627c8fb883a317d40e84f5787923da2785c3b11ead010600b80409d2308ac785430587820c1226dc46909b533b60108cec979700a45e54e85804e3a12066c0f901991dae01b8e908e531dac394483782ea20da7f2c3b51fc940ee1dc903a9b83018c6e04cf5805233d279ac0551e693de62e98f789f230efc7c84ea988be3aa2678c02719e137360c78dcc9e83016c7a04775876e1dd27aac5e91ea93dce2f08f7299b3091c66c4e1780d2385a715c3dd1c55077e0d981de85e30ef40e3428d8cc60a3207ac2f101e9070633281c095bb00f456e4f8b877e3e2a7d1c5ef1f453cfe1288f3e974712245d14cab80d632aa722c03d1c89417630080c9207a35dc3458766a0b70f747e74fe58bb23f9282cc5d91dea3f9282bc5fb0b2e188282ac1c91fae0312829c3f7039202746e3412b8256072a72ec5f91cb941462ef84ed0c39413e1d483eea09b17547db50398bb240e2825c7a115bd412609f8d4aa08f17c42e8860a921f243c0e9504586a60e02821c3c3038d001604b801f000941062fa814103a540fe2fd87ab0c4536262b68d88a07b18041f5878c867f05441f1833ea077176c0de45178076145c7bb46e58dca093281cc0af037940de1f486f70f1540d61f581daa0670e341e783ef06220a62818c02f0492382a146c035051a0802265c4bd0996171a203c01d0c8e233c33986471c92007445188a11b6e3864203856f085d40be35886ea9dff006c32488ce81eb03d477f4587808e161a350cdb71bbe1a820e0c03b038140b62448edca05700a432a8406a053016c079818d02d53a5619a8e95185d409e0a08143134d409617181e89ffb19847fe502380aa30e2810c0070875407e7108208a03b0c543eb48bb80aa22ea0f3c0290caa079a73ecc3302fe39f44054c338caa30ca0a3c8030fb6051a80dc64708093fde2358ff6a02700d48095019807a382a570cae1046a2baa80bc159034940560c6808aa027198c14681fc9d5f1a147574eef8442024a42ac8551ddd38563338e14827314a409c47d98ca60b8c3ec4805900a384a7fdc6651ff54046224842ca01f147c3ab42a98552036a806c67b08b2089c6cd500b865e085a804c59b0b2210da803c643045a1a72802c5db07721dca631cd6507e5043e0358c62800b001408744a9895216d27a1c17b0a7e3d0a7fac6610062120c7fa500388e23c6a7fdc47f1ff53ed601c8fb4a00314dc2174fff8f9222a47644ffd88fe13147fdc51f08393fe631e86e6885f01242174139860204e27fbc6611feb13142104ff38452061403e4ff18c721b9a7f6cfed1c713fbe2398df49fdb202c3e480409fd717cc7de4eb98a6e0c3c02281731d713fa6344821a9fcf0f4c1f941d182820742707c5e7078a383a130c69500d609827f2c0b303793f8e0938373034d3f8636986d90c7d3f7e330865f0a55212e419884a9fbb1aec2e34fdb8bd202942e34fd98ba23d5a7ebcda1006633da207c4eb081e126a0b0c15d02c2004a7dac3011f69358636b86d10c7d1d163a2874b0c7d1b0e36186c11ac13f561f185ff02c607727e9c63b0c661d5a7e8c5d11f6d3f3e2ff815303b93f362e88fb71f9736c43054fc98ba23edc7e3cdb10c193f1630780e91f871f5444d4fc180f203b2219c6a50866124a7dfc0bd03953ef60ea8fbb9b92182a7dcc58d1f593ede1da80ad037935866b0869c9f470f2c3be454d8a9a171a7c1c4f50ade143a7c0c5ef1f0133de2f78fa299a70ea47c14b21964233dc1168cd29f6b199c1004fa58bde3e92253c5b3094e14327d9c1211d893e361e18f8c90fb17347ae887c9f631e7c7d7c6f71f513e5e3b28f969f5b04842964fab82ae06a27d4c3e90f1d3e9e2f18d809f4b047c7d14e4f8bc217e47274fa387960fda264c3cb1b4213241264fa18bee164430f4f8b8bc23e2a7cfc25d11313e76016808e9f370efc3bf4f9987760dc41fe4ee180c6085a14dc25d040a0a6a1a0cee119560d027bdcf7b11a13e5e0ac83429f2b17e43104f93905a0b9a7c8c3df0f3a)) (q (ReplayFast.packedGroup 6 0x2c6258dcb1b045a332a58fcb1f1652088c1178b189653341c1128b34963f337c6688229163d2c766798b1d044e08cc5944b1d963a08b46674cf399e62d341128d12a2f723ec2be89e6a2f345e45b95111a22224942b68922a2f332940728b10a2ef0e741ca830aa2c3458454951758af215f4550517382a6164c2b051718b9e173455b47518c7618cc3a85069875a41a4872516f91e215e44de516d8be60f4c3068dc903a945ae5478577150145a61a989a6a2cf24542bc8a8ea2cb0f647f54e6d8cf639b24efc4e313bd0c861ea83209563173c2e685cb156145862b68a8e9f7b17cc1e98fbca25f24942b88916a22315cc2bc8ac4953313942718a98a1d715cc5495085801a4212841cadd1052396426a4fa98bce365c3be4f499cb23d240e14f6d87ae43aa7b4c6670ea53c9e2f48f689cfb007473e45ad8bd207221f7c3bd1ed9059619b83a281ab03540b2433b8796444208ec0bb023a070a19bc3370b590ae61e783ee851340f41de910f07d618040ee83331e6203240d885ad07460aac15c82890676070a6c1c009225d2f6e0c981dc97ab17f43c740d58022003c06a4bc7a106171a412cbd5178e089c5ed48238bfa3ea22d6c0f904eb1ccc16741bf85860ec40d6825d07aa0a747938823104a16b43f6881b106606fc13a82db064520f62f6811d22c10fc66c183f086df0dbc41e50ad8bfe42b205fc3c7017d04ae2f483c7017604aa8b1c5ff1d113d367a688290ef5458605e81c49d4716fc75150eb8ff620cc875515f84ba0ebc3da50eb85860d4487542e986a20ba2372c3c90dc945761a6908887df0d341f7515b8022003c06c4f9386a20c8a745c7651d1529f654a8f9314f90b9e16182e6a2b311dc04650df8756437a8abd1531b263de288ec6dd0ef13e4e1a68a6a871f3e4c1c750e387ca438a1f1c3e32239434e6b29064830f061c3f742ab8556434a85ec389027a42f414e50b38f424332425c4eb216519ae20b866a87df21c442583eea2ab1c2406451538762175408581baa2a30f3c1f9506587ae41928a7c7ed03752e0601e8b8085cb1fbc41682e4a29b19643a9514b8016003c0455113a22632028a4d0ab1e61451e3cc90cc97b30dc47c84b3397122ccc06f8bd8867f0dcc19f5145801a001c06251438056222a097c419025e3712783c3c31e0d4506183802f060544fe2208cf49e0f047c7838f8c966308ac59840a784ce02dc053513d879e0fba89dc65d0cb20c2289cc63d0c721d9a89bc58b09f244d62058dc4a2670f0c83a812d1e0d0c1e181830703f944c627c858b0bca102c295433f858e0cfa6f4c033006a0c22583c5e51bd12c165898b07044e2c12897c00701b144462f78f8122221ad40644fbf8bda0f0c7df512d8fda3eda895c3a907e944a63fd818781ba061a893c73701fe3e0a783c3071e0e0c0a183c3030cce0c1a3eac7d501d9057e1f1815ea0cf0b1c833510b8bea15bc88547758eea2ad2892c02d026520762f586dd0f0109e640e8278a1bb048c86e512386aa0fba0b2c06102c944861ef911f8f423e62876c2c721d9392e2558cf48eeb0edc3ba8e4b20b944762ff816303c1446e3b28ce8a187430c8304b2b913e0e8a593c65f0cb21c8a58ccb27163208c459546d38dde1b4a88cc3bb0f420ff2882c5b70a592c060728b00a1ff43fc5848c65045a3202487c68322091f962fa890e83171f940c551158baa4452878c67f005643c2452c8b11149445e2ea83ab222b04140dd5113844e31920aac1550429444681e80c90d1604ea887c3dd07f91b8e1e0874b0dc61dea886c3b9207136161dc8d84a21713d44875109888e2d02840c05b210143de05490f6a20f07740308d6ca20b1a143c84ae195c22b32881c0590116002406a5101a20208bc1148c4ca2032c1c1118b04a1ff43fc1158229162543fe6378235160d43f617783a29b9f01646e750fb9a162cc41178cd6a1f308c462650f78fe640ea0f9c3c103e604a418150f580c6019c5d04f6d87be0ff277ecf6d1dfa1e2a879c05d043943c600680c28427110434f415f82be084a877c82f0fc541a683488d6a1db058c1a150eb827e0c8a874c8b3115941d62f49074a1cf0f3c1aa83f29ba718041f58dd2a1cb0eb43b850e38eca1e42367c3a30c0242da366c847070118ae367862b0d990e161c283ee8da71b4c67550e1824e0c2286fcd8b207143760f78308a1b71a4c83b50d9815e354a6b3c0cf1acd435e1cd828ea1ab0f0436f877b01921bbc3798744a1a71bbc44f433f841e0cfa126c6dd049943461d59038871b0fac300838ca19f065c0ee44d98b72170c26c4f6b824e0b247b550cd8dee032268dc4b31a35432e6c9903aa14f17246c04e97829e3a5a40fc059011d02fe05f90a68f7b1ef43fe47bf81d21efc40f4f6b82963daa14cc82f104208141a98298a19306ac0d2805b011d398e2c684f91cc5431e1ec81d4a18b176c1dc90c3037542ae06990aa9f7f04a47df506d819e0f6483650c39b2635ea860c0ad20c242fe669881d903a1fc285ec0cb20690e3685d8f8c85330c841c68298a17735b404e908aa17318046bb50b79ada028c84550b590421faa08bc1170252004a6c5cd8b07e942ce20584d4a1630c2456e8530a15f35940ea50ad82c20772751c4a12115374e6e980631d4542ae06880128e6b044c00942cb85961cd2854c03903f9) (ReplayFast.packedGroup 6 0xd9467440cd819a0e8a896d12d112149361ef878a972311342338b38970b2e141138b90894f13d408284a70b69308e1028c22a38715e48e14b77895a12ac5bb4b5f820a2d7a925cddd0f1949261e9912aa3330f441fa4ca9991646646545247902e21a2922c7bd03a9490e1d68de6a4831744916523fa34a35947f3523d8ba20eac8ec52358b9e48d291dc70f1769062e88a8105031548e62b98dc9234948de3ca90e4a46b0eb48ec523397ea0fca918c5d1118548be36e8f80a45b18246d88fd89b933724304522b86ca0ff27afcd63218d36561e486df0ef535c61e48f5e90f3454c43c850e8713365446b83891ae148a65fd8bf6a44f1e9c36f8f9aa44b1e9c70752238796072a7e7c3eb1f9d48862248b12a2e70fac84547d387661f4c7bc51018bfe45ca627d101189d487e44888cd1ef14876271860ca38704148e1425184a207fa90dc5f70ac13c161ee8f04a43317ec90bc5e30c4148562db83f69bd337a4229846908be34c2909c5fd0b8d48462228451167d483e22e8b44a41b323464d8449162127de2f983d713ed442623091089b27364c7f250cb8fde21dc2864c918962324245fc73701fe43123a0c0a921964012204c50b08110cae740845902910c9619583248c5f228c45788bf0d9618bc3a04ed580ba3b52905c045241529966b98e1914ca082a905c01b02f208bc03e510589f244147b347778cbe1ddc72040238c9a008a903d207196232942268c9a9927324c61385411941324e29f853d18552fee6498bf10a0a2fea649c5090a0e324a904c52d1ede14ba903d207194e114464c520788c6112c64e52058bba187a74cc4431d32392a45cc6b11171480e67d8edea403067c04851e1a3c236dc4518318a02b016c80a4e11845a011c80f4d998522161a2b3c5671b3238428ffc47719e547960278ee68047008c8f251fd82fa21fa8fdc30f0a6e40a27dcc8a11c3219cc7dc51f9809200640bf807ca3ef067c0494cfb807233ea8fac19b012547ce0358fee902f205c10651f1808a05e473d51ef803a0262146c3010519393601c8e4ca3db191c2308eaaa3d700d41428e30a3d303cc0c8816a9dcb3b9475551e78c86233a09cc03d0271479625984049cf7118473d469b8c861a6a8f1c5571e8d4786325850509561002274cdc309d23a728efc05d005e08ec047442d8c8e111c72441c3877a070a000c4430956193421680010809477634386ac84971974125828703f5476e35882730d953c762f28f1d0a65407e33a901e989b2c14119822d189947661e985f318e1332e1f08ccaa3af212442687ed119a21143f38d7aa3ab17ec1ee81dca1f712347614e9584463a5229ac05b005a14d2316c62d0e812c9687d822904462c9284ec24b2139474e1428adca13b0a1484e4e278d02389a8e8c2512025349618790f298cb31546928c1385c6304a627cc4f18ca089458451cf805207aa8e6cd8b1a99472e2e185bb0a5547262fb8f66a38f421c76151c58bca14aa8e1c1b91b6218227c1c3bf0ef53be62e585f11f063be430450ad87ba42b28e0c13f07ae333a8dfcf0b1c4641027b0c2c706d23d828dec3e70c023cc40ee814b215546ee36e87990ef146e61df87a7049946de1f4878a99d71a1c21b46d58daa33aa370c6e10e921e027bdcf790e7e3dea8dac3b103753eb62f48fac9dff08cc77f4e538362394a50bc3ab142d43761b990dca3670ef4887506b84d241aa82bc5dd20ad194e01286529fb30ec47ec4f2d845a3cb2407c055101d15fe030857e8f5f013c3d7434180d20d028d8c9710ada25ba8d7cb3d08b22d328d6c9010ae628b2735c57d1cd546ae1db8770a3530ed40de4a17876a285a27fc11309fd469e3328424a2cb033c8b24d939b263dfa8d2c3d3208138ee0338e3aa18f033c86351a380d210f2843c00d000e03024fbccdf0c19133e267908693d70cf42af49e58b9a172c4f549e393ee278c2b689e493ef15dc2b889f6a0ab37a459e90551699444e8898532a343170c2dd852ea33f183c8cecbf50701466e008800b018946662598b70a32f1254206863ea32b028c1d1496b8b9e17444b54a178772285a4b3c4e309ca259a164c00b0592046c1835075878641d275fc4fd1d7d464e2308d32a0cf06cc8335191875606f26f4cde91a6e112469f5055888e2d0a6f4c45508c234ba497cfcd125d2fb66f48e3089ff13fc5f649df89ca277a746c5ef1b42027482a46e78cbe3a34373518f8cb6108a8c6c5cf0b962a428c5c3ab0752252a8c4c5d10b9a172c4b75187937a15b44e05059876a41628c2c3c3025200dc0e14ff98c6e3fe2897cd071fcd444e6f08308925702bc4954ebf85923afa5f6c2c917d93fc63198ff087330e647174aa3a25e15cc2be8aa28a37444c62745138a36144a4bec5cf0ba2172c4be4d1b9a36348a8c1ca85142a3f944b15181996231b41158c7ea2ff34e46a18455168d45f6330841ca10f1984843516987320e441854735805a1cd4048507985920c2a7ddc9ab22d22622689c123007d341e1d583a9075a2532668ccd11a0e2dc406f8b0e9a0f03840718af499e7017c017808e99bf37240e94cd1976a2d5c0728afa999f17cc7dd81d2926702c40568932999741cc3c84b35805e207a594c2f320f10436163810c963f42446dc4b1b80a2407258ccb1f16522c6c113823316312ca658f82350456)))) (q (q (ReplayFast.packedGroup 6 0x32140179031012a29646608cc71856141419a887f10c205dc6db8bfd00460bdc5bd828513e1404e2208477195a404c63a8675044e08ac6308c852062025466091e1198d404e02f864704422a6c0878cc3052219bc195869916f6228c450867f1b6e22cc42886ed17fa1ac40cc8cc1190a404c1188c609d233a44421c673085a210c4508bfd1c324ae676a833518553a463238253049208fc6428c6118ea40745e68e9118562ff435088a2a56f039473e92b596f64ace66f8bfc9ee706040bd8bfd19be30aa33bc007087112ee05084bb0ced148e67b92930a463dca958c1b10bfa13e47598f269dcb0074772459f8b8e152c309859e9e33007422f8f18a52b002c003816aa3b700bc62e508f8962193c71c908f23b549e67ec8db124f13a2e2fe8e8aa4ab0eac42388491ac61fb46a5817703753ade11a8eb6a03b014480e429987aa0a6283ec5e520f930062c68c00a47f0e9c91f41b98baa06e2204c027081148462299210a3e308d48f851e58c860cb2884c45922113a2e0ac8e8a8d3719bc34d4ded8be637b280ac5dd25290e563cc83949dab00b480a479187d21e42726c3db24a9091624882448487090c76a418f831e39328e7c44d23c91b862f586e0a06719548e744c18cb2390218dc4c10635094632e82509d0711dc7414383870640ca80ec22b20390ae61d382b8a0bb0edc82e52af8bfa49ec3c652ad8bfa49fe1df83df0f3a49fc92840bf824202fa955c5cf13fd4aa685d8fb2a46748cc30552a787be0e8a8aec3d322ba41926c6cd8d18e93d5e3cc8f56a54b0f2c951c799049948f63c990cca15f0eac1e985f3247a0fd407090aea5431e643bf529f815e1ef28e6c3ab23994a761d890389e9702c466945018a023d2a86cd0d921a14a6e6459109194d1ef693a80cf0f790a3e38c828e90f313d443c52998bf241427d8c5f91f614a5e3ad9096a0a31e7c82852378b1e189260fc5cf246d2d3e5a78c4b02e6307a8ddc5eb237541661e89058a52b17dc2c4861ca5271e6c7d146b78af21ada948c5cf20d14a3e2ac85a4a44717bc91152758be6431a906c5111d6541f6275907c9f2711646ce4f63a4ea4832626c5df1ec52c166268b0518de089462c483985b6384c0c1883897eb2fd41c0439b85863e4a1cac6d107361e3c2db85bf0efe0e5435e439b87220e6c3bf85bb0d794a368398e06a5171d8489447918dee1e42600c74d18014a269088b388187003400380c29f170f742fd910723aa38ac0d983bf1f161ea41fe827f0199318e63181d28b6712d42d9850c8dab09a436a528789ca183a942c5cd09c64762941c1410ae6333a8b9c60122e53f0e32c8db881d73f0c07552818ae6182a93fc6b50f19414e6b6910720a549f62f886b6a4f71d843ae863ea4f315cc8234bf597ea182a902c0ad04f23f427bac3ad1eea0fd2901c5f90f460f7c3c6517b9ac6352a8bcc0a91ab944a62fe8788a21744a40e94d878fda23346c28d870ee13e562f18f9490f317540858878a12f05048854f13865e41fa781c6850e6618fa189cea706263cd276fc0870102004a6b7c6730c8e111c34c4d518c8e011c1168f131cf5337e04e80331add327e02c8ec691eb425c7db46b58d161dfc35a813a9107009434e88831146041c47a4c2182e649c25f9c06508711cee6568bc101c62c5239ac0e71aa206f235bc5cb0c1500166c2800520751a3e2f98cdf0c11171632881e703d21cec36145538d1e0a9c1928218897b04343b3431b8d6e0284251426188b6392a117c675008e1924117801b04c2082c145807d06a23084788428b8c9235f2130c6750c9208bc710411b851638c2077cf0302363ac40778b0d1bc212fc5b784b901ca326208dc0ef1bc2128425c84bf1b862e04130811b1bd649f46f084b9097e49fa130c0ef0b7e370c6f084b9240a12fc2e285c317023b7c17c8d7924fa098487f917922f627f2077cde1093e128425c84bd097e170c6e1850317020b4401e866924f2154c04880130e6a05c40778ebf09fe3b7c7a3874716de327c9038c9d17e618fc00f866d06360c622a9c05d00b6480c02f8c69184e327c9038553193949e66f084b9097e00f48168c9916de023c02c92789e07378425084b9097e370c5c092811e063afc93d8deaa503370c6f084a1097212fc5c0927d23c63afc6f5927f80ca334293ecc9916de0394586527b80be016464c8b6f24f303845d9520380be31ec04a92028c5b19143168ef0a4ef06442ab846d0a42168a8ffc23704c13b4e12491fe84a300bc128485590aa3c220cbc19708fe3fec76984c30972153a93ad275161a1114585527588be114c6444df98a4237e27bdc05d047e3b5a2e9c5d31ef549ce018841ea4e3006c022807c8d4303cc0c6802d0d41378e3378de30d3545461a6915085630ac4047526f903e000a122c05d048a3b5a80fc46913cd402e152900a809b0a5c026901ea403090c900526d805a49ae02d9269831a023273bc02d1ced499e0cc80929b170f4c1d585d11b1606f291fc35b247d06e608281b8a4cb0e741ca8302a4c723ec4e9835b13b939c60058e7090df21dc43752438b9e490a35cc6b9112149861d3835b07e5497e1d68e56a4bb17e43c4525b9c1e168273ec22f1cf949661f2878ea21f433c88752578c024942927c3db249d49561b28dfaa4a731d46618297178149463ce8adea49f) (q (ReplayFast.packedGroup 6 0x94101880d1006201c6b988b104121c3c661925323ca1edc25286330841007e00c804f197a2bbc334824715b62dec00f84411b86146426d8b1508aa3284077854b17e61ace06f8bc089b711048fb431180be32b42268ca0803f00640278cbd003e08b4188401f807a19a412381fd15de07fc62f8adb16f638546638019009e32f45fe801f06232c540ebc4871d41007e3228047003e1a7c3eb88a111520c3c6b987c9041201f406f829102e205cc5e08c2b03ae035200cc04f197a2ff45778cb906222c5423480191942136c642862f0d66318401e8e1523fe331c63a8645045a22aa359c04f197a006465084db190a18bc65c8311162a11a45fe864904661acc4558c748d67013c65e8311162a08cc00c8ca109b632145fe8cb9030211a4775823d034623dc087846b054a1cea317c6750cde31d4661806b0c5708f46bf44db803232840278cbd19720c4458a846917fa08d426d8c61045e275c41c8c750cde0c3c66182a71b7d136e0278cbd19720c4458a8235003232842348bfd15de47fc63a831309b500665fe8cb906222c540278cbd08d20064642831d846a47e4189c7c9115218a200cc04f197a19cc5fe8cb906222c540c0846900322bbc1898c61007a385466386450a12233c56c822d185631d40338ce08627060477f431199720c44630862b1942013c65e8673062619245fe862f0d1a321418e804f197a19cc018833514b230aa346c23113ad18be110825313ae3212315ccb906223184189804f197a2ff43158221047e094c63a89ef190918ae65c831118c2013c65e831308e2279c11383639ba231d2189c031009e32f45fe844108a2118c6508cad00be3fd47418cc1011e330c1108253190a378c70943119972013c65e831108a2118c6508ed319590c4665c8311194211c454e4311a0623304334824915b62dec45b803103fe0b440fe826d009e32f43218bfd0ce61ebc6568311190a025466385090c5e1a32188c6730c862bb457881830d32228c45088a7115e35cc70c883b0d9618ac19691cf0d66330c5e0851518ea08ac753836306220eb418947af809e32f4339866904922b6c5bd803117fa120c40f808f1782016c3d78c2a916f12942588de1090632b2431c0d903ae46523dbc46b0619120628f8dc281af3744650404f81ae013c7088b15205a2e8c76087091c3a328438e84a524a6330c6638cc90a3a1ac43b7864b117243a4363409781c62f02027c0d717822ff465c8e11162a40b4018848904ae1c246508cc3009e19e4431848116f6023c00f809700b630ac64980f10f6d218e5e0902d194212243848cc3195a112c7658863116e3cb40708b7a9e5b330c75a91431982494c45c4e6d80da1cea708c0d7178201b406f8b7b09021cea237c71f0e75035e06b805900c62c5463a846f193f22f463040d781ae31843b588bd162930de0728cac917b42745bd80e50999035e06b8e0518e9035e06b84cd8e3e32b2237c76b162a089400d865b000e01840328c2b19423d0c65c84851d4a3a6c2118bfd198e140c0b980f10fb1035e1388cbd0ed62c5411280d704aa32142378441089e11946508cb91bfa3c6c75285570a6e330c5fe8e6d185511be1388cbd0ed62c5406b8255190a1334112801b008e01f43e387c51bbe38646778cc7117a2ff46b5846f163738a465048bd84e232f406b8255190a1dac58a801b008e0894266807d0f8e377c16d81e90c9e14763898cc0899b06140bf8cb91d4a2ff225fce3716f5035e1388cbd0ed62c54112801b01ae121465c88bd008e12fc3e280e500fa3dcc5bd44bf84e232f43b58b1501ae11bc65088bd1c3238a206bc271197a1dac58a8225117a006c023865b15de03945bd8037013a13342118421002612fc27e85c701ae37f4650851d0f8a200c03e8f7319723a9428f8bfd13f7194c66348bd8cb6113c2328ca108f232e23b5c05904ae22f2138c9fb16f600dc1388b1500b21dac2208463011e32e41298e1d18b6327c8478c848ed7016401b82270cea192434e88a31142377c6b98c37194211c4047808d04a632147098c2f23f509c64fd8b7b013a1dac66082270c92032c5768af10036119c7ed8e11114622841488ddf1ae620340f4827104de3cb48038ca100ca38da4fdc9fb01ca2c524fdc2270cea192402c80311636328422691e1090e32e44fd888d190a3a544eb8c2b17fa03cc40749fb9972089c65080550c9230e4661844d09ba02248018c8503261c342b28c931992189430289faa3c300c4047808d04a632148018cb91c3a316c763908f998e30ac41b8bfca007089c33a8e9513ae47ea58dc03100b2089c33a8649200611c4661808f011a423c1298cc1190a3ddc8f08cb908c6275c58d91fb97fa063461551e188e216345f951d38d020154350881110c2082c8fd8e269adf08d458a40019536330c3378c85046231848188cc123a6121c23d848d192a32846568d6f114622846db8e190001474e1188c61206233042208a9b198608fc809848323a62b748088cad16f609b445184b1115e4792809ccb90442110464a9013194219cc0bb8c751536330c8f08c85046231848188cc12022228c4508db71c32214419a8bfd1daa30aa8f0ca9b198619cc8f0802d17fa21444298e19066a3b2c6158bc1054a3c4a8f0c8f914b205c40cc8c2b10fe141c5fe41778ce60884113822b18c2) (ReplayFast.packedGroup 6 0x140c2908dd11972328423481850ce621fc46789171856005c08a812700ce2dec00980b91c89035e04680190076017406b8c610cd2370c11d81ff024e024206bc14719720234027801f003235ac66380d7003235ac6638cef0042450c5bd40d79bbe228c44480d6828f02347bd8018811b00646b58cc7009e191463a81730a42370c630808d203a08bc6158b15031a051a046c01902e614846e18c6118ea013c00f8d6b198e023458a8455003632846779277100630ac6b9809a811b31d400c81730a42013c0cd81471856026c4088ddf0119051e01d80f300b6051c009408d803205cc0cd85211b86318401d8f7719821ec400f8e3916f60234263831082e731d400c804f003e00ec65c817308d211442318b15194232b402f8ff51d063304661869b114235cc04d9269185505ce0278697003235ac63a8675198e007c322803b1de240744548c2b0f9205cc9358b1482e70d2c00c89e7197201b40c2825b0082245c6e18b7b024e0a14722404f803232140278c6101ef091c012404f990a013c07b823d18e9051e01d87b11ca637fa07bcc85028e013c00f80191ad6331c3228aed15e219d41298b150036011c07b8cb91e221f5c45188a11152377c6b987c9101a07a4104807d05aa0b841ea825d02f6160a07bc04f04a62c540238675028e007c00c803b15de067429087b11eee33040cb8173098e12e426180f701e62dec2cf8c2b1c723fb46508a651005051e027801915de094c58a846908aa119c65c8ca1195a067429081730f6203dc25c84c30b3d013e0278b15028e31d40eb845501ad075e00f89e6828f013c58a801b003e00646b58cc70c8a011c0a38171033a32e42348e7f1e21051e0278b15003e051c80f8cb8828f051c0278b15003200ec57785210f62108c31981d708aa119c6508cad0aa210f20ebc019007614847bb8cc10f62013c58a80470cea007c57788f7032e05cc26384b9098603dc5bd859f1c7232844018a6501e630aa0cbccad04e21cea0a3c04f162a007c00c800f028e328403280691856065c65c81730e75065e234817b11ed05ce01d85211bf21ec409982f5098e130c0e44147801e011c33a801b003e00646b58cc70c8a115447b87af195a051c5e08061185605ec5328cb910063c346fc414791761c3c661404fa4ce006200fc0190442007c642802518c208cc1138b15048631d2012c66919f5007e1108019007608d4118822b162a318463a91db0cd2370c09381fe8033013c65e8019003e32140cb8025044208d4118822b162a318463a80311c3a476c3348dc303fa07fc02e828305623d8483f4025804a32840cb8147185605cc00f8c85009e32f45fe81d7198e3adc41b8b1518ea00c444541d7832e0094650801f190a00640278cbd17fa387428f8b151b8611548fc880518c1065e0128ca1003e321400c804f197a2ff42208487063a2c520a3c14702e700640278cbd0c9219146308481198d051e00f8c85009e32f45fe80251942006475b8b150062316a012c01f190a00640278cbd17fa2bbc236802518c247fc6e18c750a3e331c41b80efa3c630aa012c01908da007c642804f197a2ff4012823101de2c540188e1d198e316c615883702ea31d479c8695047e3492077c147003e32140278cbd02e631d4077822e82e700642368dd0828f007c6428019009e32f45fe8aef0ce619d43378ca118ea330c23691ff1c2e32ac54d82a718c230ac29b8b151b7e384c022817301e20c3c0a3401f809e32f400f803d8ce618bc650401f80322bbc00f8c75047a0a2c58a819718c200f43348ce115b6018c3598b7a832f006400f8c75047a0a2c58a804f197a1924119819716f60ce46bf8cc303ae136c236847f194232b40248c3883af013c65e8019047a0a2c58a823317fa075c23387dd195a377c26386531ff6331a26dc01f18ea08f400c828b162a0ce46bf8cc3009e32f4119819716f63ad466086b10c922ff401287c31146377c318865303d21c9466382d10cca403a19cc04f197a08cc5fe801900c601ac0338bc1194230ac22a80e3184232b43e3847f1bbe3a6c4fd428b8062121c0cf8c5c832f007c63a823d00322ff40cb8cc71c3a2c5419c828b1842037c6158bc121ea402a19cc04f197a2ff40eb84670fba32b46ef8338832f007c63a823d0032013c65e8bfd0ca6200c3ed819703ae136c58a41d7888208f422a8ca11dd636d46558eb91855065e5fe86531bbe228c02787c31979007e0278cbd17fa007c630822703ae2c5402388070012001c01b8b7b032e331c32988031ae6082406f829101b22f020cbc807006e2dec00f8c61009e32f4113854b03ae2c5400c8bfd15de0a2c0728c21195a065c615428b809e0a2c65e4807803e31842a581d7162a00644038b7b1156331c332851f084611fc61b48ab809e32f4113864911562ff2403c01f18c2013c65e82270a96075c58a864917fa201c66388ab9bca194a403c04f197a0064332851f084a131c3dbccad0f5f09c404b41d783ae00622a5c01f18c200640778b150a33094c26d40ef8882013c65e822704060064023845508ce328465680ef0012001c01b8fef16f60ce44018d7304120a4406c9252867300645fe86531c72331c7fe8cc081df00645778ff7198203bc136827316f633f426386331d7a451419c85190a9610f2077cff71982013c65e822717fa))) (q (q (ReplayFast.packedGroup 6 0x6c6508061185639cc0348cb91bb63aa46568cc7012e1934660824b06022ff4201909d095a2dea04bc017192a101474284ab095a2ff4660828d16f501860468c61003231d41148017192a30bc33d8cc30dfa3304011909d16f5006e0468c61003231d41148047002e325400e8aef110a3cd47538c2b05220c3c04b88690f963fcc00d807d19722ff40b8803901e63cbc66386511d56140c09b82ef05fa018406ac01918ea08a4023870901710186030886301a9025e00c8e2918e9023600c8c750452011c00b8c95003a19540458e7d17fa02343e387c51b6e377c70c81e703d233bc16982d9012e32b406b84751635035e1368017192a33d4252902b1c3235cc00c8c750caa2bb45788bc101721c04660802304de1b045bd91451bb632843408f351c4e227414984f51c661ca205ccc751986494c6724097802e325467a84a501ca09845bd8cc10066046c04b408d803231d40238017192a022c036920b18561c7c65692b70e75022e00b8c95009f116c26640198482006200dc44923f1006638f801b00322dec7028bc10e3e0384656401980ba013c7028018809f123c7614019978200ac02e8cad009e00644438ca0803330ac0258017192a2bbc5e48c610caa1a24879830f00ba00645fe84270886023465c84912402022c048408d992631ca045c01917fa1a240d2808b092239e4663404f8056005c64a8aef1792318432a868921e6017400c8bfd1e763284221867f032a32e40278e848117005c64a844319e2013e4298e191d96007e54d8cc28033006429b801f162a091478a8cb91daa324a00fc71f011a007a00cc04f1daa2bbc5e48c61185639dc220848f08fa32b465080530031007e7028bc08033005c64a842b10c236dc725851c802f005c58a801f197a00647608c748033006400f8cbd1d4a32e400b8b15091202e4650820300aa1a0404585351856324c3b5870924a6024c0cc8431190a21a418a88168117007c65e8017004b095c58a401f803e02e4650802518c2022c43388a90c92110433986988117022c00b8b15003e121c65c84410172328433992b90031022e0128c61002e2c5400f8483195a02e4650808b114238648e78bc104e208fc63a408b844200946308649003e110405c8e491941009600f8017162a00640128cc70a5207047da83011d9a357c0448134804b007c22080b9194219cc00b8b15090e32e40128c2b066a219c45488890632088480c8cc0804b005c58a80190076016c0c6802518ea08ec0454025802e2c5400f801901e6063406b8cc70c8a016c22080b91942203c110822b004a321206bc5291bb102e600b8b15205a11c400f8cbc802f005c7088cbc811b038c656404f9c0a11ba00dce050e75005e00c801f0882005c63a804f194219cc00d81c1198e035c23f8cb9011a31841198eff111206140bd88a1190a30ac70c8067065e40046f7408d8032006c00f80d708fe32e400b8c75009e328433984410cd2023405c8e9d00ce321428191fd1855035e06b8cac8037005c63a806d00360234031873a81af005c63a80e31782018c046401b803e110400c847f098e131465c8b7b1982006c63082331fda05c40bd810f1855006e26184c7003e11fc206840b002e31d403680190076023405c800f00ce06a44628132802f007c22080190cea08b400b801b0f8e1f146ef8e1901ee102c06b847f08d6131c2628cb919422dec66083351c7230ac0c78c6081af007c07b840d002e00643db80d718c103de00d87c9115208b400f84410032070466386451e21006e023822d003e1104036801901ee318400d807d02e2065c23f846b197232840bd8c2b021e0704663888911423864773410f81e600ec20584c7098623146ff40f7802e03dc00c40d7848e33ea00bc22d003e110400c8c85045e318406b801716f60a147228fb5198e191480e8c2b19be39b42638e9d1eaa031a06bc675003e110400c87c50f9235cc454809b1de230ac66380f303823ed46af8138802f005c22080e51fe6035a027c06b009d035e656847f197102e611c8cfa811b006401d8aef011a08d41198c8519c23182046c04f1942007c05c8cc3054e18ac642808d197211fc65680e31782039425f40b9809e3284339806d003e110434b801900762bbc05c8cb909320234642823d19c2318406b8b7b021e30ac0bd83351c3e49c2087c019007603cc6e6832f042e42ac35940d7817232e400f84410032131c0e08cc711123bfc4508f731c323b2c5e040b98092007c00c852108fe32b461c80e50c862dec2678cc0811b00640c28eff18c219a411b8adb1c1a2dec660801723cd013e00f844100322bbc236846b197232b40278cc30cde47fc63082330f8622a43e480e317820a94087823d190a061490580411856337c5bd404f809e08846bf404f809e18ac642404f803e11b465c844100322bbc0c291ff054e31846df864900360c3c79c8cc70e0633047f6862916f6228c4548ddf0f9207a490582d1185603cc776401f803200ec6b58cc70c8a007c027808d01ae2c5405c8c61003633bc6ef88a3022a3ddc660869b1986051c7248ca100d637d20a3c46908aa119c65c8ca123e632b208ac0b918c2013c00c8d6b198e007c06b8b15003633bc6ef88a31012230416e85030a4218b42348cb88173035c58a808d003235ac663804f003e191401d8dc31bc2) (ReplayFast.packedGroup 6 0x325400c8cbd0c8e2bbc0288d7f198619bc670803516f605240114001803232f464280011add01461108019197a005c64a8aef001a001c031805d00d62f0458a8ca1046a321466c8051050a09ec5bd85530106008a028ccd903f207f417586330c6a0a8c10c826b0649006e00b8c95003232f43238aef00362c5400e8051044208d41168233190a31d4630802500c2330434c88a31b6e406c01184a516f600d4142914519c1018633182871c1607ec004800705e60bac46d82a30c7209ac192821680a3022c0288ca1011a005c64a801b162a007400c8cbd114622a46db87c9203612940488b7b00c232b404c80e319822f0478d8cc30cde025e00b8c95003232f4323803d23d6046c73d8c610066220c5fe4061812201845bd4091803232f400b8c95114636dc0118e8119821c646564051802e325400d8b15003232f4203842d1972228c6db91ed0a060142046c01b162a006465e8017192a02440468ca11f7210b2048c019062632f2046c08d195a321400b8c9500362c5400c8cbd0c8e038c8f88bc118563c6c661866f0d3e0cac4518b7b1b6e024465c8f092565024600d8b15003232f400b8c950aae32ac63a8cdf1aa205fc5fe408d802e325404588a31b6e01845bd80230e323302045c017192a006465e86471c921a7c02c8ca080c3006c58a8017192a006465e89e7003a228c6db901b094a1c6439082bb1982286406386c51f022a9202cc019197a19d41b140518ce6012445088a91c321f242178e7b0a6e05c42d1403d808e011463a8eeb1855009600c803d1979006e02880251942006c63a823f00b232e400c8cbd002e210c64a4059803232f400d8c75004a32848ef8c61047e19cc02e8ed717fa01643468c8480b3006c63a823f23ed014600c8cbd044201446308231190a01648fb8cb880b3006c63a8019197a01446308231190a090c5fe8025194219cc00b8c9510a2214c70c83351856064c3d940518036477c63a402586c6006e00d8c61003232f4012822b190a088400b8c9519e63a8465081771971013e8188cc0804b006c6308025194209246794025802e325400c8cbd0cea191c34e88a11c320154773401b803232f411380251146006a012c019197a089c00b8c950052377c406864703d236dc815901b0cea01b40128cc101321b0c25985c509ee0b143ea8728804b006465e82270cea005c64a86470e061c646618cad201a01345bd88131781006e00b8c950c8e3c4200cc01b162a00940278bfd00c20664049801918ea0164630801b162a013c5fe8061033201440128017192a123c23e8cad194238a44308e991b6e330467a8ced094a1f7c5bd4061809e2ff402c8c6100a2006c58a801918ea005c64a8c850446022c65c806108fa328474a91d31855018602c8c61003231d46428223009e2ff4028802500362c5429a806081170164630801918ea3214111801b162a013c5fe802d00a20094248834700c32754615404f803231d402c8c6100a2009400d8b15002e32540278c85044630cc5e688031972386424880611635013e0278cb90e3e1c746568cc90c4a181455f405980a2009400d8b15002e325432e802f11b232840458cb9092202345fe8097033e025404886ad198e01643418cf11782020e0418cc2812f006c58a808b197230c4615849100a2006463a8c85068a0c54538408d80362c540458cb9092200948fa408b80362c5401288d90ad602345fe824f01163b542b2408d899a006c58a88d91942014400c8c75002e325471488611b6e100c25584ad198247445bd408b990a006463a801b162a009446c8ca10d023cfc12883c100a2005c64a8ecd198e14148fe8c2b20523d04771906680a3009400d8b15002e325422080511972111476e8ca0804b006c01240518882022c630865d00a247746504051803231d40278c8500362c540458c61186230ac18a80511e7e09b40178441002e32542218681195a1c1c40f8cc324a6083440888af213a40c45bd8cc109661934196408b809e32142208017192a018465084430999018600b8c950052006463a822300362c5402f86871ce63b5c73c8c2b17fa331c0ba80f10a161f62027c01b11922c5200dc017192a013c38480610036321400c8c75008e005c64a87131982022c046824f0cb2318466382250a0a3aa478c8bcb10a605ec1398d7318562dec66f80b8811b330c3898cc10d62005c64a864d003231d433d806100363214023801d15da2bc4045824f18c208940468cc70a0a3aa478c8bcb10a621740bd8d73113a1ee4104820b0e4e07a414a915f10620e6a046c01918ea006c642808b049e31841128cc30e2633043588017192a193433d8047011a1c9444e871f10a60984656408d85f609548a687570a06149c772817106fe0fec7cd408b803231d40308017192a1c4c660864d17fa011c42a8225193d018600d8c85003231d400b8c95197222f463082550e3e32b43848cc300c211e46508e990a39018600c8c750cf6089400b8c950caa007432b86591982331c13084ab0d62214c42b885d113a22c43dc86c70e7207a200dc01918ea011c00b8c95003a08a4045801b102a1f244338ff300fa32e40bc8c2b1ce62c6a00dc01918ea08a40238017192a007400d885310ba38643e58ff300fa32e40b8817901aa30ac7398ca11c4e14dc2bf401b811a318400b8c95003a)) (q (ReplayFast.packedGroup 6 0xe441cb92af1fba1e3a137c3e522350986332841c84ab1b5c7c142518bce365c3bc424f887e01cc125c0652069091e1d581450bea318a122c6ef0729086e83b84f90c0240d410d856284871d943c841e187a2437a0b0c5ff02c2078205ec0b7017a004a120c7830d6908fe81a813700ca029485580d8847b1e541d685cf0712307a079c4eb01e503561a680d480c317cc030423b8f323e047d186d11b2e08e6379928a845f4ac40909222845317f427c83eb02c241dc0f09163043715a42c58f1a84330fac3b290ec841b0fc47bf41db87ce42ac0ed420b87060c8a104c5cf0f2a182a101c5e724fd070e1f586012176070a0ffce9f1b4233dc66f8f3083fb184c2f18f2b1b5206c457384bb09cd07ee26e862283cf12d4437850c83b3127c31f41d78bc21ea431041c99c9e1e6c26441c1824a004c20c852c833710dc21c8633000e10820c7c79f086e3d640c741998ac21a4418641978bc23dc20c7c6f324b906163cf85e31da206c42fc92931f0236847e9865f0da21c0418d8bc724b9060633b841e82ff0eac1ad8ef51e1505ee2ea81052196445a0bcc2c706d23e5a06fc40b01be1cdc83191cb0d7e1d046eb41778e6e1dcc35f906282e717ec2f186228293184431f4147875a3f9a09cc4a1024904de2ff8f6682670eec7124131a156078208dd075025a0f0c8998281060504566958b5504523462087c5e91b8e14ca07bc35924c503ce20585990bca04847d680911e3e13f427d8fe1016e3b7c077c6a50935037e2f290c51af603fc46a90f71e3d035e2bc8f790ba623542d788450d6d03561d6906f21c9014e029835106aa295a029c90d069a2452027c04f00a502e65358ac70e7e2b2a021c7950085026e058825d0f7e417204cc3cb1d19025e0098131026e02d42d64095878e072202ac055248e38a2048d07d0b8644d2046c5eb2239022e27786248107139c2d1407d8bba168a035c71d22a9018e59080631a2a08945a840638466089c59640619b5a35946a44059874e4572029cb7716d9014605990bf1fc9013e6548b77192101365928d0b19ce089459b40498f2a48d2023c4e3118d01162ee84ef0b2a1872021c5f31acd01062e78f5d1ef100f61e0810c80671e7c7ca40298bf63ec484540258bee3e842c887210c41008e2ee85fb20ae165c390861e803f173c3ca8f74803b2b7401c8530803736d44f540198bd61e0200bc58f1ccd000600b8c95003232f40008441088e11642308ca1195a2c5400d8dd11da6363200dc019197a005c64a800108c22c5422c8cad088e328400d8ed318c1006e00d8c850002110400b8c95003232f42238ca100b2118458a805f08ba32e46e88c751d8e2ff470988031ae630bc077401b803232f400b8c950002118458a845d0a3232e2000c019197a00041898019002e007c00d8029093612546568b1501c62f04032801d008e31d434a8022803b006400b801f00522c540128c85192a32f48f88c2b003a000465680e3178201f4072817f2569009600c801b002e007c0148495195a325458a801d000232f40128033114622a46db87c9203647bc74084a519822dec04b873a8067006400b8025192a00047648cbc8053007c58a8029194201240008017192a00647998cbc8053005c64a801f162a000400d8019197a11cc65c80290cda19d4337862f18ea330c64282a700d606146df843f1faa0aa45e08043062639ea014c017192a000400c8cbd0c8e388400d84731972006465e8001002e325400f8b15003a159c663802917820194019804516f601040b8818502f606046428c2b17fa00f417d8eeb01e631d42c3820b05220c3c06c80db1bde00240ec855b026e16ac3ac4045803e2c5400c8cbd1b8238dc6cc8c748067005c64a800100323ffc65e4029803611cc65c8019197a000400b8c95003e2c5400e8567198e191c01491ed0a0635f400f8b150002006465e8017192a010c77b8bfd01be39ec5bd8171030a05ec0198c850a7630aa014c001003232f400b8efb1929009e90a81dc8047011421f85571855007e0008017192a006465e8647009a33040118cad0956007c34e8f931b36228c4508015004e00a45bd8db71ae62ff4630828508023ed412489f1198e3b5417b85051856321465c809b033623e463a401f803232f433a866f003e31d2026c04d0e06330a026c017192a40c463080290002006c00c8cbd0c8e19bc6ce869d094a228c4508db71bbe386445981e704da008c6568d9b16f600ac409914517823b2c0268ca118ea11ec34a823f21e623e465c821b07c2159c7428291198e2ff4376865f03321a84357863f0e5e0d0a011c0010036006465e8017192a123423b8cb91d223282000c0011982008c0278b148047008c63a8221003232f45778235046632140308c60809f0004660802318ea006c1108019197a005c64a805d009e31841188c85202611ec246819f194232b444b8b7b19da03844298bc11c320a947738f1300a630aa027c001009d008e00c8cbd045a089c58a903118c10006110801b002e325400c8cbd0c8e000463a822d044e08ac58a8c61190a404c0178095033e11ec246888d198e32846568bc10956473c070886116f636dc1428e5908120bdc5fe40018036005c64a8019197a191c0008023004a31841198b15202601740cf8897091a2dec1958cac8047006c0008221002e) (ReplayFast.packedGroup 6 0x15960a689e6868b0ab41a245638af229ea2afc5d12385156e2db8e928aaf17f4871455389ca27822a8c2bd0129153e02d805f1ecd146e2e785d113050586008800b22b6058211ac51b046a08ac87c423598b2088c6374115822a08d459b822d1a15152e62a854b0462088c688454b9a42089c681453b9b060f742ff81b303ba42b4052854e8a1748a465b850b191914d606788ee8a5317cc6e492748177173c2e68a40812b2a2c04a879301761b9428e40bb81762a2a269cf5522cd02ee05d80950f26134c28e44b5848a49ec31f86f3225102ee159809508561e4c2948d951ae2179c73a8fd30b721b7c1e4876d0c0609b405d80db148e14ac29a8bbd17762ed489486b109e21c7c93d84411772190425a90108a6b48ec295c0cf137102ee6dd903d1ba63cc493d8e870cce196471a82bb053a4204032837701762c6494d910113cd14a604a8527951614763ca8ac285d30b0c08182e88a3311a422e8b3a8a2f0f4c84492748a0b036c2088bc289ef17fc0a98130812b025454544e78bce3002208c4111351136e2fe8fae89a7365412282390e8911be3a7846e8973254c154899885333f8c0448f4e812b025425c82b3012a0eac7988fd5019613341fa88470576291c53c89f305321d6c25944cf8fda434455544cd879e0f4451a44c989c625b2261c9690aee25ea25fc7ed148e21248cc44b9855226e225ac8a50d91025604a8976891f44c445f9136848717f412143f787ee329223bc5cb12f510f61548976886b173c2e88964885f17442e589608823033c51b43f78e4232ea0ccc1530bfe066473240bb9faa02ea167c5d10b9a25ca095c12b0ab23a7a14bd1571549025e3cc809684cb138c4d641cb8826125a0a6c14d0396111c91041cb993a1184586414d9912323c22a8b0a82570de40298c7e82330f1c1fb40bf819e290a04acf57012902ee029837918f902d635d80a5094502562fe83c7085e17a40958095017e163479381211cc611dc20881cb016a05347448f671c8210d405d40979b7612fc029c4b500a5025621785e9091e025405a83c702323d5409583f7012e357c0d885fd09f2171c2518e8f0c7a18d413290e3059e1d4c1d183e901b610f42b5852b084210d42b0855f043e1e1463b84bf1786331414b84b5147110f61bc8603097212d463f858b153210f225cc4310986183a247c3c70bfa10bc1f5905280a7014c537442f9abe123c7e782b309722ac4545842f1ab610ac30644b9891e3f3c1598d5f156205e425c82bb151610ac7dd916d098b033c52344b9891e3f3c1598a8b0702211c6b184c9137110be447842f1ac61322247c46d091e0acc6af84b9098910be44d884f13320f446cf842f07e912e655884b9111e226c6b1884f099226646cf89c4899349d452344c5956212e4261c88f1ac626ac93a8a36896b014c25a44bf9b760de464344b98c1e182c27185f3136112462fe90e30e1a36ea247ca8b091e12447e782bb01ed12d6488835b14a512ce81e870d20ed123e248848f15163f3c48f849386aa29e2248ca8b1abe10ac8cf448f87d617f41e390e30eca0f8c08681630a2a0d22240c6ff20ed11f6390849488ef11dc79340bb878e047c27f80ba88f316e460544779ede398a212c6330d0a109424b4349858e0d2211ac235022911d6269851709ad03ae075860e82630f9c09840d7820e035a237c4172389055e1d39150829b055c0a640bb839602d405d446d957215e448f446b8b961734557443f80be456221ec4f118f905762ff83e71ada07740ae90aa8863138c541442f874e2682216c5cb0b9a26ca215c4e31555103627189b088131cfc4d9431f840a0c7a0a6c14d0025101e0a681110349100e2c98402880b38b41d1440380263b7c7d54401869e23ea1fdcf4f1d110fc62f987c124e903d607a92a6873741cc81b4395a22232921c4cf7d030904e66b183a706b62262048c84b20fa02448438138870b0f2495143838752379a1b1c7ed21a102ee05d801283e7033c8b6415f80ea0d740c4410d83660d9c0f682c7021a49940af81f304c64282013c14b0222009a1acc3b103790d1e271929e868736c48684339806206aa19ac4190a6104761e3811c865f1e847d7432d8b9e18346d78f7e86571fb47e843258be626da191c319136d0a0e7118fd0846b08d4598427b84f60a0c1d1429d8e1e1c84064420b841602c405789488417287c0568970839f082c0e7875b0ffa358c92e8827108e1ba414e420b87a60d5409f81cf0ffa1fec6b188271066211c105431b815e0c6a134c2690d790c86839903c863b104c298404f809e32a218dcd5320750c660678a448627124c3488e6e86233af43d88d54861b42ac053429d870a0a72180c3d104ba409482742f785860c8217ac4e315510bb6271887c85c3102c2d291a085b3425425e42d389ba037a162c355211905de0bb87708563138c3044043875a010a154d0af1b150a9e1f581b3077e495c3ce902305563aec81e42959dc2085c0338f2883fb3d4c6d485e3036217e457392030f4620647ca84bb03fa3e242e342938d8a0142146cf6d1b590a2e2fd83dd077e1ea47c5910f03ad03e607c828a83873cc430083eb03661e8415e904b23660a2486682ab05da070a145c06702d50a1e3cc8d70849f1a441274229a4f608a2138c5fd04e10a062fe84f90bce1de43bf874904e3))))) (q (q (q (ReplayFast.packedGroup 6 0x358c42791a50c220f2c2f78995075204ac8738667933211cc4d3461186863d5c0864473848a1e641cd86d70efd043610185cd00a2043455e85f10ae6182c448889b119a213c7bf812b149e417c15a89fe821b04341018051235a28b423985cd0be2182c44d884f11222334333905f056a272a239c5cd0be2182c44d884f1b3e28c2086c5cd04060d0c3438473021a0acc523410d8ae617c4305889b109e04346cf8d4914fd04361e8926120be18440868d9f14d918466cf89fe88e71a1c10185cd0ae617c4305889b109e417c4478d63234a0aec4c4434392ee080c028834315790e1e1e09066868717342f885730686182a101c051040643ac55e868909c6180c239867284070e1c0e183870c021a24343857300a2180c06386110f3a080c2d086571731184634486108d23421481a468d8c020fac85b450d8a1a422a344c2bd15151436131803d21090e1e1c386030d0e15cc271805108e50e1e1c386830b9a143434341d188220742239c79908e50e1e34186870b9a0acc1c3468780a22af2341c2b700a22af42e6857309c617c4304888f1ac626e48368a468ce71734286c5f10ae6182c44888cd0d05033630083eb220e3a7c79881b3077e495c7c882ab01990c7e1ea831e89531e6486a4387935619fc51c41b9835a13d488a81b9020a0e1a246c68b05b1122e13383e088ff15cc919430586b60e020f6c2c706ce07b41819127060911ce65d8caf0b4a1684239847f091a122c22085031946325c58b8cbf0ce601d477d91ec863f0d5c18f43878a1a0e1c254462f820e18ba341ca8d1efe284a340c169204e30a233fc3d9250501460288aaa82fb0f4c1624175875617442f983d302fa182c9198175199d191603a8357031118ae896860e8b5723f47e488e08167179c7ef828080a30144315923d09c618ac0289147016615442d540b389b6191405880b310e519161748551142918ae315864511e1198633086651f05191602885f30c56136c3c987990aa2138c32289008ca70ea4942432d89c60cb2322c32d124d18ae315879309b60142315c55100a218ac27184db0f32265405880b3138918ae2e685f309c618344478d630be636b4028824314f1083e107825a87c30f847124183856e01420bec3ab030619147f387eb02fa45ea0c1cd4d075619140c18fe68aff1e6426d455fa4c60d7472a450f931207944ca42e98bfa0cba14dc3df0bfa077478281b3077e1e74928878d05561d841d18147066d09561ea829a80a3291c02882550b92173434042559556014432987930c56157c95685ef0bfa080c56f83df0f1a1d846dd857f028e095439b89771fca1fbc236882d123e143c53b82e914c5157e95685ef0bfa080c3c985510cda28a4480894b0a1f138c05781050abe06e42d885af0fe21fbc43588770a1d18ae0288551144e37b43158977038626e2315c25d0c561b14561450f896e143c35f867e8d034ab42e78ab68cff1cdc7c146539556138c32946778f4236ea059c5cd016519b648085791451194e3298a468ccf293c7bf8a068cc702c449546538ca6014433181c30aa217341f889931f3e26ea331c551018e01443d0865716f919764d7857d11e1196605780b11285195e0578df08cab45d473589168ca7138c02885fd0f3a2b7c3878cae8ca30ea41d68a2282eb05d435c410d87820432123c3d7048d191e3ca929080530fac01446458ba249522bfc7a10afd12d63cc84b485d30ec4174440185fa43f21a8c35108010e762b6927c80ab1a0402a40f787da03da08dc39d023504ce1ed81328c87154455e42558f4e095231ec3d318c518c61dc91d68c5f15cc77c462d846220e2315c3b524090e0e1188f38859717d491c42718ba21822137c5cb070508ee1e883d3133107ce2e781f2828f1e64122814683e70eb49194147878a01843a285b90ef61b5c6b0927b059501460288aaa81770eb41d58974812b17441d5923280a3138c0284061878a1d143be4051948e018404a8a8b0a3a1e4c02884f90bce0a0412286d704e212d431d8fa880a3014448f8dbb07a211ac236868f027e29e2028c8f1136a17346ad80bb22de179c11d82811ae224e435f8051132902ee6dd89a706aa182405d89bd0476383c49c922d133d02ee1e8889111361fb4427911712723d5c827899480c32a2c31585f307a601840f980bb0c1a223c44d8d63109e074c09e890720920f4c9308a4f028e0d2c51a826f146507ce0309171151607cc31540618c5a18ac54587991b7624640308a748c5b291c545862b0b9a07ca315c095136a025431589988c530f44314462b8b9a2a2c04a855107a226541d48d5b18e102ce1968f7f0d8a16c446940978b9a02ca04aca8b012a1e5404b8ac2812b2aac04a8a8b012e18ac501838b149118ae04a809715863e7c51346298d8a007a308ca271586364c4bb460586aa28422eac89b109e174e513812b87a244aa04bc0970f2636ec81e87610eba12d46b082810b8a11b4095409787d6025c3cc8245019232bc95787010b8902ce05991c28b8b0f143a5877a8b5b041452a420d875a0832209c413007d08061008a8c8b572b0c555838b144d08065418f9f142500e61008039006a488a1a2c5fd21c61d941a2459f87b648aa202c275080915fe377857e8b0f15dc4fc45838a56291a2bfc3df255d15a63bf877b0bce3f4a2b3c2dd1825) (q (ReplayFast.packedGroup 6 0x1d1c7f081488aaf173c92f454b878a4a8a28acea3160d135e6d88fd0803f007c53343fd8e421c742a5436f849e19c483b40a591220e7200fc0a5003e0fac88f42e18f32383a0c1c5e50fda23346c2903b1af6401407f80a90e6e1afc26b81338b8604ca052c0a5003d04ce2f282e10a6502963d086011e620fac84580a51d3e06cc3468133210a060c5838dd3077642546c180c9207a0ff41b7868b00e6156428a8b290dde0a7403591970caa2c742a98ca4803f007c545451d97d6313a28ac88d1e6112a6549857115010f8e2b6897a8733173c2e58f5515210d9e35d8fc8869313ac06f42cf89ca3f22114c419082e08a2166c56d14d1076634f903d20ee1bcc37f81d90e8e0b32165cfe511fd056e0ad8ebe84330fac1f1855704321d940b1834906ce145200fca4714ce0b2c254801e8597007c1658793078a09141cc42cb803e0b2c7d2864707a2462c21582cf0a3a31c427386b08c8f007c1658fa5078a191c28e42cb8596007a323c74d103914761c686b712ed0e362e884768533360c718413789f216340a981370532399200fc01f071a0fb4293801f07a2147432185f11586173c1d68647118e379c39b84e509c615b454e8aab21462ae228ec3d11a0e0fd4286c8490fda1434513906112ed14365188fd11305007e286851d07a21af455e85f11586173c1d688c7003e191c6f384dd09c61afc39b856b22222a8c8318aaa84df28c41378ac88d7b01447aa8e5322e51aee271891c8a1b14344bb46b98c062a8c2d28cba8a1b06cc35c855107d618042868e9e8d7314742e886b79ab2289a35ac84507391ace4328bed1f191ac62f88abc88ff17c41e783ad0f2a173c1aa847e8bb715f4943416583660fac064903d1e62059474f417f8bb605fa34fc7630ebe3f840ec41c18bca0702116c22d1789076626a8e01082e076234dc69f164633e41168cd48727146434d40fd872603f2352c00b000e05ba155c3cd0745059615581648d431c0c38b80c88d3f1a7c1138233165d1a7e68b822516a5146634f851909791a7e22b846308ca2cfa34ecb4922fe11445a0469ba35e2d1a34cc68b0c7d0b2e3cc8061078a03240a386f30595094636e8799048a4a8c12883910de61e2c34287228d2f2c9c94644cb8f32091481e80c90d16094225ac79905010e7e3cc84b484d71e6412281d104d50a9e1538f3084831ffc72340198dc217ac37c86fb04821bc47d48d9709f638bc3c380190a660e7c26546918bd6090436a907280730f2c2f78f85007117860d08559035512d67d18fd3091b091481b8faf0b6e04ea059c2450f3202ca1ccc147047102ce05984b5255e49ec3a1839884d709143cc82511b2e1b5c2f08d60847306cc79883eb207a032444f848c828f1e6411c814680c309143cc80611cbe1d8c1354687858e3c1a341c1130246004a059c58d09f202ca340c7f720c9178683982cc83af38ac2fb82b70bc2075a29ac535120919163aa8b9281073ec4041453b87fe2e320ebc53b03ad18be1dc8d868b8b0d4c48841c5a0e63972041c79f019240f41f581b30bf2178c0b9921909de42ec74f8f31038a156405a80828a9b0b1c18544bd9a6a350c22f8b48897741546f4928888e731545a582331a8d0d0e46f89130216242207bc0f7122907f605880af11b903c63d192030bf22b9c0d885e31b5207f490b881909761532002c0f100090b2e239903c84ab20d412a418786ba061c78540618f32091403081d18c66074204bc097155509ae3af90731ac21712082c10512aa041c4b741058206041452f41d18de64a320dccaaf144241344b94139a1de1912086c2b7147d025e028810d0f2606e425e8097157a15cc7c086d71f460cec12286030272496c340874482732af419d89b914ce0f4c09c91a4812f12f40dc810d00a209143c98097019240f486686f3157a074416583c50e8a1dec36b8d6120e609aa165c977144e299c523835b20b107462b980c90de6091436f8d95095209441a140978f2617343018d5b157a15cc31786831c1e496c574809712ee289c55c81d11fc9025e2e682cb1272265404b89bc8d0717344dc897714ce0f4c8df462f8ae609143018d711b2a179c2d0862f0e8a1b8c340c6f3251a1a02317c573026a2fdc4bb810314cd12f6086851d0371129e05a8f3083a31fac25387ee830f040c0c341b98372074454544738ece09ae06486ef219a40f41f581b30e561ccc6ca826b074507460e88687038604343c980c90de61bbc866903d07d606cc028847307760b6415e826b84d6227c34844738ae617c4271862e86871cdc1a141d1821a1e4c064903d0ebe1bcc86681b300a207441dd868d0979074634385730be2138c0e1862e837304343c985cd00a2180c3418abd0be215cc34b843103a2182434c8faf0b6e40dc122839b0ec611cc36b83cb04a206e234cc1690ce630a492d868883a301443418abd0ae617c42e684310c12223c6b181d113511a5e341852702191a5627185288d13014c1bc8c248ce7050c0a089a28373224443a87ed111e257c0dc8a86865f0efc19785b708e518be4bb924114cd129e43b81ad094d184615f8988856317347f287ed11220ac21a1c4e30be21734304834312f618bc4ab4343912221d43f6888f1e1606e453442038be24a02086c343021a07fc1a1810d040617340288abd0be215cc305888f1136) (ReplayFast.packedGroup 6 0x3dac74b801300fe3f8a099c123034e045c59a8308825f3dac2c6812f09ed045e2c98087034d015602a82d1056604b202ac05500e3025c48f4055822e0b44096813300aa15ac08b81490a963d540388aa309d6249c06f88e480e3052402a856b05a204b427c846f0dee17f4038875d0ec249ec16f86d2829311b402ac11705a204b402a81338f26170c15b89150f2a249a02ac11705a20154281854b029208dc7aa8133122a249c10a88e4858b1bdc2f285fd00e21d743b08fe120d649ec3a784171b7908561e986d48293045c0a44055822e01542a5821511e208dc48a8923124a012c4934215822e152c02a82d1025a0ba447886ed1229052602a88f0822f045c3c985c3046e149a08bc05505963d5410a81170ae60b440968149222219b42f983d307520b1412185628597085408b918b00aa15cc168812d029217cc0ba83d3058a0c920a4c1491381085608b823709a608dc08b85730af215f44b18a8f15262a04170848f152d045e16583030aae0b2c181817505a204b41b28f5510b2045c2e5854b1591045e0ba8365078647047de80cb014e045c2f9860b1136213c1e98ccf027a0c1c163821506960bec919881d072b0ea451843658a96260a192c95d048625fa183d24914210c0e11b8a8a859701544dc42c98a9626ea0a4c65d09d60522157c0510c520b2c47142a59fa225da13cc3b504f246a213dc5f1064909c626b827083fb17948e291cb09a213ec7f041d995ba1484184415da29e22420add055097637a4908920e8237113c69f40f9a24a0c2202ac2d1025a48f4168812d219a05742f8853705a204b402a809705661c8435d827b1eaa031c2d581fd16e1030662385431a710156168812d00aa1c8438e870d0e2e41ac30080c102b607646659149006e00d484940c18c060154168812d056e180438b870d0e3a0ad4159815d0a6e0df407c8f311d3e034415292951e02030487f884b154616942a983f681f30f9c1e18fbf2266046c16490ab026203e415742ad83e219aa02ac2d1025a057429b82910c0616848888f3101a60adc15a87210e3a0a9463682ad061e0dbc64d920700a90ab61be918113e5013608a8beb009909ee30185a1072908de16882b7025908a627c81b30bca484c24f822884230ab486d909883db08446b441df80d20dba0aec2d1025a2af4028815d03be15ac097846c83bf0b44096805102ba17fc1f38d6d01a207740ef80150016129414882d10dee1e443b0875d0ab215747f08cb3196a326c83581ed0cf249ec817841b03ee22d46468c571b6e377c67a81e908823bbc7b141ed8c9a193c6468deb18ad04be27c812e8267173c2e888e6825b247c096879303da0eec2cf813283070eec2cf41338176291c00f81ed025a04cc29b81690282036c0678ba0826704cc3c9853702d20f7c15f8efd204e269c6118988825b02ec0f68a47003e15cc1dd8537025a0f640a0867f0b521f943ad818307b60b1c1b286c7249e3934738806702ce06d4181827b046e0c1a0c1c12d0a6e05a433f85d10b9e060c9128f551305060e33f85cb0b9e05042b985370c061684625879d159104b6096813386ca0f6c88c412d857a0e6404b91b90f4204b436182031122271429b8169012e180c61686b9028613ac0c1892c825b0afc3d0853702d2025c8dc85730c0604b44e285cf0406264c44883b7119a1dc43b987370d7e04cc83e85a501262d3a1ccc5370c0616842b987a101b614ac5f441ed923e02ec523801f03da18bc04b41ed8df20e641e881ed0cfe41042e78d63108e04ac82f92ab08fe3d5415d85d488ff0aec36441ed8df20e641e885730be207b47aa86c30406226c427905f0ce2490c15d898a83db1be41cc83d10ae6025c2f886bd0406224444d87ed10ea213c82f86711abe07b492189be83db0f0488b893b125211fc0f6892c8ce31be43388399935619fc1cc84348df3152c04b46ed8aae249a364c3d92082358c44788470cfe0e742e7918d025628aa363c0ff07b217c429b867f028216a488587e506961d6c6748e3b1bf502ee55e86c70176291c2a885fd20961ba4328c3d90be6431c06787fd104e391c513414980a215ac8b781490cb918a604b891a81772af405d81470a4d02ee3148a470176174e2e686d0817718a45458a470ba619440a38a470be602ec6b346518c8617cc36486511acd1b561dc85f31fd6333c3058db100091b4627183f08c53007c52385d30da218a436a46e39ab648ca314c551136a18a44ca46d5828e2712368c01f13551b267d280508ba72af431785d28c631394294462f8f26170c29345d5920605d44a645d3948e1b1c54581470baa18bc321817107b2146c364856b0ba613e42f281270a5e1cdc8348ac28ba7146c68383d90be61b440ea8d4b12ee174c42486310fda001455d46d19a0e17cc3fc8d630fda2334423888f025628c460f894b0fce28a2364cd071cad18be43285d5828e190c36484f90bca3d5428d85d50ad625dc51381750256248431788488d931a7c23685d58be6175430546c7803e26e2361c5cf0ba224ea360c5d10b9624da35ec5cf0b9626fa318c63115851ade2ab89788d3f173c2e58aba8ce30f44895899480970eb42e7856d1cad001602580050375195634181aa8633281417a83192461191e8dc80968b870f14126443384760fd20a4c5e5081613e4898843308de))) (q (q (ReplayFast.packedGroup 6 0x3e941b88abd06d20d2c17080738be201cc04a842f0c16223c6b1906514dd02562f883d301de0e0404a884d0d6a256a039c6c10c16226c42783810225018e02a801506e20da41a58013157a27cc0318f550a36045c0398a8a822f24e44d5811591ea2652089c92f131d03be8328d630d99013602a837106960134075c69f151601fe2f98bf4809b01541b483710026356c02640738702434c53c4063957a018c035c56d1571018e34f85f1009a182c447889b1ac6213c832806314dd013635e860b1136213c03189aa809725dc1548a8a802b0054026804a80cf0b1c0aa806b0d0501361e280550356048c0898d790352004c37b8061028e1e642a591b7009a32ec2468073084a278a025c2b7009501360b7811500ce1472025c07f00aa00540d58123022635e40d48013009617f426d87910e3a1c8419e807321fe481c24c89e680972af40b780670096045438e804c80ff015400a81ab1af206a41f48013058e05540bc8683157a06dc13384010dee012c6278e5b067a1c74703404b93ea26244fc804b13b901ae0db848a80c701ac1c040158ad6004c02a8063002a0644097807f01d6166407791e3026644ec38e86a3206d03ae02a8013025e03ac3529121022e1c745f590371f860c22075cf8d10ca466c8a2816e80ff004c1f4805500c600540c8812f04f6448409e86f70ad60b1c343814900fe16640778341029a25ac305888f1ac603ac72d90ff067a1e442de85b70b8214cc17f82a280ff09ec09e856b0c0625f42ce860b026e01fa0a4c6f722761c743898faf073616fc13441379cb643fc56e833d0a4a11f47034133822a1592097c5fd0bc21e4208bc97d027a09ec08a860b00ff223c6b1807e822b396c87f806702de08740058c0881df147c0ec40eb930a352c4ed407f93ba352c4c440638ad6004c02a83c5028e1e64170854b04f63ebc81b848d0b6e1a4c342811513ca182c6c08148802b1bdc2b5801300aa44840d0807f002a1c7438f87131d4a3ebc4118c87185a32bc2ad8abd1f7605140318430802b015408f8127002605c430180150b3a17f426d87910e4239840758e5b0aa62c3c64c8ca71dfe3152075c2fd05de2b7416590ff15c20a8a00ac97d01fe15ac2c9827b0c1622443f680151cb627d46c28940802b164c37b90a91c1a2b7431990910f2246dc2db85bf0e42134400a80c719a101fe02a811f024e25f407f8013058e05e40aa8e3d04f61a0c14f860b036e0f8444883a50fda06ec4b18e57127101ae7dd835300c7155c53f40158b263ba424a40139e62451c10a8055002a0074840860107ce2f6c03680cb01a21a0c0098153043201fc08b8761010a00ac018802f1e9e06648798133220a36e432f84d9219a03bc2a989e70b0e03aa009c015210201540688683042a007430083e717b6018c19f80852122004c6dc82490611018e55e80152102015406886830196085400e860107ce2f6c03680632122084479e83090e5636e43788f6b019242ac76f829d005600c4790806b01df2a641fe406b93ce154c2b880ea80c742e402a401d832a3a7a00ac60107ce06cc02a813703da00547d283c31f1a071c7e7811f042a46f474f83f9035642441279185006a0dcc6dc833d22ee0c2c16c8f03053a03bc58282ca802b451c798805503de0dcc15b8215026e07b41f380d101a63ab434180151ed642ac00e8063025e13e406384130331018e1a586012122093c01f890f0d46377418e403f957a072c01f8b1d0ae2146c2548a1911ea25a201fc1cb0c064aac2a982df0ae2056c8bf841909e1007617c801c802b01ac0f782d100aa0c0c03f82b7042a1d743b081f712fa034c068868306e63ab4065834b026e005421d803f163a130c8b58a1711ea0e0451888490fda23340dd8d7b0a12289201fc55305be0a742c3917e802b005410a86f7219a0d2c148840f018e00fc20a927b1b721abc38b829d05d6018c34d864b03d610c41c08849099e13220f5cc5508e62e1413981eb100622cc375866f0cf63442175c97d05d610c42648d07070221243f68d4f03790bae4be850d13960e04461896283ef0f9c0d982f305d607dc84f430380d60adc10a8055026e07bc1278abd12fa0dcc756834b06060a7424c83070ae245fc58e8552860f0b7c58e856d15410c0e10a8055026e07bc127837315ba0bee0ad849715390b7e4ed89c711ea24f20f7c055026e3cc406880d30ca907b6163815106d2055481a81ab01a21a0a09bc60107ce015479890cf026e3e941e181c71f9e35dc3598b1f042904de02a90b9228e085430083e700aa433c79882df026e46f486e872b0ece243c0f64137826e01fc0f790dd1f86375216fd147042a015479880d301a21a0c065860107ce433c2b5821105be0c2439582fb21221d9c6dc890f1ed6147c2cc8b192156344c2a980a91f890bee7988211042a18041f390cf0b2616343b085551cf236e458c8665053a0b2a16fc06b056e0b7c02a8f3101a60dbc56e909b0c06451c2b590cd06061664390871709aa0bec448889b0fda213c8c18d0707ea0f3c53c43038b3a0a7424a41498292224216fcadd00aa0adc10a856b0b2601fc3ae87610aaa07dc378863f05be1ab406487210da60b2c17d889111361fb44279183208a29e217dca990c1d0b2e2a9929b13cd0856300879082931fb44e58fd1128101fe27f84f68027) (ReplayFast.packedGroup 6 0x4aac03940a7812200141e682151e620fac0d98e9f066e0a82048cf31007e180403f81b30bce09143cc84cb019240f436b868b016a2f1a01fc03f1d3e052c30083eb220e01fc0d98091022213ec3d09022812300fc74f807f0bca0fac30081b30322024475190bb0b8e144c27d85111e3a408c38a84d8812342cc01fc07f0c020fac048803f01fa3cc2048cfb3014e42ea01fc3eb0c0201fc002814d007e13742728117153a102c04886d902460c4c720890f03f9048e240903c822f166454e403f807e00140a683cd026212ca01fc005029a0f341f5860100fe045c10a824f219a048c81a80d101a6049409784c10e5638fc7b48777056a02440a491c71c8606ac1a58ef3007d045e002814d157a17c403f856b1e6203440698215024a183c08b888e829b044c03f414989b2371209bc3cd026304c474f4133a27209d4595413187d606cc19b86ce825f1794297853109fa10640984123836605440a7833721220e8c7208267024a0cd474b411790f63a7c3ad85e5027a054474b8545212210642798e410a65044e36e84ca822317942e384a1038103f607e858d09f217fc0a985610bca066403280d9081613ac85240fd8b1a13e42ff81530ac20f9c6fb819900ca034407e40918b32024207ec125226903be6248d450a7e34f203fc11100fe02f407790b90226045c5258aaf038603f208bc1ff1591044e088807f03fe02f40778e9f027a42e45648aaf14ee070c08988cb105e08543ad8871150d044e7bf8a28822303bc0028a6281fb2a1c53b834d041a28a2077c07f017a42e47e780ef157a07fc0e1856d0be2172c00280fd040228342668de681fb15b42f88a3d14060bb452440ef9d3e04f47e78abd042a1d6c6c487bb11260e7205ece9f02960fac30091071f9e06cc2f680a71d4602f40ef85c71e463b3c0c8818d207a41dc3858705093211d2053c83d014e052c1868e96814f0f9c0ed81dd0222009c2de80fc80ff2ae403f80a720b62a2a053c9770756029c00f84bf22a5029e4bb807f02a63cc40538a2722a61fb442481570b9623d41a5834514f1029e2e580050486282c6ab83cf14a102560028a0a80ff001455e85f10ada0e7444887ed12ee454c7e68a0a80e736cc303404b800a255a009c3eb1d3e18040d985eb228e46ec751872c800b012c0538095000a012c16880130176007c03f80731271019e0338de680e727146c989b50be201ca03fc2d100fe001604a80ef0a360012077c04b014f410c02a400585a2004c05d80ef012a291c0028ac3076e17c40758d6712c5001616880130176029c2b88095148e0f6402a804b024e140c2f88171022e0012053c0550096410c05340ef812a012c168805505e2004c05d80ef0a360eec52383d9024e140c2f8817102263d8439b800501d6260c8d587f720d90016518894b077200146bd411385e2044c07589768227146c2b88113022f286439b86d120f62882077c05500960bc4053c0950a3603ba04ac2e100970b4402a8013003e02ec2f88095014e012c49c8865132a271419689b480970b4402a80a7022e025400980bb148e012c0774117a14e25f2025c537009600542b688651bda2aba077c01322ca291a053c09500aa3e9423b82d1002602ec29b809500aa3e9402580a7148e17c4305889b109e03bc095895e81df025402a8fa51289029e5ec8054812b0b4400980bb0be214dc00f80a7012903ae141906c814f0b440098a47017617440359164812b461c7e682d100ff004c00f899480270ad400940739f9a019e2b58571138a0d244d74005919623546b187f303a6358c00281d480c70ea472b401380c60b8402a80631f4a0adc009404b87c625fa00ac0ef1459004e0258015002601548c386c100fe025200ac05500c63e9400a814700c5005602a801500c60f140338013014e17cc0758fcd056e2af4039895d12820d4c4b140eb814e015400a8063078a019c55e80eb111e358c8328a1081d7411c1ce894680cf0b1c1b48066814f004c0538abd0be203aa089c94b146228443408d7a81df15b451440eb9f9a24e2053c0131329018e15b80631515019e0339140812b0adc4d5406380c63d54075809500c600540778abd0d3e015427f85f307a6044c51883a92492476442384e51ac60754065842b014e3b7c54f411380aa0124432842a81df01542b68a2915920e2c4328aae81d70fb4009806300aa2194075409580c63d5404a83d30be6155c1374063887a018c1f6801300aa1b0c077807f87da01fc08b40ef8ad601548c38127138a03bc49c89950696430c39b90b080ff05e47dd4063812a0aa435b404d8cc624cc4c8401580aa00541b88a8b00aa01347d2843d00aa018c02684e71f4a00541b8834b00261b0408b404d80aa00541b483710696004c026856b00fe047c6c088650346172409e80eb022629bc21889f6822717cc31e83ad072903ae4da89c513560e2c4ca407f80fe013402a801506e20d2c54585f30ad6341c897863d109204f43f681a301fe35344bb407f80aa00541b8834b002603ba026c055002a0dc41a5809501d636047aa85c900fe01344ee40eb80c6015407581270b1a2c4416280c716e603941fb40eb812a015400a8371069603aa04ac0131371018e02a801506d20dc41a58013157a018c7d2809501de0b842b683e322c2091c53d40ef9272174408b409580aa)) (q (ReplayFast.packedGroup 6 0x3a40468e871d463692074c42b1be603a43e687cf10421fb47238359129502fe3c9809101921ba481e868b0eb6149c19d90cd0a6e42443b3872b2376365405f8121148d02fe3458601036609142f384a7178d02463c98091157a136c523879301222af46dd83a7137229e41a685168123356c29382d10f260494095807f84d601fc5238ab90dee02c4048856d017e289c1e584dd04e225da095c527024a09ac3c98d5b13722ae486385cb0ada1fe429487ed0856454c9178976824b26e402c8a78824317c40908a77141e29cc4ac856d056104861a681210572212409e87ed206a032c1808a1b21a22512091c34f05ed04861d3913c822f0b948da4111858609740f28205069e2bcc1c7410b83ca09743b483d505860d3c13b876f071d03f62b6887881e706bc488890705860f5c49389010ed2457a066c343019a16b206fc055121a180c2d09111026a248c0858bf6819b040c0838960817f0f94122878f0d2e4a342db86d70ef102ee1ad83d103e502de49c923f12c502d61ef87a7077e489c36f8d950b6e15a492540b187921b7c3cc85690121028e0688ab281330a9c066409782e2191a04ac56b0a3102463cc848c80ff18e40e8407385a204b2032c2d10175012e0b88096807f148c0c2403589c63f1c8864019944e006401f80730be610ac7e44019807e00d402580192372166427580df158500fe0398019006a0bc401f80650be60cb44b94065806a012c275803f076e16642e7817711aa1fcc00c82f10549012e54e8073009617cc167404b803200d41788969007e173c0398019006a0bc427283f100830adc4a9403f807e0afc00c403f803200d41788983003200d4178800512ae00d400c83bf0f4e0bc48dc80051e9a031c4a08df303ca2e0a01ac035144d00e61d88094806b006401a8039007e1e8415b80db017e2f0a01fc09100730064002803f0072012c03f8a6715861cfc7bc88cb11a2358c416806524ea0102032c019006a001403289a700c61842032c3bd0b260dac7a282bf0e42101c0328f490a1e10ac62a407f80fe02647bc88d50fe60a9204cc039158501fe0028a66809700e400c8035000a2af402580a70ada172c4cf91650081012e2b685cb138a45940254065907a36ac05b84028073006401a83bf0f4e46e403f8da1057e0adc7a28099228a085c01c84c5178500e60028039133e143c4c4899900ca269a03fc01923721e9c0638df316f900fe54e80190b9615dc01f86310081012e15b8a4e80830adc523403f800a00fc2728577006a27144cf8d5b008100fe2728577003200fc2e58cf71b4203fc05480fd009617cc3188607112a1f447e082bf23720adc4e6404b803200fc67b80ff1b4202a407e8035237226d201fc019006a001401f8577098626bc05185f31f9246e454c403f800a02c405180b10b961394315803f0be6012c020807e8163172c00c8035016a46e40588fcd0c5617cc13240b1a37224c415b80b0816b00642e587a7237202d4272862b018e37cc29d8972816b46e43d38661083902562e5810b012902c64a7896707e1028e52d829712d102562f9815d0c1501fe2f9897d13062b247e5915280cb081466b401980322a2a031c3af03ca028a00cc01900ca17cc2e68063243a0e9c1e98c6a80c7018c04a401980c60064510406580ca018e031865301e5018e0798035016a03cc2e68063075201fc01a85ef079602c427181111092213442088450c1a16c425b86bf254104462bf843281fb173426f83ff0aee03f444886070b6216bc0f340fd908221d42d940f380322aaa031c0630ca601ca05ac38b1389018e00c8ab300c6006401a89b507a62adc21588c680c701fc7be8abd003203cc55880b500d6018a079cabd01e617341d480b50be603f4031856d1ace290a07ec07f079600141cf40f3816a0064559801901a211ac03140d18ada2aba05ac0351382001401a807f0032461c21685f10c16224444d88cd109e02d44e28035000a17bc1e5899f02ae04ac33340b59efe307c204899a80330064545404986da083a00cca2700fe0ea403985f32492359c423884d1ac621140688019016a012200cc0f3158615ac09083cb045e1b8455e90650ae229e45238a9d07ca00643489071226903ce30784dd09ca09440798a9e81a301cc9248849119a001406880d994ce3de455c40d180fe4a9456140b589ca03cc54e40a7a43e0e72051c34f05cd01fe03f8a8a812300d44de407f92ee0aa4039c0351371019601a8994807f24e401ac03f085600d43d0807f007e0bc414e80c7014d00d61f5860100fe01cc9548073006a0fac300807f036600140488f3102a63a2c27c856102c2360c10d8065047e09d406c92130146179c1554091812200141e680731e62456c85c83eb036604cc25940a79be62e52039cfcf0c021e4479880d300fe03440929147000a00d403990b9237a42440188e410a6101ce79880d300fe034409280350356001485c82b506ed00d601f807f1e6200d414c8fb300fe00fc2cc8a99007e01fc2cc8091006a00747988073000a04da039c60309e218040d9903d20ee1c1478d80b5153a380c94d4035812201fc2c68abd0be218041f590cf0b323cc400e856b007e06cc002821501a2034c3ad80a71f6617a46bb8e9f237a0fe401a9091027a00dc2518e41178e043c487869309e6096c58c854513be) (ReplayFast.packedGroup 6 0x2a8c26e8fe7109223340bb8ac480e3004c8ce405789f208a4087404d836617f458382292396015c6e24047808e17f401a8ac300ca0d6c00980d70b9e012c2a8804d03660fac74f80550bca13e458384a11d4608a410a85590a5a471402bc0ff0e6e08f202aca2911ea25ea026c0470aa200d4561806506b6173c4bb801302ea0452023c035158601942e78013002a2af42f8857324f202dc10180bb1d3e224c4a9813d01ba057c15a8940806b247c02682b3009a0b44038860107d601540328ac3002601342a88abd0be2173c1368073008e254c01a8a3e808f0f44023805680e70194561804d0aa22af413684a5148e015e2f883b30b9e1da400983d11b3e211c424884d1eea41a44638de70fda1cf439c8977035a47340de810902020b5c05580e501c21ed412f86cb115a127444e87ad0b6a10a4103853900ad01c60328013158601342a88abd014e01c46e58a4b008626f2038c0651586004c0268551157a08ec0398071008624e486f89b480e708ec00980a7076601c40218067137901c600984b880cf17c42e780130086019c49c406b950a174c4d54065802a2a2a030c5cf002645941f8856b05a612a202acd77004e12ca026c0130083006448f4015802a01048dc807080830af415b801500821e8405a8289009a291c02a8f8f0dd2267c03f8a0880ab242c0098abd14da173c33f899c809b005402087a1016a0a241ef804d1b763e3c2fe86e90f1a1d6c48f8d5b00aa28d4146899880ab356c4dc807f051a2842026cabd123e291c00989b91586173c33f4041816a01048dc804b002a247a020c7a1008200544bb90cd003e004c0268abd00a2247c7ec87ed0fea224446b85db153a2b0c24780d8809b004c93c891e80830adc3d0801301b6160c5e1401580260af400c4013802602344dc40138f2603a412280150aa23d5c1438d950dbe1b9455e85b70b92179c7d78a4700261d1437987890d0a1c8c26e80a30a51004e00980f3059a1a5200ac0e90166152c2158793002a03a4059903709b6018402a8e0f0a961d6c7d28abd00d64624020401581d2032c3c98a4724ea1fe440d80970a96383c0a3806500e6005408f8f8124461afc05487bd09c62a146698a20802b49d43fc87ed002a138c0dc4015a31249d46b1888f0be6013430480eb0029025e0098a4724ea1fe43f680e9012e37b47e880f3254a255a079c01314c103a60658526808317cc3048041112225741958a1081470f8c1a380a2819702cc05ad121046d02ce0098a66812f004c505408d80261e4c866801e804f06cc1e39107023a009c202407fa4ea033c1ec824080830f5c0a2804080c7016c0b340418fca16a4347401380260af400982bf0f2601048668a4700c61e4c02080c90dd240f43ad8013038601fc3c9804101921ba481e875b1d3e3cc409e80cb011901fe4a5894100fe2572046ca27015a06fc53c40638f2601048668a47002601040e18977144e17440098677157a010485c879301921ba47e8891f13e61fac2b9882100c501fe12a812280c7040c12e83b106ba07940c390bd022d01368c485290ada46c46f68946808326e4168801300c6025c3c9804100fe247a020c063009a01040468013157a0ba45234041811a004c02082d1002602cc8dc85d11a9e0d643f58d630123419453c408d85a2004c059809723721e4c046807f120237b448e408d8be6431c3fc87ed05a2004c05980972372024404682ae8167154405a40918be6431c3fe88270ff21fb41ec80cf002646e43c9808d012213240598f8f0dd2391c4a540b384161ef2048c5d106b24a747e89153041602cc50e408d811a13246f987bc811b17cc86387f90fda03ac94e8a2080ff09141df85ef1f463e041788fd30e0604ec926404d8026018c04b86030cee09ac19780db009a444429a85a1176d013600980630cee09ec13591b90f260dac1f782bd231201fc8c3804d011a0d6449a408d8fda2244206860880ff1e4c00991b904d60dac1f782bd065e19dc046895306320b4403f408d811a082c17a87bc811b431c6b1888f0ff21fb48c4808d09920f8c304408d876240e407591531439018e00982b71372004c03182bd148e17cc86387f90fda0a94513406380260adc0098063011a0afc33b8abd04f626e452390c70ff60374074891e811b004c15f879300260f7c04685fd0f1a1d6c03180511f1e1ba404880db05a20dec77e870f0e12420c4dc85f30ca228d414683510a6a209447d408d80c6024400982bf157a004c1ef87931dfa0234079906524ea28d2079c7f90ff603cc06e80e98ae605040af89f2811b02344cb40638122004c06d83bd07be0b443c983ef05e20dd41b58f491dfa018c7c78709137213145d689f280c70b443aa80db157a09ec4dc80e9146a274483287f91496281c527882b0e7e018a074c1af218e0f6406787f915a62efc5d582e305aa2e748af819d002a2eda048c2bd0025023604689a50ae60b0c0a1898702720c7a046c0db0a6a23cc47488ed11d60ecc1028ad50215004e545852705a21e4c0468dbb157a1ac403f87930122149c19d808d1e62032c135838d1b762af406486e907a2048400980e882431e4c19d80bf9b2a1cdc4bb80fd157102363c98091219a291c293879301220cec05f8abd019240f4345875d1ac20a041c68f310c8643346c18e430196091437483eb07a2)))) (q (q (q (ReplayFast.packedGroup 6 0x126c54e40d78962346a06ac58f0069034e7d880348143028405285c51229028605088fa81a3038c0708af680f701ec54e40b5893202d454e409f81462e1c2558b888107125404f8a9c807f15242d78546801f00fc041400d886e18ec31c8439001a003c28040cd83ae0a2a05dcab914ce1cfc56140b98f56010205bcd83103d02d605a80b9016e02ec5a140cb93fe27e439f89d2817f217c310407d8a0e01f205ec0bd16062f5c1128bce817b02f457f822715f902f6119822c817702e42268b4c817302d405b846308962d1205bc46708ca046a05ac69d22fe11a42298d3a816711ec78b40b18b722f42050c0a113b902ae1e0854c802f39a400b8422807b0df401e837e815334241138064814f0e4486b409f813e4a6c8848b90814b0d7c1ab8a6e8147347469184ad171502861af835513b1027e94d809f08b6110c5a2409f967e113c698409d9cc23c3c92e409b8b7630ea04bc4791f41007e15b801e812b313c7f48e5a811b1964056895081170f64067824120d901fe2448e1a80fb11746d1885080e7033c1ec8fb7216a391a002c005156901c6002858080d700142c24061800a1e5a02cc355027e0f4c06781ce80af015c02c8061044e310429f8d1e80cf08c41158cd480cb345c67c82231a510186680853f1879016669382271a09015e66e832719b501562fc862500fa188a029c79f1b7501460028980809b178c37a4025804a00d2025c0a10189011e2638ebc80870e4c04a8043097a116c69b404388ce464a012c5e3002a009455e40418b36022a00ac0351f62005201cc00513f9009e0028a2e802b005401a8fa71466006601a80f1006a00fc01a85e31f4e00541c485f914da00e401383ad07a2178c7d38d5d0152267c2fa80cf003249143c981fa80733e9c52b40279f0e009c3c98623133e298450584dd019e026a013c3ad0032266c7cf898c803317d46b34015802a00fc0028a4d000a010401c876d002a0b4485c860107d600643c9903d2176009c7d98a2f017a02e412e8774803300141f682d1217229f41f5860107a21f4c95480188083001400a81c3152900e601c8015007f3a7c79880330052064404e8d548073005400281ff159500564dc8035002a1db416880330b2e036c3aa84c5177e1cfc55c4035800a2afa00fc0051499005600a8a4f007200145268015807e271400a8035007e0f441d3801e807f00d401cc2d1007d00d60028acb002a00144e183cb0bde0e9c2fa8d6720da1e4c3fc824d1f0235c440d86bf000a2ad47a58a2e803f17d46b3906d00b21e4c3fe8827019e178c53f85f907ca1e3c31186e909ba391c9229179146100660028ac6802b006400f91b90029007e54b8019000a072454a4019803e006401a8015800a005201ac3bd0362368467b8fd70f4e03147d18f45013e03d200cca8d05a200fc00c401f857a3d5c5464019800a2a2200ac0f11581004e56580058032004c01a8005003e004c01a80050566004c01a80050aa2190c52380150072357c2a5804100860f442f886c300260eb46f38067230d010e0208035059200e2020c013006a001401c8d5f0a96005452380430552260a01cca47002a00e402189b88073291c00a8013006a001401c89c5136a3d5c0f089388073004c01a80050c86174c93a8d63111e0e7455b82e1155d00565238013006a001400a85510082357c2a58435007226ac4b1916500c24582020ca47002a004c03540398026005454b87990a09007e159801e806b299c00cc019009600d40208113006a006401c8041002a012c0238abd0dba12d2023c01324f202da020c01902e200e401a82d1002604d41c6804706b6013402a81070081013600c80730095011e1688039003205c409a8015006a004c4b180cd00831e645ff4039803201c40254019806a00e402381130082011c009804d157a17c4032801912020d9c472404780720b4400a801300820e34023805100e6006448088e511ea3a7c02b816300a501ce1c2803480a30104009804d00a2006402bc0df11c901460268abd006a1e6405f4047802624544b18a8f0032454c32187ed014901060288039802600e4020804700ae019601a85e7050d011e01a80390bce0054009807f1229010600980651abe010201cc015002601cc01c80470aa2015e00c88f105522392023c01500e600e401a80570bd6004c55e804711ca01fe1438018808f004c06f80191b1e1cdc07e82a9137900e60098915008e00e2039c05700e34a9401a4057806a0b4400a8013009a11ac55e85f100ca00e41d38057016208ec1fa8de7109203441b183e28073004c4b189ab151e458401c4065806a01947ab805680cb005400989151eae006202bc013003224044788653123901460ff8034809b004c02880478aa2006201ac035008e2b0c00980d700e201cc03f821504862ae4009804b00fe01941ad86010b9e06c40b8860309f22c1c250804d0b164a3c81a80d300ae1cdc06a8a7880ff004c06b81b115720fac3008515009501ce00980351586173c55e82031136213c182806480e300d456183b30026035c038806506b601cc1218d5b1372004c0be8a7880e7173c009823b07e6212446687710e6e1b8c02581710afa01cc8988a4b008645ba039ca3b008626ba038c013006a2b0c06b83b300ca0d6c13d80710b9e004c02581710406082430689c10ad6) (ReplayFast.packedGroup 6 0xd20b9c1730069064e0cb8034831f063c01a4029805200d2022c0450069008e01180348323313401a418ba53200d20c3d0150069061627480348307397401a417da01200d20bdce4f006905e6768803482ef3d4401a41759cd200d20b7ce51006905b62fb803482d7185401a41678c2600d20b2c5890069058e2cb803482c3165401a415f8bba00d20aec79f0069056e2fc803482b31e6c01a415789da00d20aac6250069054e311803482a3188401a414f8c3e00d20a4c61d006904a630d80348247185c01a40f78bc600d2078c5df0069039e64c80fd19390376089811b194d033e60c809f020902a607a80f6812f1d3c0a7406789ea15bc0bd40658152019c03240339b761c8401940538b2200d2026c1230226039459c403382b21d9404b80348033034c01a80cf01e22a2c06580350f3e033c00c891f006601340298abd0b4605048d28f550ff60374073835b14cd0136067803509da1e7c00c891f01e207340658493009a00640e68f551ea22af40b481410d11013648f807701b60c442c18afb17622ebc049825906f22ee4026810b025210fc5d940cf800a073401a84ed09ba033c2088a8312be17644618a130f4a0c6c54640cf9556291c06790d912ed04e62ee85970271003e7c3800e828f166c48f40a98152338a0a2c5dd0b2a1484288851f2225050e03b8b0882430484645411d862e0002087c10f1a662cec08e8d2c821f050c099810f1a71050e5a08109168d0486587810f1931047e5858117191104460a180e6821b2c2c0928b1281af04ac647409181222af2051c71d016901ee1af807a813f028c06b809e80eb01d458740ad962602b45884027828a18640a48026819b03340868c8f020e3272086c125022a3222077cc7b18f2042c64040e7824201dc0c440d983be092c1b740cd9932322c0858ca6819713bc01a40619e6e018441f88a681831bbc19040b981de03042a0853d188502de16d8c1c815b04bc585409981322f7c5f1810b17cd026604c8bdd025e2f9204cc10902362f8200ac015157901d66538131191501460288074811b0714377925880eb2c2c589810b161901ce09e803b067101460288c8f021e3272028c11f02623222020c6331db500e60038422804f323c0a38cb0803f107c0414005800a004e7c38034800b00e402080ad000a0af400985d7003e195c013825d0d8a09e402840138082004a01cc039057a0262020c03907ba0af400280ad0cae031c15f87ab0bf64754066910700e6023481f86250bba01d405b80b903c6036491b804101962de43aa86e70306013c94a91a681971cdc06583bb030605ac8f4907881b304b403b891f1f32039a05cc2bd000a02b40638657011a02e40968b7081730afc15e8005015a031c3d580390cae02348ea8e2b246e01045b48add009e3824414827f252a0eec83340b78cae2bd203ac039000a0af405680c70cae01cc03a8af4811b13bc00282bd015a031c32b82bf02a202e448f40739c560adc15f807309de02da039d1d5057e38ac3d582b70c4a06546e74039857a02b40638005056e0afc04680db00e62b9c01c407381b2195c37487030e1e2d745ad84af139e24fc4c380731391039e0658644811b039c056808c81cf00d403a87ab057a00140568657018e0adc15f80b9123e054457a84ef2296440c3128b570b2a033c4de912516be24d203ac7ab00ea01e4020891e815b03c401a40198bc6055a002c019123e043415e82b7057e00144f48a1b00ea0444063896d076a02b407389b11c56373c57a411193d2070c6d480db1362033c0a94019800a0afc4f4810d0f56006415e82b7057e05547ad80231c5603341ee82951b063e640fc896d143629cc5538aad14ba06b41da83d50e7e04420aac2b701b626c415e810d0f56006406380cf12da286c0568b568033178c00c815482af00540aacf651579054e0b8807502da2bea073c0cf01ce1cd43e685a71ebd02360a9891f057a0adc04680c7003e1eac15f815109de48dc48f89cf00ea2bd46e7914b1c562d5c031832316ca05044cb41538172007a0a8c171012601dc57a40b9857a02e43d58ae724063e1c384870f1be6031c5ba862516e204547308b6e80f7038c03d818a829f1cac34c413f8d163a1a09dc137027600c401a819f027d04ee0cf8035026e064c3cf81390c4a04ec78b871f027904de09b8034829b11e47b2414b97f6142a09ec13d193a32c40848c8e82930524092812f1949052664680fd1915051e0728ca6828b32ec64b812f197d04fe94c841f0bba04e209ec13d023604bc644413d9936042c646413b8b7211e47a7921a827317e43cf8620826f1e7c02041358bba4822035c44100d504ce22f8a9c8263118454e412f88ba2a7203cc079153904b62708a9c8257116c54e412588b22a72091c465153904862ba8a9c823f115454e411d88a62a7208dc4511539045e2278a9c822b113454e411388962a72087c4491539042e2238a9c8213111454e410788862a72081c469153904062338a9c81fb118c54e40978b22025a04cc29b0131037e24280de81eb05c42af40198522006203fc65b00fd03ce11c816481d71e7c92e40e99e2e33ac02140e588ae2a72071c57b1539037e48f859700dd03664c380cf139d02fe2fb80be80ef01dc54e408d811a195c50040178c4e005a068cb3301a22c045ac40438086)) (q (ReplayFast.packedGroup 6 0x1f448368091148e01244f9807901d9005e0ae8182800f001c00e8155002e04ec0514017800233ac78b8001003a05540128043002e1c5c0c8401780820602003c01d0036005c00f8001195610e421b8ceb1e2e3d1c00386330576096c0d38423024e391200fc01d00a600740de40178036000400e80e9009a095c00b401b803a000400f80e90036007e00f8001003a2af4015802d1bc2008401380b5006249cc210808f24de199402d805d21c2019402b82dd025a2972016c01d031500ae00e800119563ac407e89f31632370c5c081271e8e069a010c12d13d9007e000801d02aa02c40ac801f005600b40d28199219200bc62a801b23461d44184802114cd006e00e801a805b3e7402f801a8057005c02181a900d237f200fc001003a2af400f803b005a00ac02581a8805b007404d8155004a00b45cf87111c01012e7a380b4805703f493680b91d5e014a00fc1ab0062432200ec15d0056058c025801d0052032400980090e12007a025c0d302f203c406d858300ea2ed2015c00119d6012a012c0130002005403580c3004a00ac76c4025804a01ac0b880df011201ac0008cea80d701ac012804b800200e4025406b819a01f40bc4025804a009c029c05301ba0202029c0e7193500960008015031601ca000c16d00a606540128137000201bc04c80530e4201aa04cc72102e901be0bb8001026e3784029927300de09843d88ebd22fa068c04e8df3014e02648b480ba814f2be45cb8103173502768be8ebd1bc2029c04ccbd50e1e01aa000c09d00a604dc038809d00a604dc04c8000813b1c7c0dd4099884e04f2044c0890241024e5b68b6f02162dd2042c005151501d60968aaa809702cc03a804b021901de5758ae3021604c457280b3159900860108c6480ab44fc6d39032806f057c01b871f02f100de0b181610126021403b8037161605940288b13024a0152042c163123d015603a81290139012e03a810101ad00de0b0816300aa00dc0b580a90252024c042804a806f05840b1891f00ee1444290805502d6058401b81630252024c0558099022a012e38e8b12806f057c0d88ec50232171c01b804a813305940b08acd161a2fcc6688037013102ae0b18161012601540948b0e815301dc03c88fa810b144429081b7083202140b28161159a2c3c04c811519a22fcc58640998a22057c2e3920d1e49015600285210a3e058c0b0809300aa247c6f0809906fe0df47aa80ab018e01dc6f98af480ab055c02a409982c60584049891f028a02a40a1405582ca058c0b080548113047c083812b1619002e0ab812302ce014c0b1841d083e18dc31a800900161402043c0f701e2030a01cc05302c605f421c8633007102160af81b102323b1475980c4810332c408a8ca480ff124c545407d82be03c475e4071815a01c40988103191901ce061843880e302b46588133191d01ae037841d24e6107c31990210169013607281a0802f043c026810f002e2cf40838b42808305d40cd80e8805b463c03f803b0355009e38e871f02a9005e0878117025634ba000c16d00a6065400b8001011202140298421083e010409a40178002009c00b808900a600b409e40338b06036c04c402d81123d3c016818d00a61c840a6402d82da014c019808903263b6c3a8802c80670224029816d09f206640c683fa802f005c000402784ae000200bc053011205b40a78257004d000600b8001037500b60a58ab88043159c05b401b8036055200bc01700a605b402d805f010206742dc815100371c7409e4001802e04ec02981710036021c01681a5000200846088c0f182a23640978c16804314dc0108c7900fa31fa010c0210aba31ea010cc8111b21c6c05f400180a604ec00d802d034a021c019802f002e14dc0b880211b6a157446c806b00e603fc0008235186620244008cb10a0e01c2000c2db00fa08c47098809107631b40d6800081ff01cc6478c8d0c5a0474633407397f22fdc0978bf080d701ac6018c07025e3012035cc5118b201f462b40218e3e04ec043805300e5006e065808e802f05b4029801702ea153c5bf40178062006c3348185002d006e07e8c53003603f409d8c7a803701fc07e8c9d004201fc0b6805301fa00c409d853702e2192411880ff2192405c0d2848300d602c4436801b1152042433a821281ff08c402980fd031a06740588b7f006601746138c3518d1008603f805301fa00c40b88d3f01fe306c0c6819d188a02c42418b7f008e35d402e8b8f1a82008468640ff80a603f403f8d3f046200c409d80ff1c2643246ef88a31e6d04266878c0d199a384c440806a81fb00c402f8471011d039607280fd02350396084811301ca34c2084cd35021234ea08dc1a1023604bc69641bf83e21aa412d41bd8e3a05520ddc053037305740aa41b781e206dc6c841af81b63342010c021062a0e0a0d6c31706c1009e0aa8793004d068609c8d331a5e045469b4139827234e40858d428273041c0928d3e826b068427c818d026900d609c8034801f003c01a41a38fc200d20a2c1450069009e0138034828f051c01a41a1a39200d20a6c14d006902360468034833b486c01a4135826a00d20ccc67d0069037e06f8034817f02fc01a40eb81d600d204ec09d0069005e00b8034832f48dc01a40b1816200d204dc09b0069016602c803480ab015401a4195a0a2) (ReplayFast.packedGroup 5 0x27c48f8003028226c2001c001003e032c006800b0036057439180d30012036c068848709aa247c54d806d01aa2af42b586ef02b60114007816900c63d04187808d002e00440da914b01f619043ad84a304420aec12485c7000603dc010400f96ce30fc0708ba4801700340a380090196057400680d5157a15ac00287230dd2056c02280d30016005c3ad800f004600942088ad709ea2a1a012c3d3212e2ae2011c02306be262415d8994804700144d5400f801e26ac0458a38801f08ec4dc808b212e292a005c0d301b62af4002815d000205a405080a50576002c00784110ce62ea40308ba6801f0d5451a808b134d00260048e9e8017181450a40098026002c15d800d01aa0014000891f005200248428263001e0e1c07a400f8196057400680d50036007c005800f02b601140008dff0002247c00780d3002a1a345b58c7d17de320c1c384b10209002e25980d3043e032c0ae8723001a035406c800f003e006c00286ef02b6011400082c104423cc48ad801302f6005407983cd011a0b4400581f1027e37cc5b78b7516da2f4c5b4402196c6062404f87e3144221ec01f802103d20b44067810504e62d82010c803101635cc42d8ea7227e33fa00fc0210046032c00f40218196007c065815d050a0aec00d815b01a600040a98013010e43c404a89f28037003406a80cb02ba001439186f30dde034c0ad8001003600840d9800f0966036401282bb04fa00f2012c2c1018e094c8cb80830e623aca010c01b0196008415d801f0047004c063402181a6036c002800106fa0b0400b83290b062b4200dc0cb02ba003406a800502b6034c000801b06fe0df416082d1011a005c198833304da07d474f80db0b06008424380031762013c02a402181b6160c05e89f28037032c00d801f81ee05e200dc013003500760ad816e8037032c129800d01a6006c00b83331d3e06ba00dc001123e0aec06a8abd1be600540b4902716c900560008e9f210a00a2006c0cb0371002e0f880f9037d001e1e79122800304dc00e80070036048c0b381630002055c005803900ee0032005c007003a006c0b18001002a055c0058047018e030c15d90fb00a1002e003870f000a007400d81670252000400a8157003e37cc15d800b00a2032400c9259033e3eec077400b8036001c0ab800b1bc20e5c1d0828e803f001c00e801b01262b3c005401d8e3e001a00dc0070e3e0004003801b02ae066c78b80708037006c0038157003e00740698032803f00d4939401d827a006c0038157004649ca00dc007053a000455e800702ae0bec6f08001002a137455589b912ee00142ec80af151646443f587f11ac6))) (q (q (ReplayFast.packedGroup 3 0x5740048ab90016016453c400b8002247c0ae849103064a5c55e4009800a057c0bc4005853a00644dc400380061a8400980050576000c004870301d50026001801d1fe205740ad8ff9001a03543b3870324b1001606980db000a000c0ae815b00020b0436d808d01420df42c18bae8007000c0ae815b0d4e023400480c909661bbc93d8014801305740ad80030d4e0234355800100120014050400982ba056c00186a7011a000400581690d560024002837d1849002e0ae80cb032d00260ae80cb032e2af4001815d02b61a9c0468001204e247a001c0d30196000400680d5157a006c00f800901b6002c068848709aa) (ReplayFast.packedGroup 2 0x40f41e88001123e030413582bb0d522b0c513817f052643045338aab0d7e025c156400b82ba001400489b902e625dc1d580c90006000448f850301c601ec4f9800b092203040c78abd0b461aa409c8066801705740028009137205cc4bb8001123e445c3f688490756001c53c400981a6291c1e88001123e)) (q (ReplayFast.packedGroup 1 0x244dc817312ee0eac0058ab9030e2af40068a7900fe001c3f48110801b034c52380091372002c55c815f000a05740ad8149006e0324377817312ee) (ReplayFast.packedGroup 0 0x4283ed0002247c0ae80050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24919 : (runProg 6 (evenMask 217) (s24919,get4 s24919 0) p24919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h72 h80 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have good : Claims4 f s24919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u81 81),Z5422,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1733 u33 33),Z7204,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u127 (R u109 Z2424 109) 127)⟩,⟨⟨Z176,Z3726,Z176,Z176⟩,⟨Z1127,(R (R Z5714 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1856,(R (R Z7438 u16 16) u80 80),Z1856,Z1856⟩,(R u49 Z2591 49)⟩,⟨⟨Z465,(R (R Z4963 u60 60) u124 124),Z465,Z465⟩,⟨Z1353,Z6737,Z1353,Z1353⟩,⟨(R Z2133 u97 97),Z7579,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u120 Z2869 120)⟩,⟨⟨Z580,(R (R Z5184 u60 60) u124 124),Z580,Z580⟩,⟨(R u29 Z1468 29),Z6955,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2265 u60 60),(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R Z5478 u60 60) u124 124),Z989,Z989⟩,⟨(R Z1761 u97 97),(R (R Z7293 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2484 u80 80)⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1177 88),(R (R Z5771 u60 60) u124 124),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),(R (R Z7459 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z498,(R (R Z5034 u39 39) u103 103),Z498,Z498⟩,⟨Z1382,Z6801,Z1382,Z1382⟩,⟨Z2177,Z7706,Z2177,Z2177⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨(R Z612 u80 80),Z5245,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2291 u124 124),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨(R u88 Z1022 88),Z5557,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1818,Z7347,Z1818,Z1818⟩,Z2522⟩,⟨⟨(R Z294 u72 72),Z3847,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R Z5830 u39 39) u103 103),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1960,(R (R Z7481 u16 16) u80 80),Z1960,Z1960⟩,Z2744⟩,⟨⟨Z519,(R (R Z5085 u60 60) u124 124),Z519,Z519⟩,⟨Z1408,Z6848,Z1408,Z1408⟩,⟨Z2199,Z7779,Z2199,Z2199⟩,(R Z2970 u60 60)⟩,⟨⟨Z714,(R (R Z5300 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1531 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2321 109),Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z7409 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2554 113)⟩,⟨⟨(R u8 Z357 8),Z4912,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1325,(R (R Z6306 u16 16) u80 80),Z1325,Z1325⟩,⟨(R u8 Z2043 8),Z7518,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2777⟩,⟨⟨Z556,Z5141,Z556,Z556⟩,⟨(R Z1437 u60 60),Z6906,(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2237,(R u127 Z3042 127)⟩,⟨⟨Z776,(R (R Z5374 u39 39) u103 103),Z776,Z776⟩,⟨(R u93 Z1590 93),Z7131,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u109 Z2358 109),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u17 17),(R (R Z5435 u39 39) u103 103),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1737 u33 33),Z7210,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R Z2457 u16 16)⟩,⟨⟨Z187,Z3733,Z187,Z187⟩,⟨(R u88 Z1135 88),(R (R Z5727 u39 39) u103 103),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1860,(R (R Z7444 u16 16) u80 80),Z1860,Z1860⟩,(R u113 Z2605 113)⟩,⟨⟨Z476,Z4980,Z476,Z476⟩,⟨Z1357,(R (R Z6782 u16 16) u80 80),Z1357,Z1357⟩,⟨Z2152,Z7585,Z2152,Z2152⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨(R Z590 u16 16),(R (R Z5205 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1473 29),Z6984,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2269,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R (R Z5491 u60 60) u124 124),Z997,Z997⟩,⟨Z1785,(R (R Z7300 u16 16) u80 80),Z1785,Z1785⟩,(R u49 Z2490 49)⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨(R u88 Z1184 88),(R (R Z5790 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1931,(R (R Z7463 u16 16) u80 80),Z1931,Z1931⟩,(R u120 Z2667 120)⟩,⟨⟨Z502,Z5057,Z502,Z502⟩,⟨Z1390,Z6811,Z1390,Z1390⟩,⟨Z2182,Z7720,Z2182,Z2182⟩,Z2916⟩,⟨⟨(R Z616 u80 80),(R (R Z5260 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),Z7067,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2298 45),Z3306⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1027 88),(R (R Z5564 u39 39) u103 103),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1822,Z7375,Z1822,Z1822⟩,(R u49 Z2526 49)⟩,⟨⟨(R Z299 u72 72),Z3868,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,(R (R Z7488 u16 16) u80 80),Z1966,Z1966⟩,(R Z2756 u56 56)⟩,⟨⟨Z537,Z5096,Z537,Z537⟩,⟨Z1412,Z6857,Z1412,Z1412⟩,Z2214,Z2989⟩,⟨⟨(R Z721 u80 80),(R (R Z5319 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1535 93),Z7085,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2329,Z3357⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,(R (R Z7414 u16 16) u80 80),Z1838,Z1838⟩,(R u113 Z2558 113)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4921,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1330,(R (R Z6323 u16 16) u80 80),Z1330,Z1330⟩,⟨Z2067,Z7524,Z2067,Z2067⟩,Z2787⟩,⟨⟨Z561,(R (R Z5154 u60 60) u124 124),Z561,Z561⟩,⟨Z1442,(R (R Z6932 u16 16) u80 80),Z1442,Z1442⟩,Z2241,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z907 u17 17),(R (R Z5382 u39 39) u103 103),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7157,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u109 Z2362 109),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z5451 u60 60) u124 124),Z969,Z969⟩,⟨Z1752,Z7239,Z1752,Z1752⟩,(R Z2461 u16 16)⟩,⟨⟨Z191,Z3759,Z191,Z191⟩,⟨Z1148,Z5736,Z1148,Z1148⟩,⟨Z1864,(R (R Z7448 u16 16) u80 80),Z1864,Z1864⟩,(R u113 Z2615 113)⟩,⟨⟨Z486,(R (R Z4999 u60 60) u124 124),Z486,Z486⟩,⟨Z1362,(R (R Z6786 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2164,Z7606,Z2164,Z2164⟩,(R u120 Z2877 120)⟩,⟨⟨Z595,Z5213,Z595,Z595⟩,⟨(R u93 Z1484 93),Z7010,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2275,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z5506 u60 60) u124 124),Z1004,Z1004⟩,⟨(R (R Z1791 u33 33) u39 39),Z7309,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨(R u8 Z263 8),Z3813,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1228 88),Z5800,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1940,(R (R Z7468 u16 16) u80 80),Z1940,Z1940⟩,(R u49 Z2682 49)⟩,⟨⟨Z506,Z5063,Z506,Z506⟩,⟨Z1395,Z6817,Z1395,Z1395⟩,⟨Z2186,Z7735,Z2186,Z2186⟩,(R u113 Z2933 113)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5277 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2303 45),Z3319⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1031,(R (R Z5590 u39 39) u103 103),Z1031,Z1031⟩,⟨Z1826,(R (R Z7401 u16 16) u80 80),Z1826,Z1826⟩,(R u49 Z2530 49)⟩,⟨⟨Z340,Z3876,Z340,Z340⟩,⟨Z1307,(R (R Z6110 u16 16) u80 80),Z1307,Z1307⟩,⟨Z1971,Z7495,Z1971,Z1971⟩,(R u120 Z2762 120)⟩,⟨⟨Z544,Z5106,Z544,Z544⟩,⟨Z1416,Z6869,Z1416,Z1416⟩,Z2220,(R Z2993 u124 124)⟩,⟨⟨(R Z746 u16 16),(R (R Z5337 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z7092,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u45 Z2333 45),Z3395⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3675,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1113,(R (R Z5669 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1848,(R (R Z7418 u16 16) u80 80),Z1848,Z1848⟩,(R u49 Z2577 49)⟩,⟨⟨(R u1 Z408 1),(R (R Z4934 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z6343 u16 16) u80 80),Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),Z7533,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u120 Z2817 120)⟩,⟨⟨Z565,Z5159,Z565,Z565⟩,⟨Z1451,(R (R Z6938 u16 16) u80 80),Z1451,Z1451⟩,Z2247,Z3181⟩,⟨⟨Z924,(R (R Z5392 u39 39) u103 103),Z924,Z924⟩,⟨(R Z1628 u24 24),(R (R Z7192 u16 16) u80 80),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u45 Z2383 45),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u81 81),(R (R Z5470 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1756,Z7243,Z1756,Z1756⟩,Z2475⟩,⟨⟨(R u1 Z206 1),Z3763,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1169 u24 24),(R (R Z5758 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1869,(R (R Z7453 u16 16) u80 80),Z1869,Z1869⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z492,(R (R Z5021 u39 39) u103 103),Z492,Z492⟩,⟨Z1374,Z6793,Z1374,Z1374⟩,⟨Z2173,Z7622,Z2173,Z2173⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z605,(R (R Z5232 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1489 93),Z7021,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2283,(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,(R (R Z5539 u60 60) u124 124),Z1017,Z1017⟩,⟨(R (R Z1813 u97 97) u103 103),Z7314,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2511 113)⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨(R u88 Z1238 88),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1951,(R (R Z7472 u16 16) u80 80),Z1951,Z1951⟩,(R u113 Z2714 113)⟩,⟨⟨Z510,(R (R Z5070 u60 60) u124 124),Z510,Z510⟩,⟨Z1403,Z6839,Z1403,Z1403⟩,⟨Z2193,Z7769,Z2193,Z2193⟩,Z2953⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2314 109),Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,(R (R Z5609 u39 39) u103 103),Z1035,Z1035⟩,⟨Z1830,(R (R Z7405 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2550 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3881,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1318,(R (R Z6293 u16 16) u80 80),Z1318,Z1318⟩,⟨Z1975,Z7512,Z1975,Z1975⟩,(R u120 Z2772 120)⟩,⟨⟨Z548,(R (R Z5130 u39 39) u103 103),Z548,Z548⟩,⟨Z1424,Z6890,Z1424,Z1424⟩,Z2225,(R Z2998 u124 124)⟩,⟨⟨Z768,(R (R Z5360 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1567 29),Z7120,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2338 45),Z3417⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3715,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1119 u24 24),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R (R Z7434 u16 16) u80 80),Z1852,Z1852⟩,(R u49 Z2587 49)⟩,⟨⟨(R u65 Z446 65),(R (R Z4944 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z6728,Z1348,Z1348⟩,⟨(R u109 Z2110 109),Z7554,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u127 Z2828 127)⟩,⟨⟨Z573,(R (R Z5170 u39 39) u103 103),Z573,Z573⟩,⟨(R Z1462 u124 124),(R (R Z6943 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,Z2255,(R Z3205 u125 125)⟩,⟨⟨(R Z930 u81 81),(R (R Z5400 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z7196 u16 16) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u127 (R u109 Z2411 109) 127),Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R (R Z5423 u39 39) u103 103),Z936,Z936⟩,⟨(R Z1734 u33 33),Z7205,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2435⟩,⟨⟨Z177,Z3729,Z177,Z177⟩,⟨(R u88 Z1132 88),(R (R Z5717 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1857,(R (R Z7439 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2602 113)⟩,⟨⟨Z471,Z4964,Z471,Z471⟩,⟨Z1354,Z6742,Z1354,Z1354⟩,⟨Z2136,Z7580,Z2136,Z2136⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨Z581,(R (R Z5190 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1469 29),Z6958,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2266 u60 60),(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5479,Z991,Z991⟩,⟨(R Z1762 u97 97),(R (R Z7294 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2485 u80 80)⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1179 88),(R (R Z5776 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7460 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z499,(R (R Z5039 u60 60) u124 124),Z499,Z499⟩,⟨Z1383,Z6803,Z1383,Z1383⟩,⟨Z2178,Z7707,Z2178,Z2178⟩,(R u120 Z2887 120)⟩,⟨⟨(R Z613 u80 80),Z5247,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7054,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2292 u124 124),(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R Z5559 u39 39) u103 103),Z1023,Z1023⟩,⟨Z1819,Z7362,Z1819,Z1819⟩,(R u49 Z2523 49)⟩,⟨⟨(R Z295 u72 72),Z3854,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,(R (R Z7484 u16 16) u80 80),Z1961,Z1961⟩,Z2753⟩,⟨⟨Z522,Z5088,Z522,Z522⟩,⟨Z1409,Z6849,Z1409,Z1409⟩,⟨Z2209,Z7797,Z2209,Z2209⟩,Z2978⟩,⟨⟨(R Z718 u80 80),(R (R Z5304 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z7081 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2322 109),Z3347⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R (R Z7410 u16 16) u80 80),Z1835,Z1835⟩,(R u113 Z2555 113)⟩,⟨⟨(R u8 Z360 8),Z4915,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1327,(R (R Z6310 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u8 Z2045 8),Z7519,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2778⟩,⟨⟨Z557,(R (R Z5145 u60 60) u124 124),Z557,Z557⟩,⟨(R Z1439 u60 60),Z6907,(R Z1439 u60 60),(R Z1439 u60 60)⟩,Z2238,(R u127 Z3043 127)⟩,⟨⟨Z883,Z5375,Z883,Z883⟩,⟨(R u93 Z1591 93),Z7138,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u109 Z2359 109),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z960 u17 17),(R (R Z5440 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1749,Z7213,Z1749,Z1749⟩,(R Z2458 u16 16)⟩,⟨⟨(R Z188 u72 72),Z3741,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1137 88),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1861,(R (R Z7445 u16 16) u80 80),Z1861,Z1861⟩,(R u113 Z2612 113)⟩,⟨⟨Z478,(R (R Z4983 u39 39) u103 103),Z478,Z478⟩,⟨Z1358,(R (R Z6783 u16 16) u80 80),Z1358,Z1358⟩,⟨Z2156,Z7587,Z2156,Z2156⟩,(R u120 Z2874 120)⟩,⟨⟨(R Z591 u16 16),Z5206,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1474 29),Z6987,(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2270,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z5492,Z998,Z998⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7305 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2491 49)⟩,⟨⟨(R u8 Z249 8),Z3800,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1190,(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),Z1190,Z1190⟩,⟨Z1936,(R (R Z7465 u16 16) u80 80),Z1936,Z1936⟩,(R u120 Z2673 120)⟩,⟨⟨Z503,Z5058,Z503,Z503⟩,⟨Z1391,Z6812,Z1391,Z1391⟩,⟨Z2183,Z7722,Z2183,Z2183⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z617 u80 80),(R (R Z5265 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2299 45),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1028 88),(R (R Z5569 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1823,Z7382,Z1823,Z1823⟩,(R u49 Z2527 49)⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R Z5866 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z7490,Z1967,Z1967⟩,(R Z2757 u56 56)⟩,⟨⟨Z539,(R (R Z5099 u60 60) u124 124),Z539,Z539⟩,⟨Z1413,Z6859,Z1413,Z1413⟩,Z2217,Z2990⟩,⟨⟨Z722,(R (R Z5324 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1536 93),Z7086,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2330 45),Z3359⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1091 u81 81),(R (R Z5644 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1845,(R (R Z7415 u16 16) u80 80),Z1845,Z1845⟩,Z2574⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4922,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1335,(R (R Z6326 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u120 Z2068 120),Z7525,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨Z562,Z5155,Z562,Z562⟩,⟨Z1445,(R (R Z6935 u16 16) u80 80),Z1445,Z1445⟩,Z2242,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z908 u17 17),Z5383,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7174,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u109 Z2363 109),Z3451⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3503,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z970,(R (R Z5456 u39 39) u103 103),Z970,Z970⟩,⟨Z1753,Z7240,Z1753,Z1753⟩,Z2466⟩,⟨⟨(R Z192 u72 72),Z3760,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1165,(R (R Z5740 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1865,(R (R Z7450 u16 16) u80 80),Z1865,Z1865⟩,(R u113 Z2616 113)⟩,⟨⟨Z488,Z5005,Z488,Z488⟩,⟨Z1365,(R (R Z6787 u16 16) u80 80),Z1365,Z1365⟩,⟨Z2165,Z7612,Z2165,Z2165⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z599,(R (R Z5214 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1485 93),Z7013,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2277,Z3264⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5518 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1799,Z7310,Z1799,Z1799⟩,(R u113 Z2506 113)⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5804 u60 60) u124 124),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1943,(R (R Z7469 u16 16) u80 80),Z1943,Z1943⟩,(R u49 Z2688 49)⟩,⟨⟨Z507,Z5064,Z507,Z507⟩,⟨Z1396,Z6831,Z1396,Z1396⟩,⟨Z2187,Z7741,Z2187,Z2187⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5278,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2306 45),Z3320⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1032 88),(R (R Z5595 u60 60) u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1827,(R (R Z7402 u16 16) u80 80),Z1827,Z1827⟩,(R u49 Z2531 49)⟩,⟨⟨Z343,Z3877,Z343,Z343⟩,⟨Z1309,(R (R Z6111 u16 16) u80 80),Z1309,Z1309⟩,⟨Z1972,Z7496,Z1972,Z1972⟩,(R u120 Z2763 120)⟩,⟨⟨Z545,(R (R Z5112 u60 60) u124 124),Z545,Z545⟩,⟨Z1418,Z6871,Z1418,Z1418⟩,Z2222,(R Z2994 u124 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z5349 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z7093,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u45 Z2335 45),Z3397⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3691,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1114,(R (R Z5672 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1849,(R (R Z7419 u16 16) u80 80),Z1849,Z1849⟩,(R u49 Z2578 49)⟩,⟨⟨(R u65 Z434 65),Z4935,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,Z6351,Z1344,Z1344⟩,⟨Z2083,Z7546,Z2083,Z2083⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z567,(R (R Z5162 u60 60) u124 124),Z567,Z567⟩,⟨Z1453,(R (R Z6939 u16 16) u80 80),Z1453,Z1453⟩,Z2249,Z3182⟩,⟨⟨Z926,(R (R (R (R Z5394 u39 39) u60 60) u103 103) u124 124),Z926,Z926⟩,⟨(R Z1629 u16 16),(R (R Z7193 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u45 Z2386 45),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u81 81),(R (R Z5473 u39 39) u103 103),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1757,Z7258,Z1757,Z1757⟩,Z2478⟩,⟨⟨(R u1 Z207 1),Z3764,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1170 u24 24),(R (R Z5762 u39 39) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1870,(R (R Z7454 u16 16) u80 80),Z1870,Z1870⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨Z495,Z5023,Z495,Z495⟩,⟨Z1377,Z6795,Z1377,Z1377⟩,⟨Z2174,Z7689,Z2174,Z2174⟩,(R u120 Z2883 120)⟩,⟨⟨Z606,Z5238,Z606,Z606⟩,⟨(R u93 Z1490 93),Z7024,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2286,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R (R Z5548 u60 60) u124 124),Z1018,Z1018⟩,⟨(R (R Z1814 u97 97) u103 103),Z7318,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2512 113)⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5821 u39 39) u103 103),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1954,(R (R Z7473 u16 16) u80 80),Z1954,Z1954⟩,(R u113 Z2719 113)⟩,⟨⟨Z511,Z5071,Z511,Z511⟩,⟨Z1404,Z6840,Z1404,Z1404⟩,⟨Z2196,Z7770,Z2196,Z2196⟩,Z2956⟩,⟨⟨(R Z694 u16 16),(R (R Z5290 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z7077 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2315 109),Z3333⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,(R (R Z5614 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1831,(R (R Z7406 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2551 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3890,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,(R (R Z6294 u16 16) u80 80),Z1321,Z1321⟩,⟨Z1976,Z7513,Z1976,Z1976⟩,(R u120 Z2773 120)⟩,⟨⟨Z550,Z5131,Z550,Z550⟩,⟨Z1425,Z6893,Z1425,Z1425⟩,Z2230,Z2999⟩,⟨⟨(R Z771 u80 80),Z5363,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1580 93),Z7122,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2339 45),Z3422⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨(R u88 Z1122 88),(R (R Z5690 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1853,(R (R Z7435 u16 16) u80 80),Z1853,Z1853⟩,(R u49 Z2588 49)⟩,⟨⟨(R u65 Z447 65),(R (R Z4949 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z6733 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u109 Z2115 109),Z7555,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u127 Z2831 127)⟩,⟨⟨Z574,(R (R Z5175 u60 60) u124 124),Z574,Z574⟩,⟨(R Z1463 u124 124),(R (R Z6944 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,Z2257,(R Z3206 u125 125)⟩,⟨⟨(R Z931 u81 81),Z5403,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u88 Z1650 88),(R (R Z7199 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u109 Z2412 109),Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3489,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z941,Z5425,Z941,Z941⟩,⟨(R Z1735 u33 33),Z7208,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2452⟩,⟨⟨Z181,Z3730,Z181,Z181⟩,⟨(R u88 Z1133 88),(R (R Z5722 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1858,(R (R Z7442 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2603 113)⟩,⟨⟨Z472,(R (R Z4971 u39 39) u103 103),Z472,Z472⟩,⟨Z1355,(R (R Z6779 u16 16) u80 80),Z1355,Z1355⟩,⟨Z2150,Z7581,Z2150,Z2150⟩,(R u120 Z2871 120)⟩,⟨⟨Z585,Z5198,Z585,Z585⟩,⟨(R u29 Z1470 29),Z6963,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2267 u60 60),(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R Z5481 u39 39) u103 103),Z992,Z992⟩,⟨(R Z1763 u97 97),(R (R Z7296 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2486 u80 80)⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1180 88),(R (R Z5786 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1924,(R (R Z7461 u16 16) u80 80),Z1924,Z1924⟩,(R u120 Z2660 120)⟩,⟨⟨Z500,(R (R Z5044 u60 60) u124 124),Z500,Z500⟩,⟨Z1388,Z6805,Z1388,Z1388⟩,⟨Z2180,Z7709,Z2180,Z2180⟩,Z2893⟩,⟨⟨(R Z614 u80 80),(R (R Z5250 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,Z7057,Z1500,Z1500⟩,(R Z2293 u124 124),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,(R (R Z5560 u39 39) u103 103),Z1025,Z1025⟩,⟨Z1820,Z7363,Z1820,Z1820⟩,(R u49 Z2524 49)⟩,⟨⟨(R Z296 u72 72),Z3861,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1261 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1962,(R (R Z7485 u16 16) u80 80),Z1962,Z1962⟩,Z2754⟩,⟨⟨Z531,(R (R Z5094 u39 39) u103 103),Z531,Z531⟩,⟨Z1410,Z6850,Z1410,Z1410⟩,⟨Z2212,Z7801,Z2212,Z2212⟩,Z2979⟩,⟨⟨(R Z719 u80 80),(R (R Z5310 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1533 93),Z7082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2326 109),Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z7412 u16 16) u80 80),Z1836,Z1836⟩,(R u113 Z2556 113)⟩,⟨⟨(R u8 Z366 8),(R (R Z4918 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1328,(R (R Z6314 u16 16) u80 80),Z1328,Z1328⟩,⟨(R u8 Z2048 8),Z7520,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2780⟩,⟨⟨Z559,Z5146,Z559,Z559⟩,⟨Z1440,(R (R Z6917 u16 16) u80 80),Z1440,Z1440⟩,Z2239,(R u127 Z3044 127)⟩,⟨⟨Z894,Z5376,Z894,Z894⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7139,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u109 Z2360 109),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u17 17),Z5441,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1750,Z7218,Z1750,Z1750⟩,(R Z2459 u16 16)⟩,⟨⟨(R Z189 u72 72),Z3756,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,(R (R Z5730 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1862,(R (R Z7446 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2613 113)⟩,⟨⟨Z481,(R (R Z4988 u60 60) u124 124),Z481,Z481⟩,⟨Z1359,(R (R Z6784 u16 16) u80 80),Z1359,Z1359⟩,⟨Z2158,Z7598,Z2158,Z2158⟩,(R u120 (R u88 Z2875 88) 120)⟩,⟨⟨Z593,Z5209,Z593,Z593⟩,⟨(R u29 Z1477 29),Z7000,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2272,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z5496 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7306 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u8 Z261 8),Z3810,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1193,(R (R Z5794 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1937,(R (R Z7466 u16 16) u80 80),Z1937,Z1937⟩,(R Z2678 u124 124)⟩,⟨⟨Z504,Z5061,Z504,Z504⟩,⟨Z1393,Z6813,Z1393,Z1393⟩,⟨Z2184,Z7733,Z2184,Z2184⟩,(R u113 Z2927 113)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5268,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2300 45),Z3317⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R (R Z5578 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1824,(R (R Z7398 u16 16) u80 80),Z1824,Z1824⟩,(R u49 Z2528 49)⟩,⟨⟨(R u8 Z303 8),Z3874,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1293 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z7492,Z1968,Z1968⟩,(R Z2758 u56 56)⟩,⟨⟨Z542,Z5100,Z542,Z542⟩,⟨Z1414,Z6863,Z1414,Z1414⟩,Z2218,Z2991⟩,⟨⟨Z724,Z5331,Z724,Z724⟩,⟨Z1552,Z7088,Z1552,Z1552⟩,(R u45 Z2331 45),Z3392⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨Z1095,(R (R Z5650 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1846,(R (R Z7416 u16 16) u80 80),Z1846,Z1846⟩,Z2575⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4925,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1336,(R (R Z6341 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u120 Z2070 120),Z7529,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z563,(R (R Z5157 u39 39) u103 103),Z563,Z563⟩,⟨Z1447,(R (R Z6936 u16 16) u80 80),Z1447,Z1447⟩,Z2243,Z3158⟩,⟨⟨Z920,(R (R Z5387 u60 60) u124 124),Z920,Z920⟩,⟨Z1606,(R (R Z7188 u16 16) u80 80),Z1606,Z1606⟩,(R u109 Z2364 109),Z3452⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z979,(R (R Z5461 u60 60) u124 124),Z979,Z979⟩,⟨Z1754,Z7241,Z1754,Z1754⟩,Z2467⟩,⟨⟨(R Z193 u72 72),Z3761,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1166,(R (R Z5744 u60 60) u124 124),Z1166,Z1166⟩,⟨Z1867,(R (R Z7451 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2617 113)⟩,⟨⟨Z489,(R (R Z5009 u60 60) u124 124),Z489,Z489⟩,⟨Z1368,(R (R Z6791 u16 16) u80 80),Z1368,Z1368⟩,⟨Z2166,Z7618,Z2166,Z2166⟩,(R u120 Z2880 120)⟩,⟨⟨Z600,(R (R Z5219 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1486 93),Z7015,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2279,Z3280⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R (R Z5529 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1800,Z7311,Z1800,Z1800⟩,(R u113 Z2507 113)⟩,⟨⟨Z281,Z3820,Z281,Z281⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5808 u60 60) u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1946,(R (R Z7470 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2708 113)⟩,⟨⟨Z508,(R (R Z5065 u39 39) u103 103),Z508,Z508⟩,⟨Z1401,Z6833,Z1401,Z1401⟩,⟨Z2188,Z7742,Z2188,Z2188⟩,(R Z2942 u125 125)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5282 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2312 45),Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1033 88),Z5601,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1828,(R (R Z7403 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z347 u72 72),Z3878,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1316,Z6117,Z1316,Z1316⟩,⟨Z1973,Z7498,Z1973,Z1973⟩,Z2768⟩,⟨⟨Z546,Z5118,Z546,Z546⟩,⟨Z1419,Z6873,Z1419,Z1419⟩,Z2223,(R Z2995 u124 124)⟩,⟨⟨(R Z748 u16 16),Z5353,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z7096,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u45 Z2336 45),Z3399⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3708,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1116 u24 24),(R (R Z5677 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1850,(R (R Z7421 u16 16) u80 80),Z1850,Z1850⟩,(R u49 Z2579 49)⟩,⟨⟨(R u65 Z440 65),Z4940,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z6716 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z7550,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u120 Z2820 120)⟩,⟨⟨Z568,Z5163,Z568,Z568⟩,⟨Z1456,(R (R Z6940 u16 16) u80 80),Z1456,Z1456⟩,Z2251,Z3183⟩,⟨⟨Z927,(R (R Z5395 u39 39) u103 103),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7194 u16 16) u80 80),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u45 Z2395 45),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u81 81),Z5474,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1759 u97 97),Z7269,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2482⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z7455 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R Z2651 u56 56)⟩,⟨⟨Z496,(R (R Z5026 u60 60) u124 124),Z496,Z496⟩,⟨Z1380,Z6799,Z1380,Z1380⟩,⟨Z2175,Z7692,Z2175,Z2175⟩,(R u120 (R u88 Z2884 88) 120)⟩,⟨⟨Z607,(R (R Z5239 u39 39) u103 103),Z607,Z607⟩,⟨(R u93 Z1493 93),(R (R Z7038 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2289 u124 124),(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1020 88),(R (R Z5551 u39 39) u103 103),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1815 u97 97),Z7321,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2515 113)⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1956,(R (R Z7477 u16 16) u80 80),Z1956,Z1956⟩,(R Z2731 u125 125)⟩,⟨⟨Z512,Z5078,Z512,Z512⟩,⟨Z1406,Z6841,Z1406,Z1406⟩,⟨Z2197,Z7774,Z2197,Z2197⟩,Z2964⟩,⟨⟨(R Z695 u16 16),(R (R Z5295 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2318 109),Z3335⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z7407 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2552 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4906,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,(R (R Z6295 u16 16) u80 80),Z1322,Z1322⟩,⟨Z2030,Z7515,Z2030,Z2030⟩,(R u120 Z2774 120)⟩,⟨⟨Z551,(R (R Z5135 u60 60) u124 124),Z551,Z551⟩,⟨Z1427,Z6896,Z1427,Z1427⟩,Z2235,(R u127 Z3037 127)⟩,⟨⟨(R Z773 u80 80),(R (R Z5370 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1582 93),Z7128,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u109 Z2356 109),Z3424⟩⟩,⟨⟨⟨Z165,Z3719,Z165,Z165⟩,⟨(R u88 Z1124 88),(R (R Z5699 u60 60) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,(R (R Z7436 u16 16) u80 80),Z1854,Z1854⟩,(R u49 Z2589 49)⟩,⟨⟨Z455,Z4957,Z455,Z455⟩,⟨Z1350,Z6734,Z1350,Z1350⟩,⟨(R u109 Z2116 109),Z7558,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u120 Z2867 120)⟩,⟨⟨Z575,Z5176,Z575,Z575⟩,⟨(R Z1464 u124 124),(R (R Z6945 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,Z2260,(R Z3207 u125 125)⟩,⟨⟨(R Z932 u81 81),(R (R Z5409 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1655 u80 80),(R (R Z7200 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u127 (R u109 Z2420 109) 127),Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z955,(R (R Z5428 u60 60) u124 124),Z955,Z955⟩,⟨(R Z1736 u33 33),Z7209,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2456⟩,⟨⟨Z182,Z3732,Z182,Z182⟩,⟨(R u88 Z1134 88),(R (R Z5725 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1859,(R (R Z7443 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2604 113)⟩,⟨⟨Z475,(R (R Z4976 u60 60) u124 124),Z475,Z475⟩,⟨Z1356,(R (R Z6780 u16 16) u80 80),Z1356,Z1356⟩,⟨Z2151,Z7582,Z2151,Z2151⟩,(R u120 Z2872 120)⟩,⟨⟨(R Z588 u16 16),(R (R Z5200 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1472 29),Z6982,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2268 u60 60),(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),Z993,Z993⟩,⟨Z1765,(R (R Z7298 u16 16) u80 80),Z1765,Z1765⟩,(R Z2487 u80 80)⟩,⟨⟨Z244,Z3797,Z244,Z244⟩,⟨(R u88 Z1181 88),(R (R Z5789 u39 39) u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1925,(R (R Z7462 u16 16) u80 80),Z1925,Z1925⟩,(R u120 Z2666 120)⟩,⟨⟨Z501,(R (R Z5054 u60 60) u124 124),Z501,Z501⟩,⟨Z1389,Z6807,Z1389,Z1389⟩,⟨Z2181,Z7712,Z2181,Z2181⟩,(R u49 Z2902 49)⟩,⟨⟨Z615,(R (R Z5255 u60 60) u124 124),Z615,Z615⟩,⟨(R u29 Z1501 29),Z7062,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2297 45),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1026 88),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1821,Z7370,Z1821,Z1821⟩,(R u49 Z2525 49)⟩,⟨⟨(R Z297 u72 72),Z3866,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,(R (R Z7486 u16 16) u80 80),Z1963,Z1963⟩,(R Z2755 u56 56)⟩,⟨⟨Z536,Z5095,Z536,Z536⟩,⟨Z1411,Z6856,Z1411,Z1411⟩,⟨Z2213,Z7804,Z2213,Z2213⟩,Z2982⟩,⟨⟨(R Z720 u80 80),Z5317,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z7084,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R u109 Z2328 109) u125 125),Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R (R Z7413 u16 16) u80 80),Z1837,Z1837⟩,(R u113 Z2557 113)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4919,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1329,(R (R Z6318 u16 16) u80 80),Z1329,Z1329⟩,⟨(R (R Z2051 u39 39) u56 56),Z7521,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,Z2785⟩,⟨⟨Z560,Z5148,Z560,Z560⟩,⟨Z1441,Z6921,Z1441,Z1441⟩,Z2240,(R Z3049 u124 124)⟩,⟨⟨(R Z906 u17 17),(R (R Z5379 u60 60) u124 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1593 93),Z7152,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2361 109),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R (R Z5446 u39 39) u103 103),Z967,Z967⟩,⟨Z1751,Z7238,Z1751,Z1751⟩,(R Z2460 u16 16)⟩,⟨⟨(R Z190 u72 72),Z3758,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1146,(R (R Z5735 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1863,(R (R Z7447 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2614 113)⟩,⟨⟨Z483,Z4992,Z483,Z483⟩,⟨Z1360,(R (R Z6785 u16 16) u80 80),Z1360,Z1360⟩,⟨Z2159,Z7599,Z2159,Z2159⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z594,Z5211,Z594,Z594⟩,⟨(R u29 Z1483 29),Z7002,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2273,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R (R Z5500 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1789 u33 33),Z7307,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2499 49)⟩,⟨⟨(R u8 Z262 8),Z3811,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1200,(R (R Z5799 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1938,(R (R Z7467 u16 16) u80 80),Z1938,Z1938⟩,Z2681⟩,⟨⟨Z505,Z5062,Z505,Z505⟩,⟨Z1394,Z6815,Z1394,Z1394⟩,⟨Z2185,Z7734,Z2185,Z2185⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5274 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2302 45),Z3318⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,(R (R Z5584 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1825,(R (R Z7400 u16 16) u80 80),Z1825,Z1825⟩,(R u49 Z2529 49)⟩,⟨⟨(R u8 Z308 8),Z3875,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1304 u81 81),(R (R Z6042 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1969,Z7494,Z1969,Z1969⟩,(R Z2760 u56 56)⟩,⟨⟨Z543,Z5105,Z543,Z543⟩,⟨Z1415,Z6868,Z1415,Z1415⟩,Z2219,Z2992⟩,⟨⟨(R Z745 u16 16),(R (R Z5332 u39 39) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z7089,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 Z2332 45),Z3393⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3674,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1102,(R (R Z5660 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1847,(R (R Z7417 u16 16) u80 80),Z1847,Z1847⟩,(R u49 Z2576 49)⟩,⟨⟨Z406,(R (R Z4929 u39 39) u103 103),Z406,Z406⟩,⟨Z1341,(R (R Z6342 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u120 Z2073 120),Z7532,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨Z564,Z5158,Z564,Z564⟩,⟨Z1450,(R (R Z6937 u16 16) u80 80),Z1450,Z1450⟩,Z2246,Z3169⟩,⟨⟨Z923,(R (R Z5391 u39 39) u103 103),Z923,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7191 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u109 Z2365 109),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u81 81),Z5462,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1755,Z7242,Z1755,Z1755⟩,Z2472⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z5750 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1868,(R (R Z7452 u16 16) u80 80),Z1868,Z1868⟩,Z2628⟩,⟨⟨Z491,(R (R Z5018 u60 60) u124 124),Z491,Z491⟩,⟨Z1369,(R (R Z6792 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2171,Z7620,Z2171,Z2171⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨Z601,(R (R Z5227 u39 39) u103 103),Z601,Z601⟩,⟨(R u93 Z1487 93),Z7019,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2281,(R (R (R Z3289 u56 56) u60 60) u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1016 88),(R (R Z5534 u39 39) u103 103),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7313,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2508 113)⟩,⟨⟨Z282,Z3821,Z282,Z282⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5814 u60 60) u124 124),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1948,(R (R Z7471 u16 16) u80 80),Z1948,Z1948⟩,(R u113 Z2713 113)⟩,⟨⟨Z509,Z5066,Z509,Z509⟩,⟨Z1402,Z6838,Z1402,Z1402⟩,⟨Z2189,Z7748,Z2189,Z2189⟩,Z2946⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5286 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z7075 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2313 109),Z3327⟩⟩,⟨⟨⟨Z113,Z3635,Z113,Z113⟩,⟨(R u88 Z1034 88),(R (R Z5605 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1829,(R (R Z7404 u16 16) u80 80),Z1829,Z1829⟩,(R u113 Z2549 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3879,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1317,(R (R Z6234 u16 16) u80 80),Z1317,Z1317⟩,⟨Z1974,Z7500,Z1974,Z1974⟩,(R u120 Z2771 120)⟩,⟨⟨Z547,(R (R Z5124 u60 60) u124 124),Z547,Z547⟩,⟨Z1421,(R (R Z6886 u16 16) u80 80),Z1421,Z1421⟩,Z2224,(R Z2996 u124 124)⟩,⟨⟨Z767,Z5357,Z767,Z767⟩,⟨(R u29 Z1565 29),Z7101,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2337 45),Z3413⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3710,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R Z1117 u24 24),(R (R Z5680 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1851,(R (R Z7422 u16 16) u80 80),Z1851,Z1851⟩,(R u49 Z2586 49)⟩,⟨⟨(R u65 Z441 65),Z4942,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z6720,Z1347,Z1347⟩,⟨(R u45 Z2089 45),Z7552,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨Z569,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),Z569,Z569⟩,⟨(R Z1461 u124 124),(R (R Z6941 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2253,Z3195⟩,⟨⟨Z929,Z5397,Z929,Z929⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z7195 u16 16) u80 80),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u109 Z2409 109),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3533,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z988 u81 81),Z5475,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1760 u97 97),Z7277,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R Z2483 u80 80)⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),(R (R Z5766 u39 39) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),(R (R Z7456 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2652 u60 60)⟩,⟨⟨Z497,(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),Z497,Z497⟩,⟨Z1381,Z6800,Z1381,Z1381⟩,⟨Z2176,Z7699,Z2176,Z2176⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z611,(R (R Z5244 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1494 93),Z7039,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2290,(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨⟨Z87,Z3591,Z87,Z87⟩,⟨(R u88 Z1021 88),(R (R Z5556 u60 60) u124 124),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7345,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨Z293,Z3843,Z293,Z293⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1957,(R (R Z7478 u16 16) u80 80),Z1957,Z1957⟩,Z2734⟩,⟨⟨Z518,(R (R Z5080 u39 39) u103 103),Z518,Z518⟩,⟨Z1407,Z6842,Z1407,Z1407⟩,⟨Z2198,Z7776,Z2198,Z2198⟩,Z2965⟩,⟨⟨Z696,Z5296,Z696,Z696⟩,⟨(R u93 Z1530 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2319 109),Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),Z5618,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,(R (R Z7408 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2553 113)⟩,⟨⟨(R u8 Z354 8),Z4910,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1323,(R (R Z6298 u16 16) u80 80),Z1323,Z1323⟩,⟨Z2041,Z7516,Z2041,Z2041⟩,(R u120 Z2775 120)⟩,⟨⟨Z555,(R (R Z5140 u39 39) u103 103),Z555,Z555⟩,⟨Z1430,(R (R Z6902 u16 16) u80 80),Z1430,Z1430⟩,Z2236,(R u127 Z3038 127)⟩,⟨⟨(R Z774 u80 80),Z5373,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7130,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u109 Z2357 109),Z3427⟩⟩,⟨⟨⟨Z175,Z3725,Z175,Z175⟩,⟨(R u88 Z1125 88),(R (R Z5705 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1855,(R (R Z7437 u16 16) u80 80),Z1855,Z1855⟩,(R u49 Z2590 49)⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨Z1351,Z6735,Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z7578,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u120 Z2868 120)⟩,⟨⟨Z579,(R (R Z5180 u60 60) u124 124),Z579,Z579⟩,⟨(R Z1465 u124 124),Z6952,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R Z2263 u60 60),(R Z3208 u125 125)⟩,⟨⟨(R Z933 u81 81),(R (R Z5415 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1723,(R (R Z7201 u16 16) u80 80),Z1723,Z1723⟩,(R u109 Z2421 109),Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24919 ok24919)
