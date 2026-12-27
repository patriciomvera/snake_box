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
private def s19506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756690505747988508) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 118756651761676) (lf 99517145063557) (lf 99517145063557)) (lf 57729259970569) (lf 14020088513050675347516)) (node (node (lf 1122313) (lf 954849990743326750) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 134152767569976) (lf 95119232770189) (lf 95119232770189)) (lf 64327403610133) (lf 3547567)) (node (node (lf 149538950201356) (lf 109962840309806) (lf 149538950201356) (lf 149538950201356)) (lf 135802102669463) (lf 778323) (lf 13087473688)) (node (node (lf 48929945346057) (lf 10402988040) (lf 48929945346057) (lf 48929945346057)) (lf 4228309039) (lf 7852630117) (lf 14227767363))) (node (node (node (lf 1335435) (lf 819740902410338332) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9530114062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15772262603) (lf 3408145)) (node (node (lf 900803497552822404) (lf 900812290893873192) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 855780147877691534) (lf 901200) (lf 855780147877691534) (lf 855780147877691534)) (lf 9002984002601856041108) (lf 3277145)) (node (node (lf 86321931657363) (lf 112162266251316) (lf 86321931657363) (lf 86321931657363)) (lf 35737953542169) (lf 6510321741) (lf 900812295390167080)) (node (node (lf 119307280490633) (lf 16510050422) (lf 119307280490633) (lf 119307280490633)) (lf 581699) (lf 6912794663) (lf 702645113075236888))) (node (node (node (lf 9463472261) (lf 7379454321087469649950) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 9932996628) (lf 57728185999399) (lf 57728185999399)) (lf 990904631520952460) (lf 3473695)) (node (node (lf 5167620109) (lf 819749694476828716) (lf 5167620109) (lf 5167620109)) (node (lf 31339638464533) (lf 7969741127546529169444) (lf 31339638464533) (lf 31339638464533)) (lf 135804116164759) (lf 3309923)) (node (node (lf 6641530511650192507012) (lf 12214599734) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516139) (lf 778271) (lf 954862082686738484)) (node (node (lf 10478164998020038606868) (lf 6125057697579801018376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 117111478853765) (lf 68726792233005) (lf 95667712540696))) (node (node (node (lf 1543626759) (lf 810734800788160542) (lf 1543626759) (lf 1543626759)) (node (lf 828755251310133384) (lf 134151425392676) (lf 828755251310133384) (lf 828755251310133384)) (lf 6510223433) (lf 3391797)) (node (node (lf 3154370575) (lf 116559775957036) (lf 3154370575) (lf 3154370575)) (node (lf 134702859460757) (lf 9002902921859335503928) (lf 134702859460757) (lf 134702859460757)) (lf 53332287234073) (lf 3187075)) (node (node (lf 118207768879239) (lf 116561655005256) (lf 118207768879239) (lf 118207768879239)) (lf 4362575901) (lf 1892581) (lf 524323)) (node (node (lf 999903581552459926) (lf 7969885227341442498568) (lf 999903581552459926) (lf 999903581552459926)) (lf 1035937878814244998) (lf 134706416615636) (lf 954846692208443416)))) (node (node (node (node (lf 548883) (lf 94568469331996) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 747674509326467084) (lf 125906229436549) (lf 125906229436549)) (lf 119310502125765) (lf 16510599358)) (node (node (lf 2751668233) (lf 7379472340983537303592) (lf 2751668233) (lf 2751668233)) (node (lf 846771849111306380) (lf 118760409858116) (lf 846771849111306380) (lf 846771849111306380)) (lf 102762974726248130400632852) (lf 3293511)) (node (node (lf 1543675923) (lf 116559910174766) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925158) (lf 1827037) (lf 13087506460)) (node (node (lf 48932092846101) (lf 10403102742) (lf 48932092846101) (lf 48932092846101)) (lf 12819292319) (lf 6778560549) (lf 14362001475))) (node (node (node (lf 7158066364012550996100) (lf 85770228989980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 9530359822) (lf 100616656707719) (lf 100616656707719)) (lf 59928820162629) (lf 3178773)) (node (node (lf 900812294652502148) (lf 963862685677174824) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1417385) (lf 14496399448) (lf 1417385) (lf 1417385)) (lf 48934106488855) (lf 3490139)) (node (node (lf 117108525670547) (lf 12080382004) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974313) (lf 6241820701) (lf 810742495423397932)) (node (node (lf 972878684850667668) (lf 81372987424776) (lf 972878684850667668) (lf 972878684850667668)) (lf 1630403) (lf 1621353597059760200) (lf 7526983234382605828120))) (node (node (node (lf 10000375941) (lf 756691607138664478) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 101165136543766) (lf 57727112224777) (lf 57727112224777)) (lf 120960037978252) (lf 3195173)) (node (node (lf 112710479093899) (lf 100067101294636) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 828752498369429540) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8191327264458147414166) (lf 3309929)) (node (node (lf 7822230220957885309060) (lf 109959484866624) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 94905178124558540946620442) (lf 53332690018385) (lf 12080144436)) (node (node (lf 990878240020267148) (lf 738665112927502344) (lf 990878240020267148) (lf 990878240020267148)) (lf 125907840311429) (lf 7852679219) (lf 819738701508034584))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 108862791794726) (lf 15772000427) (lf 15772000427)) (lf 6510223437) (lf 3178809)) (node (node (lf 96217938911371) (lf 11543740460) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 1098979471933636664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441764505) (lf 3416479)) (node (node (lf 100615985488007) (lf 13422788680) (lf 100615985488007) (lf 100615985488007)) (lf 8389107765) (lf 1876131) (lf 8322048064)) (node (node (lf 319523) (lf 74774039298056) (lf 319523) (lf 319523)) (lf 44535120453701) (lf 1103514964915290292) (lf 10201563160)))) (node (node (node (node (lf 1204357) (lf 95667980976156) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 6051198666989325418510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 118760746303684) (lf 3449251)) (node (node (lf 92919001325703) (lf 95668786282536) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142112669538808283150) (lf 13288210502) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 134704738771141) (lf 3359055)) (node (node (lf 7748434236364146507923) (lf 11677958190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653868811560468630) (lf 1827027) (lf 86865915412510)) (node (node (lf 10330573028832560971784) (lf 13153894427) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1564831) (lf 134155788124324) (lf 1597536))) (node (node (node (lf 2483101701) (lf 918820092333621276) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1098956382189256718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 100344237589254090412032012) (lf 3375389)) (node (node (lf 13624254603) (lf 11275305000) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 16375513192) (lf 12282405043) (lf 12282405043)) (lf 103367511432038939215151126) (lf 3408225)) (node (node (lf 117108525703317) (lf 100062001102902) (lf 117108525703317) (lf 117108525703317)) (lf 833265998702641304) (lf 14832804045) (lf 11543273516)) (node (node (lf 237595) (lf 107761266884616) (lf 237595) (lf 237595)) (lf 46734412161093) (lf 1621353597059530792) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 94568603549726) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 135249997512726) (lf 92919941079177) (lf 92919941079177)) (lf 7449698375) (lf 3211559)) (node (node (lf 112711552835717) (lf 11543248940) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 1098968476817358884) (lf 99517816152213) (lf 99517816152213)) (lf 9076798001593970114710) (lf 3162479)) (node (node (lf 47832447049751) (lf 116554675683392) (lf 47832447049751) (lf 47832447049751)) (lf 1564851) (lf 1585320401457348688) (lf 13087719478)) (node (node (lf 1302559) (lf 747672311913824264) (lf 1302559) (lf 1302559)) (lf 8412670172895966150788) (lf 2007157) (lf 83571205734424))) (node (node (node (lf 13355786375) (lf 10603724830) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 11140972582) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 3506491)) (node (node (lf 95667109314694) (lf 819750796135940142) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 972886377069412422) (lf 1499191) (lf 1499191)) (lf 119311374647448) (lf 3539325)) (node (node (lf 7895918115861830975622) (lf 13690994764) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685058221) (lf 1990891) (lf 954875282128011340)) (node (node (lf 1368227) (lf 7231790286609372577804) (lf 1368227) (lf 1368227)) (lf 48933703852103) (lf 1684411689229664310) (lf 6715326497336932417564)))) (node (node (node (node (lf 1204359) (lf 810733703155580956) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 91268994875406) (lf 30239724199943) (lf 30239724199943)) (lf 118760746303624) (lf 3211529)) (node (node (lf 110511187370117) (lf 900812289283194920) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 135253218738246) (lf 11745452199) (lf 11745452199)) (lf 134704470204565) (lf 3424597)) (node (node (lf 46732801155093) (lf 98964368523316) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 1663131) (lf 10603749406)) (node (node (lf 101715094462601) (lf 1269868) (lf 101715094462601) (lf 101715094462601)) (lf 175926223028284) (lf 7047274535) (lf 1597564))) (node (node (node (lf 4630618117) (lf 954848891231698972) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 108861583835156) (lf 31338833174565) (lf 31338833174565)) (lf 100344827939109294114897932) (lf 3490077)) (node (node (lf 1155085) (lf 810742495222071340) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 16375513198) (lf 1482805) (lf 1482805)) (lf 135804250415303) (lf 3514795)) (node (node (lf 99516339626117) (lf 7896125297933001785398) (lf 99516339626117) (lf 99516339626117)) (lf 101716906541208) (lf 794719) (lf 11678277678)) (node (node (lf 1269907) (lf 9127657480) (lf 1269907) (lf 1269907)) (lf 117111747322053) (lf 15772246187) (lf 94568200896536))) (node (node (node (lf 1006706695) (lf 783713203023888414) (lf 1006706695) (lf 1006706695)) (node (lf 12416524453) (lf 11006509092) (lf 12416524453) (lf 12416524453)) (lf 12322920488879407054862) (lf 3359023)) (node (node (lf 918828891447050372) (lf 900814491796176940) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 972868785957175334) (lf 134702591025317) (lf 134702591025317)) (lf 53332287348809) (lf 3162487)) (node (node (lf 87421443301511) (lf 786496) (lf 87421443301511) (lf 87421443301511)) (lf 855787295240175770) (lf 827459) (lf 112155286855744)) (node (node (lf 10551960982613777399822) (lf 9002839845076273135624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 127008023060679) (lf 68727329300533) (lf 7896125281440327368728))) (node (node (node (lf 11208417415) (lf 7822338308443889827870) (lf 11208417415) (lf 11208417415)) (node (lf 11068316684945203691532) (lf 12348686392) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1744981) (lf 3440961)) (node (node (lf 5435940877) (lf 95663954591790) (lf 5435940877) (lf 5435940877)) (lf 93696104730989123407855638) (lf 778333) (lf 918823944382414872)) (node (node (lf 13745439023113) (lf 14228095060) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 7315726437) (lf 112158508154947)) (node (node (lf 88255274378863047984037892) (lf 101164465455116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 57729259986953) (lf 16577781943) (lf 7822131141761518780444))))) (node (node (node (node (node (lf 548869) (lf 92369446043676) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 9396092940) (lf 125906229469349) (lf 125906229469349)) (lf 57730333810761) (lf 14020088513050675216444)) (node (node (lf 1677795335) (lf 117658348077086) (lf 1677795335) (lf 1677795335)) (node (lf 12684992677) (lf 135252279214136) (lf 12684992677) (lf 12684992677)) (lf 64327135043605) (lf 3195205)) (node (node (lf 149538950201352) (lf 918829987938271278) (lf 149538950201352) (lf 149538950201352)) (lf 135801968418967) (lf 778315) (lf 918823944650850332)) (node (node (lf 48932092846103) (lf 10403020812) (lf 48932092846103) (lf 48932092846103)) (lf 4228309023) (lf 7315693637) (lf 14228676692))) (node (node (node (lf 1597579) (lf 954848888547180572) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 118756785979406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 13758980235) (lf 3457297)) (node (node (lf 900812293645844612) (lf 109962437656616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745468585) (lf 16375513168) (lf 11745468585) (lf 11745468585)) (lf 9003002017000365523092) (lf 3359067)) (node (node (lf 99516071190675) (lf 918833288352202804) (lf 99516071190675) (lf 99516071190675)) (lf 31339638497305) (lf 8389402717) (lf 900812289283219496)) (node (node (lf 119309428007049) (lf 16509788278) (lf 119309428007049) (lf 119309428007049)) (lf 614467) (lf 16577781959) (lf 6346391613663047041048))) (node (node (node (lf 10000343173) (lf 7527028273677414498334) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 134150351650836) (lf 57727112241161) (lf 57727112241161)) (lf 112713499443340) (lf 3490079)) (node (node (lf 5167751181) (lf 7822239236948668891180) (lf 5167751181) (lf 5167751181)) (node (lf 64325255864357) (lf 747687705076613156) (lf 64325255864357) (lf 64325255864357)) (lf 135804653068439) (lf 3342691)) (node (node (lf 7822122132367603810436) (lf 12214829110) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 516123) (lf 1827031) (lf 98962489499700)) (node (node (lf 10478164998020038606860) (lf 6789140484234552836104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 125907571875973) (lf 13429720636300764741676) (lf 7822230218754297856024))) (node (node (node (lf 2617368583) (lf 98966650126366) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 135250937036836) (lf 3154485291) (lf 3154485291)) (lf 663625) (lf 3424565)) (node (node (lf 253967) (lf 954857687324721196) (lf 253967) (lf 253967)) (node (lf 134702322458773) (lf 101162049732664) (lf 134702322458773) (lf 134702322458773)) (lf 12691760790363645214744) (lf 3219847)) (node (node (lf 118209782161559) (lf 117661166649416) (lf 118209782161559) (lf 118209782161559)) (lf 8389140541) (lf 1925349) (lf 1335360)) (node (node (lf 999903581552459918) (lf 972852292208951304) (lf 999903581552459918) (lf 999903581552459918)) (lf 8486466154191170060422) (lf 134706416615604) (lf 117657945423896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704906136551452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 828739302619283468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 110514274869385) (lf 3219847)) (node (node (lf 4899151881) (lf 774711501327269928) (lf 4899151881) (lf 4899151881)) (node (lf 1433647) (lf 13154189380) (lf 1433647) (lf 1433647)) (lf 102762974726246480931749908) (lf 3391821)) (node (node (lf 3422724115) (lf 117659421818926) (lf 3422724115) (lf 3422724115)) (lf 9076653869361651925142) (lf 1810643) (lf 774708756708950046)) (node (node (lf 48932092846089) (lf 11007123492) (lf 48932092846089) (lf 48932092846089)) (lf 1564855) (lf 16443547845) (lf 14362894422))) (node (node (node (lf 1089541) (lf 900805693824106524) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 134149948997646) (lf 100617059360903) (lf 100617059360903)) (lf 44535388872717) (lf 3195157)) (node (node (lf 1006739467) (lf 117659019165736) (lf 1006739467) (lf 1006739467)) (node (lf 11678351528) (lf 14496415832) (lf 11678351528) (lf 11678351528)) (lf 47834326425623) (lf 3539291)) (node (node (lf 117110136283283) (lf 98964368785460) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974297) (lf 8389369933) (lf 94568939257900)) (node (node (lf 7969822186296669536392) (lf 90169080578056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1663171) (lf 1621353597059760168) (lf 86871619387416))) (node (node (node (lf 11074117765) (lf 774706001621647390) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 107762206408726) (lf 57728185999369) (lf 57728185999369)) (lf 7449747527) (lf 3227941)) (node (node (lf 112711552835723) (lf 954857684640202796) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 9002839860469435924516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9076798002144061571222) (lf 3342697)) (node (node (lf 1237015) (lf 112156629106752) (lf 1237015) (lf 1237015)) (lf 1564861) (lf 12986944728738600517712) (lf 13087703092)) (node (node (lf 990895282651873428) (lf 9002749773083725561864) (lf 990895282651873428) (lf 990895282651873428)) (lf 7822338331541218279556) (lf 16577896691) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 918821190502973470) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 11140726822) (lf 11745452171) (lf 11745452171)) (lf 6510223433) (lf 3211577)) (node (node (lf 96217938911367) (lf 98967723868206) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7969885260326791331908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 119311441666201) (lf 3441021)) (node (node (lf 118208171532423) (lf 116561923440716) (lf 118208171532423) (lf 118208171532423)) (lf 4094009373) (lf 1925351) (lf 13423108168)) (node (node (lf 352291) (lf 1098953083654569992) (lf 352291) (lf 352291)) (lf 48933166964805) (lf 134705476960436) (lf 6198817663272125448220)))) (node (node (node (node (lf 1335429) (lf 6715425576528734748700) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 9002677718788222386190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 972888033719779464) (lf 3482023)) (node (node (lf 110511187370119) (lf 810740298346299432) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328842320922066958) (lf 118760544075846) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 119311307415701) (lf 3457359)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 1827019) (lf 918821190502998046)) (node (node (lf 84122774184073) (lf 13288128539) (lf 84122774184073) (lf 84122774184073)) (lf 1441187619047702584) (lf 1892455) (lf 8322285635))) (node (node (node (lf 4630585349) (lf 112160655638556) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 90169885884436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 100344827885064449117683724) (lf 3391773)) (node (node (lf 11476787339) (lf 783720897457799212) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 16509747304) (lf 12148170899) (lf 12148170899)) (lf 119311441748167) (lf 3440993)) (node (node (lf 99516071190661) (lf 12214337590) (lf 99516071190661) (lf 99516071190661)) (lf 101717040857256) (lf 14832803997) (lf 13087637548)) (node (node (lf 253979) (lf 108860778528776) (lf 253979) (lf 253979)) (lf 97926681115943860034904130) (lf 1621353596925313064) (lf 774702703086764056))) (node (node (node (lf 13221798021) (lf 774706005648179230) (lf 13221798021) (lf 13221798021)) (node (lf 12416524455) (lf 91270471270436) (lf 12416524455) (lf 12416524455)) (lf 5033746447) (lf 3326247)) (node (node (lf 112711552966797) (lf 94566322012204) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447589) (lf 828753596270444582) (lf 103916265447589) (lf 103916265447589)) (lf 1777753) (lf 3211631)) (node (node (lf 87421443301523) (lf 14227767360) (lf 87421443301523) (lf 87421443301523)) (lf 1564843) (lf 1585320401457315920) (lf 100063880175670)) (node (node (lf 10551816850382935736334) (lf 747672312182259720) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1630279) (lf 68727329415253) (lf 900803494800850968))) (node (node (node (lf 10134610055) (lf 86869740617758) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964965) (lf 135251071254566) (lf 59926403964965) (lf 59926403964965)) (lf 14295916691) (lf 3350935)) (node (node (lf 95668115988618) (lf 100067235512366) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772796967) (lf 972886378143219782) (lf 31339772796967) (lf 31339772796967)) (lf 977398781112287384) (lf 3383707)) (node (node (lf 7896026202252887867526) (lf 13691224140) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685058205) (lf 1990851) (lf 112156629106755)) (node (node (lf 1400995) (lf 82472767504396) (lf 1400995) (lf 1400995)) (lf 57729796874311) (lf 16577880279) (lf 711654507326717980)))) (node (node (node (node (lf 1335431) (lf 819740898383806492) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 101164599672846) (lf 56628540203047) (lf 56628540203047)) (lf 118760746287240) (lf 3260681)) (node (node (lf 110512261111941) (lf 92365419708456) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745452175) (lf 14496235600) (lf 11745452175) (lf 11745452175)) (lf 9003002018649834406084) (lf 3359063)) (node (node (lf 46732801187861) (lf 900818887963639860) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558553) (lf 999920077649821850) (lf 13087522846)) (node (node (lf 119307280507017) (lf 16375513115) (lf 119307280507017) (lf 119307280507017)) (lf 175926223028280) (lf 7986864231) (lf 6346382606463792283672))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 9932767252) (lf 22542605918217) (lf 22542605918217)) (lf 112713566560397) (lf 3522845)) (node (node (lf 24740957888523) (lf 7822230229749414133804) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579237) (lf 16509747310) (lf 31339638579237) (lf 31339638579237)) (lf 119311441649815) (lf 3539297)) (node (node (lf 117108525670533) (lf 112162400469046) (lf 117108525670533) (lf 117108525670533)) (lf 516157) (lf 6510338079) (lf 13087653934)) (node (node (lf 1269899) (lf 9127690248) (lf 1269899) (lf 1269899)) (lf 125907840344261) (lf 15772237994) (lf 774702707113295896))) (node (node (node (lf 1543577607) (lf 95668115193886) (lf 1543577607) (lf 1543577607)) (node (lf 11342749833) (lf 118758262374436) (lf 11342749833) (lf 11342749833)) (lf 12322920488879407022094) (lf 3408175)) (node (node (lf 918828892453707914) (lf 918828888426643500) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025301) (lf 91266713714726) (lf 134702591025301) (lf 134702591025301)) (lf 53332287348761) (lf 3252619)) (node (node (lf 100615985504407) (lf 8322285632) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 843843) (lf 116553870237760)) (node (node (lf 105014031999119) (lf 7969876220142187741192) (lf 105014031999119) (lf 105014031999119)) (lf 118210990497927) (lf 68727329169461) (lf 112160387203096))) (node (node (node (lf 13355901063) (lf 918821191845249054) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 118759604551736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 46734814781461) (lf 3473729)) (node (node (lf 5435940873) (lf 11677466670) (lf 5435940873) (lf 5435940873)) (lf 101717107957927) (lf 761931) (lf 107212585041944)) (node (node (lf 31337759301653) (lf 14362083414) (lf 31337759301653) (lf 31337759301653)) (lf 4362592311) (lf 7852597349) (lf 112163273277516)) (node (node (lf 88255274414891845003001860) (lf 107761535320076) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 57729796874309) (lf 16577650871) (lf 86871887822876))))) (node (node (node (node (node (lf 286727) (lf 756690507627036700) (lf 286727) (lf 286727)) (node (lf 99517413499013) (lf 134149814779916) (lf 99517413499013) (lf 99517413499013)) (lf 57729796874249) (lf 14020088513050138345532)) (node (node (lf 2751537159) (lf 10603986974) (lf 2751537159) (lf 2751537159)) (node (lf 11611185293) (lf 108864805060676) (lf 11611185293) (lf 11611185293)) (lf 102762974726248130400632900) (lf 3293509)) (node (node (lf 149538950184968) (lf 112161863598126) (lf 149538950184968) (lf 149538950184968)) (lf 135801968320663) (lf 680011) (lf 10940022812)) (node (node (lf 31337759285257) (lf 10403037198) (lf 31337759285257) (lf 31337759285257)) (lf 4228243487) (lf 7315693605) (lf 116556554731587))) (node (node (node (lf 1335443) (lf 85768349941788) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 9530310670) (lf 100617059377319) (lf 100617059377319)) (lf 1053954476615417994) (lf 3490065)) (node (node (lf 7379454317793297612932) (lf 112161460944936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433773) (lf 16509747280) (lf 1433773) (lf 1433773)) (lf 9003002018649834291348) (lf 3391835)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (lf 35737953443865) (lf 6510321693) (lf 11275624488)) (node (node (lf 828746454143238280) (lf 76974940848136) (lf 828746454143238280) (lf 828746454143238280)) (lf 680003) (lf 16577781927) (lf 6641539518842936737816))) (node (node (node (lf 11074084997) (lf 756691605259616286) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 135249863294996) (lf 31338833158153) (lf 31338833158153)) (lf 120960038027404) (lf 3522847)) (node (node (lf 42334217805837) (lf 7896026213243641315372) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 747687705345048612) (lf 64325255864341) (lf 64325255864341)) (lf 135804116066455) (lf 3178857)) (node (node (lf 7822230220957885309074) (lf 109957605818432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1007679) (lf 14967038111) (lf 107214464090164)) (node (node (lf 103914386137229) (lf 7969732104954111623176) (lf 103914386137229) (lf 103914386137229)) (lf 125908377247941) (lf 1648378493627318318) (lf 98966247473176))) (node (node (node (lf 2617434119) (lf 810734802667208734) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 101166210285606) (lf 11745468587) (lf 11745468587)) (lf 794705) (lf 3359031)) (node (node (lf 385039) (lf 117659287601196) (lf 385039) (lf 385039)) (node (lf 6936804533563976614036) (lf 1098979471933440056) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12691792317210438467608) (lf 3375485)) (node (node (lf 100615985488019) (lf 13422559304) (lf 100615985488019) (lf 100615985488019)) (lf 4094074925) (lf 1990885) (lf 548928)) (node (node (lf 8191210140077751713934) (lf 74774173319176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1035945575395639430) (lf 134706416484532) (lf 963853891463200792)))) (node (node (node (node (lf 1106053) (lf 783712101364776988) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 9002839847275296391180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 119310502125705) (lf 3260675)) (node (node (lf 4899282953) (lf 94569274638376) (lf 4899282953) (lf 4899282953)) (node (lf 61026049810471) (lf 134153572876356) (lf 61026049810471) (lf 61026049810471)) (lf 134704470319301) (lf 3457357)) (node (node (lf 10134659219) (lf 11677728814) (lf 10134659219) (lf 10134659219)) (lf 9076626847213796245654) (lf 1810635) (lf 774706001822973982)) (node (node (lf 10330573028832560988180) (lf 12348489755) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12819226783) (lf 16443547813) (lf 1335392))) (node (node (node (lf 872488965) (lf 109961632350236) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 135249460641806) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 59928820162573) (lf 3277077)) (node (node (lf 9597722763) (lf 11275075624) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 134154915053656) (lf 1466419) (lf 1466419)) (lf 103367511432038939215151174) (lf 3318163)) (node (node (lf 86321931657349) (lf 12080611380) (lf 86321931657349) (lf 86321931657349)) (lf 101717107875993) (lf 6241755165) (lf 94562496806956)) (node (node (lf 972878684850667656) (lf 91268592222216) (lf 972878684850667656) (lf 972878684850667656)) (lf 1728707) (lf 13282128667113555558440) (lf 711652312329994264))) (node (node (node (lf 13221601413) (lf 7527046288075924013086) (lf 13221601413) (lf 13221601413)) (node (lf 11342766245) (lf 108861718052886) (lf 11342766245) (lf 11342766245)) (lf 5436399631) (lf 3309861)) (node (node (lf 95118293049477) (lf 963864884029161516) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 972867686445547556) (lf 101716973740197) (lf 101716973740197)) (lf 9076770979996205891734) (lf 3195245)) (node (node (lf 30238650343447) (lf 13690830912) (lf 30238650343447) (lf 30238650343447)) (lf 1548467) (lf 12986944728738600517712) (lf 98964368547892)) (node (node (lf 990895282651873420) (lf 6789149491433807593480) (lf 990895282651873420) (lf 990895282651873420)) (lf 8412634141899923931268) (lf 16577880275) (lf 918817891968090136))) (node (node (node (lf 10134560903) (lf 954849988058808350) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 118758396592166) (lf 15772016811) (lf 15772016811)) (lf 1728595) (lf 3359035)) (node (node (lf 783713206178758790) (lf 819750793988456494) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 891820485338775620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 119311307448473) (lf 3473789)) (node (node (lf 118209782210711) (lf 954875279510765644) (lf 118209782210711) (lf 118209782210711)) (lf 8389107757) (lf 1892547) (lf 13422362691)) (node (node (lf 417827) (lf 78074720927756) (lf 417827) (lf 417827)) (lf 57729259987013) (lf 2023543) (lf 6346391615862070296604)))) (node (node (node (node (lf 1597573) (lf 810733701276532764) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 82472901722126) (lf 1368103) (lf 1368103)) (lf 110514207752328) (lf 3514795)) (node (node (lf 110512261111943) (lf 98967321215016) (lf 110512261111943) (lf 110512261111943)) (node (lf 11142328850567594852366) (lf 13288407110) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 134704738771093) (lf 3539279)) (node (node (lf 29139004497941) (lf 98962489475124) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558581) (lf 1826971) (lf 963857187447791646)) (node (node (lf 101715094462613) (lf 14496235547) (lf 101715094462613) (lf 101715094462613)) (lf 1441187619047702584) (lf 7449944167) (lf 1335420))) (node (node (node (lf 1409392645) (lf 918820094212669468) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 101165002326036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 100344827939109294114947084) (lf 3440925)) (node (node (lf 13624270987) (lf 783720899605282860) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 16375513196) (lf 16308936883) (lf 16308936883)) (lf 135804250415315) (lf 3473761)) (node (node (lf 117108257235077) (lf 100063880151094) (lf 117108257235077) (lf 117108257235077)) (lf 101717040857240) (lf 14832738461) (lf 94566322036780)) (node (node (lf 1286299) (lf 9127460872) (lf 1286299) (lf 1286299)) (lf 97926681079912863791333380) (lf 1925227) (lf 7527046284777389129752))) (node (node (node (lf 7231862348606289805445) (lf 783713200876404766) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766217) (lf 101166076067876) (lf 11342766217) (lf 11342766217)) (lf 7449665551) (lf 3391789)) (node (node (lf 774704907278172292) (lf 900814489917128748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702859493557) (lf 828753597881057318) (lf 134702859493557) (lf 134702859493557)) (lf 53332287348821) (lf 3285391)) (node (node (lf 100615582834835) (lf 116556554731584) (lf 100615582834835) (lf 100615582834835)) (lf 1466539) (lf 1585320401323098192) (lf 109955995164736)) (node (node (lf 10551960965571011592206) (lf 9002758780282980319240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 5839069255) (lf 68727329415221) (lf 109961363914776))) (node (node (node (lf 11208351879) (lf 900806793335734302) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 107764488110136) (lf 59927477723173) (lf 59927477723173)) (lf 14430134419) (lf 3375425)) (node (node (lf 95668115988614) (lf 918829986595995694) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772698647) (lf 118754235842640) (lf 31339772698647) (lf 31339772698647)) (lf 119311374549144) (lf 734172511369134104)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12684992669) (lf 1990819) (lf 13690830915)) (node (node (lf 1466531) (lf 90169349013516) (lf 1466531) (lf 1466531)) (lf 57730333745223) (lf 16577880247) (lf 7379409283991684235292)))) (node (node (node (node (lf 1597575) (lf 819740900531290140) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 107761669537806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1663051) (lf 3293449)) (node (node (lf 110512261243017) (lf 11274813480) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 852048) (lf 12819226791) (lf 12819226791)) (lf 8117540287063797563540) (lf 3424599)) (node (node (lf 83417800140907063963435012) (lf 7822338320538517733428) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339772715033) (lf 1810525) (lf 86869740642334)) (node (node (lf 119309428007063) (lf 16375832692) (lf 119309428007063) (lf 119309428007063)) (lf 175926223011896) (lf 7449927751) (lf 7526974227183351070744))) (node (node (node (lf 4630683653) (lf 10469769244) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 118757188632596) (lf 57727112241189) (lf 57727112241189)) (lf 121509793800333) (lf 3359007)) (node (node (lf 3020005381) (lf 98967589650476) (lf 3020005381) (lf 3020005381)) (node (lf 31339638579221) (lf 135256305746036) (lf 31339638579221) (lf 31339638579221)) (lf 135804250415255) (lf 3195235)) (node (node (lf 117110136348821) (lf 918834387863830582) (lf 117110136348821) (lf 117110136348821)) (lf 1007677) (lf 778327) (lf 98960543318068)) (node (node (lf 1286173) (lf 134149546344456) (lf 1286173) (lf 1286173)) (lf 112713432342661) (lf 68726792478765) (lf 783709902341521432))) (node (node (node (lf 2617319431) (lf 810734798640676894) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 11006705700) (lf 101716168319113) (lf 101716168319113)) (lf 6510223437) (lf 3457327)) (node (node (lf 918828892453707908) (lf 112161729380396) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915996881045) (lf 1098969576328986662) (lf 103915996881045) (lf 103915996881045)) (lf 53332287332425) (lf 3277175)) (node (node (lf 118208171548823) (lf 1015872) (lf 118208171548823) (lf 118208171548823)) (lf 4362575925) (lf 942147) (lf 117653516083264)) (node (node (lf 855771350710796430) (lf 882780300735184904) (lf 855771350710796430) (lf 855771350710796430)) (lf 1035945575462789314) (lf 134706483601589) (lf 918817895189413912))) (node (node (node (lf 13356032135) (lf 112160789856286) (lf 13356032135) (lf 13356032135)) (node (lf 11611234469) (lf 12348883000) (lf 11611234469) (lf 11611234469)) (lf 64327403610181) (lf 3506497)) (node (node (lf 5435924489) (lf 95665833639982) (lf 5435924489) (lf 5435924489)) (lf 105015777091751) (lf 1007709) (lf 10939990040)) (node (node (lf 48929945346069) (lf 14362312790) (lf 48929945346069) (lf 48929945346069)) (lf 4362592303) (lf 7047258181) (lf 116554675683395)) (node (node (lf 88255274414894044026257412) (lf 108861046964236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 57730333745221) (lf 1112522164304265398) (lf 711654511353249820))))) (node (node (node (node (node (lf 548871) (lf 6641602571436743295004) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 135249326424076) (lf 125906229502117) (lf 125906229502117)) (lf 57730333745161) (lf 2023615)) (node (node (lf 4899020807) (lf 10604216350) (lf 4899020807) (lf 4899020807)) (node (lf 12684992653) (lf 13153992772) (lf 12684992653) (lf 12684992653)) (lf 102762089264516544363790356) (lf 3162439)) (node (node (lf 1204243) (lf 918829989817319470) (lf 1204243) (lf 1204243)) (lf 7010591510958326464662) (lf 104576584825608356753915930) (lf 10469531676)) (node (node (lf 48929945329673) (lf 9932333076) (lf 48929945329673) (lf 48929945329673)) (lf 12819292335) (lf 7852564517) (lf 14362632278))) (node (node (node (lf 1597587) (lf 10469507100) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 9530343438) (lf 127005338443943) (lf 127005338443943)) (lf 1679437) (lf 3522833)) (node (node (lf 900812294652502150) (lf 116559507521576) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1433769) (lf 14496366680) (lf 1433769) (lf 1433769)) (lf 1761367) (lf 3440987)) (node (node (lf 99516339626131) (lf 954862085371232308) (lf 99516339626131) (lf 99516339626131)) (lf 11511025036863824265240) (lf 8389369941) (lf 810742501865848876)) (node (node (lf 972861642219094152) (lf 78074452492296) (lf 972861642219094152) (lf 972861642219094152)) (lf 1614019) (lf 15503777959) (lf 711652308303462424))) (node (node (node (lf 13221568645) (lf 92369580261406) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 91269531746326) (lf 57728185999397) (lf 57728185999397)) (lf 990904631520952460) (lf 3178789)) (node (node (lf 95118293049483) (lf 819749696624312364) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 9002758795676143108132) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061571270) (lf 3211625)) (node (node (lf 7822230218758660702340) (lf 13422362688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 417835) (lf 1826975) (lf 12080930868)) (node (node (lf 846763051944411276) (lf 738665112659066888) (lf 846763051944411276) (lf 846763051944411276)) (lf 117111747289221) (lf 1990771) (lf 810731504132325400))) (node (node (node (lf 4764917767) (lf 819742000042917918) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 107763280150566) (lf 11611234443) (lf 11611234443)) (lf 5436448841) (lf 3424567)) (node (node (lf 3154370575) (lf 11543511084) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 9002983986652628320312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 119311441764553) (lf 3391869)) (node (node (lf 118208171532435) (lf 109959485063240) (lf 118208171532435) (lf 118208171532435)) (lf 4094074909) (lf 1876163) (lf 1597504)) (node (node (lf 303139) (lf 972852293282758664) (lf 303139) (lf 303139)) (lf 1646665) (lf 1103514964915290292) (lf 10201333784)))) (node (node (node (node (lf 1138821) (lf 783712103512260636) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 76972793921548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 119310502109321) (lf 3293443)) (node (node (lf 79791760605869319544422404) (lf 774711503206318120) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 135253084520516) (lf 61026049777679) (lf 61026049777679)) (lf 121510599237829) (lf 3490125)) (node (node (lf 12013723795) (lf 95665833902126) (lf 12013723795) (lf 12013723795)) (lf 9076653869361651826838) (lf 1810587) (lf 783715955963707422)) (node (node (lf 10330573028832560988168) (lf 12349300792) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1564847) (lf 15369543845) (lf 786499))) (node (node (node (lf 1409359877) (lf 900805695703154716) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 9002902898769591320590) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 59928551661581) (lf 3424537)) (node (node (lf 11476770955) (lf 92367299018792) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 135254426697816) (lf 3691421747) (lf 3691421747)) (lf 103366625961301253300994070) (lf 3375457)) (node (node (lf 99516339658901) (lf 954863182198341686) (lf 99516339658901) (lf 99516339658901)) (lf 101716973658265) (lf 8389369885) (lf 11544059948)) (node (node (lf 972878684850651272) (lf 101164197019656) (lf 972878684850651272) (lf 972878684850651272)) (lf 1613893) (lf 13282128667113555558440) (lf 756688306724732952))) (node (node (node (lf 11074183301) (lf 774706003769131038) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335525) (lf 134150485868566) (lf 101716168335525) (lf 101716168335525)) (lf 7449747471) (lf 3162407)) (node (node (lf 112710479093893) (lf 94564442964012) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740181) (lf 90167202086948) (lf 101716973740181) (lf 101716973740181)) (lf 9076798002144061472918) (lf 3244397)) (node (node (lf 47830836387863) (lf 112158508154944) (lf 47830836387863) (lf 47830836387863)) (lf 1548459) (lf 1585320401457348696) (lf 12214362166)) (node (node (lf 8117414155484147122316) (lf 7969741112153366380552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8412670170696942895236) (lf 16577880243) (lf 10201071640))) (node (node (node (lf 11208302727) (lf 86867861569566) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 11140923430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5839167571) (lf 3391803)) (node (node (lf 86871016292486) (lf 7896026214343152943150) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 972885278631592004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 119311374647496) (lf 3506557)) (node (node (lf 6715326495144419672198) (lf 117661435084876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389107741) (lf 1892515) (lf 13423370312)) (node (node (lf 1351843) (lf 81373255860236) (lf 1351843) (lf 1351843)) (lf 40136939708425) (lf 1684411689229664342) (lf 6641539521041959993372)))) (node (node (node (node (lf 1138823) (lf 98966515908636) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 90169483231246) (lf 30239724216359) (lf 30239724216359)) (lf 972888033719779464) (lf 3547567)) (node (node (lf 92919001325701) (lf 819747497601056808) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328850567594819598) (lf 13288439878) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 134705007206597) (lf 3391829)) (node (node (lf 46731190542357) (lf 12080119860) (lf 46731190542357) (lf 46731190542357)) (lf 31339772813337) (lf 1728715) (lf 10940039198)) (node (node (lf 119307280507029) (lf 1269864) (lf 119307280507029) (lf 119307280507029)) (lf 1441187619047702584) (lf 7047274567) (lf 1015875))) (node (node (node (lf 2483134469) (lf 116558702215196) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 107762072190996) (lf 1384489) (lf 1384489)) (lf 100344827939107644646129676) (lf 3473693)) (node (node (lf 7453250302387237781643) (lf 95669054717996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 16509747308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 122610110881991) (lf 3490145)) (node (node (lf 117110136316053) (lf 900819987475267638) (lf 117110136316053) (lf 117110136316053)) (lf 101717040758936) (lf 6510338135) (lf 95668450885678)) (node (node (lf 1302683) (lf 118756383326216) (lf 1302683) (lf 1302683)) (lf 97926681115941660810297348) (lf 7449976939) (lf 7895981166252251250712))) (node (node (node (lf 1105927) (lf 7895990176750040891422) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 107763145932836) (lf 101716168335497) (lf 101716168335497)) (lf 12322848423588385046542) (lf 3457325)) (node (node (lf 918820095354028164) (lf 109962706092076) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973625493) (lf 91266445082662) (lf 101716973625493) (lf 101716973625493)) (lf 48934106603545) (lf 3482023)) (node (node (lf 118207768879251) (lf 14362001472) (lf 118207768879251) (lf 118207768879251)) (lf 1400987) (lf 843877) (lf 112161125400640)) (node (node (lf 10551960982613777399830) (lf 828737105206640648) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 98531217821732469624815622) (lf 68727329300565) (lf 7822338305145354944536))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 108863999754296) (lf 59926403915789) (lf 59926403915789)) (lf 8929188018558074372242) (lf 3408193)) (node (node (lf 1006739465) (lf 954858784151830574) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730989123407855654) (lf 7382827088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 119311240331416) (lf 774708756306296856)) (node (node (lf 1253401) (lf 14227865684) (lf 1253401) (lf 1253401)) (lf 103915929829532) (lf 8929278100447367282850) (lf 13691805772)) (node (node (lf 29140078370853) (lf 91268860657676) (lf 29140078370853) (lf 29140078370853)) (lf 48933166964745) (lf 16577781975) (lf 7526983236581629083676)))) (node (node (node (node (lf 1204363) (lf 100066027552796) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 108861181181966) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 630859) (lf 3326217)) (node (node (lf 756688309476966532) (lf 7527172394363048755240) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745419407) (lf 884816) (lf 11745419407) (lf 11745419407)) (lf 9003002018649834406036) (lf 3178841)) (node (node (lf 83418980840614172431630340) (lf 918833286473154612) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 35737953542185) (lf 6510321749) (lf 774711505823563816)) (node (node (lf 101715094446217) (lf 16509747227) (lf 101715094446217) (lf 101715094446217)) (lf 565315) (lf 7449927719) (lf 85772107743256))) (node (node (node (lf 4630814725) (lf 10469998620) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 9932963860) (lf 31338833174537) (lf 31338833174537)) (lf 120960038027460) (lf 3408159)) (node (node (lf 3020136461) (lf 810742499248603180) (lf 3020136461) (lf 3020136461)) (node (lf 64325255864371) (lf 6789149506826970382372) (lf 64325255864371) (lf 64325255864371)) (lf 135804116164807) (lf 3260771)) (node (node (lf 117110136283269) (lf 116560447045686) (lf 117110136283269) (lf 117110136283269)) (lf 516147) (lf 6376054815) (lf 918833290969448500)) (node (node (lf 10478164980977407000588) (lf 135249057988616) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 125908377215173) (lf 68726792429613) (lf 783709904489005080))) (node (node (node (lf 4764803079) (lf 7527082316872943042590) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 11006754852) (lf 12416524425) (lf 12416524425)) (lf 663629) (lf 3506479)) (node (node (lf 1171471) (lf 918828890305691692) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 9002893914660080746552) (lf 134702859460773) (lf 134702859460773)) (lf 53332287332377) (lf 3449251)) (node (node (lf 100615582834823) (lf 112163608428616) (lf 100615582834823) (lf 100615582834823)) (lf 4362575917) (lf 106994141370981130044981282) (lf 13087014976)) (node (node (lf 999886538786652302) (lf 891787498379329544) (lf 999886538786652302) (lf 999886538786652302)) (lf 963880284776317062) (lf 134705544077493) (lf 116558433779736))) (node (node (node (lf 7305658333200028598407) (lf 116558836432926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234445) (lf 12348932152) (lf 11611234445) (lf 11611234445)) (lf 48933972254741) (lf 3522881)) (node (node (lf 149534520999944) (lf 900815589428756526) (lf 149534520999944) (lf 149534520999944)) (lf 135802102669479) (lf 761883) (lf 10201096216)) (node (node (lf 31337759301641) (lf 1015904) (lf 31337759301641) (lf 31337759301641)) (lf 4362592287) (lf 7047258149) (lf 14228414548)) (node (node (lf 99517413531813) (lf 9395896332) (lf 99517413531813) (lf 99517413531813)) (lf 48933166948361) (lf 1024123) (lf 7379454319987958022172))))))
set_option maxRecDepth 524288 in
private def p19506 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fde03b8b5897cb15ec5d946cb8b4a2f92361c3b909e1187e365861e8ce7067c5fb46538ca6157c33986c297f70ea403d84c507c51b8e298849e87c30ea403883e08d9b1b8c3664bf983422fde02180a48cdb1bcc33683488dc3068434fc0430141138e34386e10d3e138a5a6c1f11699129624a84f68943128428584a4879f0e9c1e74bf58a6607225f9c04101452fc617a822297df0a6c1ac4bed8b6e170a5f5c28b01e110f621e843b0a351af637186bd0abd2fa60f882328db31b8436c40af815e07141ac4be7871e0d625f2c2ff04652f8e1cf8033076d1a0e319863e8c3318643414be183d216841114bdf8346097c0534bdd8722151c0f04bdb8d9216ba5e3c2f5058a19a45e344cf8b320bd45e38b97099d2f66143827f06b1133e2bc85ae899b133428884ce97af01f45af4bd589d22f4e23884ca97a311fc1db4b918b1612445c84b1d874e2c725e7cbb300be1b24047861d8d5a18725e6c19b00da0292187c5a300e20f8a186c30d06a20c3a5e5c04117452e1e0f38b869793178415a85e4978f07a42cc806504450bbe03b83e085d70bbc1a682ea969b01f45a64bc582ba15142654bc3826214cc24f43dd89720f7245ccbc312320db445c4bc386c60d741af88be9783010404f801701b12ee618f8bb8977f2efc5e08a5d048a29f25e0c249049629525dfc9b9135e091c4d549a9935226f416389aa977b07bc025820a97770dfc29d843897731f1419289168bd704340a045e58bd615942f24bb7803e03245934bb58bfe14ac061862f0b8209ec37686578dae195a5d9c5970b5d2ec61318294975f163c1094bad815a03525d5c5cb0bc52ea62e5858b0bc52e9e1c383068d9719cc36541f983ce00dc13b81f8974b02b40784ba3815a03625d0c129174108d62d282348dbf03c413380ad0511199e36f8666974314cc1cd41cd836a07325cfc0ad01ad2e760f9826700512e6e00d857697330ac41ac46498c9218663718618972f2c6c3624b95890a2e4e37586998dbe1a625c8c3a7081e011c1e74b8f86fa0e521dac39f076927c601b803f13e12e3637086868c0317fc3004b8b80da02825c4c39f0afa0fec1da4b87858215fc01d81fa8cd30c9c32786e10cd12e1608681429703107c290843081bb05742a281e481b7036c00780dc963f11a40804a7187122c7a21cc4390a9d291e0d98383029a075a50ac1b3070a039c0ec498986fa2e02317c36d0b821812305c3630a4614dc24bc55108730e64219c6b70d7219f20f0c1b703c1097621984fb087105260d8854f090207020a2c14500220522054c1ef008a163416c825d0421029e054800d014d0f9602883ca81eb007c05881730982146a042c07b0109021e36f862e810b0ea426285a307c901661c78608800b017c07e80051521015e2bf81f8800b016c02e805900ae0ea40028989142a291c14f85a701ea0f945aa854507120782002c3a901fa017402c8057000a288453580850b4e125c5aa408594e20a7c514400581fa0214043805d00b2015c0028001144229ac14f81f10b4e08c454e824d0b2a29642bf85af0d8e182c32481f916df09dc54f449781ea05b41f2448d891a125c28d4007800e00045b74b838a6211125c0c363073119ae5ba866a96ff1b843624b7d874e07bc029802896f711c428d4b7996f216ba315c6e30c551b4637086d096f32dd43634b778b1e014c1e646858d5a1a125bac6e30c912dce2e585fc96e3013c1718146816f06ec05b429d853a0a641ac4b6f8afa16bc5a483b68d431b5435043df87520f7a5b3c3a907c12d7e1d48b668c2f19142a886170d7518f65af863c96db115c309864096d70a7c1304b69846a16943044b678b4e0f825b2c5a504652d8e1ba81ca96c314e429284570aa21a463488b5f8de61aba5aec13b025200a209ac125026a00a20e5c53303952d6e298849c96b30ea41f24b578752169c1f24b5583e2169c11a4b5388e2128a36dc6f30d2118b636a862c8d9f1b6c3674b518b9617825a7c6e30d052d362d3823296171abc34dc6f30d351a4e31986b08c27184c34946558dd2195234ec6e70d611846308869c8cc714d458546358cc61b7c31a4b4b8b5e2d2634186e30d8d2d1e33186df0dd52d1631c86ee9687033c0e64b4183e607d41ac4b238bfe2c8a592c37b16492cfe309862302012cf633b86338dd218ca312cb2d0729185630a862483c703ac0f146618dd2198259dc3ab075a146a59cc36d0a5e2c1a59bc46f09612cd608985d1093d2cce158826506e20d62598c1b10a5e0702597c11303192cb6373867696570dcc594c12f07352c9e0e681c906e6051a592c2af05f12c8e2978602964304dc0d74b1f836e056c0f04b1d8b160f3a58dc6e10c9d03ce079801701e92c661ca867f8c2e19fa32ec6d70cb919663798658962f04340144b15836e078a589c20104c11b9e37486e6962306cc1bf839903b22c3e33a8b0d8de618f2321c6b90c852c2e0da80d306ea0732584c37d06c206c41cc80bf0cfa070c31cc6150c712c1e0d880bf03862c1608086218c661ba43104b03817e030446e4b018a7215420e5c1b50262072a1cec5710ad606dc0f0815d02b617f21cdc1b503950cee1ce833b07352bfe0d8852506c2070257ec1b30a760dfc0eb4555813a06ba2a9c421087d13e62aa84f90aa52bee18d837b07352be62dd83570a35) (ReplayFast.packedGroup 6 0x2b14349854e9957119429c8ca98a4a2b14653c6930aa13296071846503b218f427c4ca389f20404313c6270d750f661ec84109943033c0e744cb8a2e144c2654c9f83b2326631e854e959f13a464c4ac586d602fc0e1448988de135c24449c993922b3c1218ac4842716341094c9d82622fd2647c373191d18be2908c6d0c5d326e23786a2992317ec6484c9982621272641cc8319092d7e0b081ac861b0c345af84cc845f16941174c978172071a64ac2630db90b2e2ed82ca99270ab41ac43e397f60f8c1844c87990e1baa648c1630615323e09781c6991b173423b4c8b842e0a42644c52b0c5d10d620f8434990f1a64244460f84562e9a2afc60f0abd32161b485db0c05320e33886ee990318943014c7f84520c1a63ecb2d0c0931ee24f851708892d1e1b48b470c0531e62c583cc98ef11cc0884c75825e0ba2639c1ff05cd31c623884c898df04dc1744c6d8dde1aac2a54c6b822a07025a3cb47059531a6238849a98cf04f41cd44858d3212121f0c5a307c11a3e34786ee841b16341064c658dda1a3421a420b809e082a5f5c07b07bd2c7e06180e103b22c7c3118640962f0114107432798aa0b0c193465b80e62c5a002c005011d0a562cc805d17d6300c15783810c1a196c14a4c638b3216ba630c04b041d30f620483ce896f163c25b4bf18b122fc230dc58f00a630f2272c4e50c35317e0178185160d31762c7805307a1316e12c82d9042112de02983ce896712dc259851a97b718745ed4b1d80a22c7262cc2d7042131561618c5498af16241da4c558b0e07ea629c4210b753146158830a8cd701cc36f43278cd60c9a119cc5104661584108820f059a09f414e835905fa08b2628c28305a6082a627c5a70461313613e8358989701bc0524b8b83362e2a5a5cb4b0769168603580ad0b41312601e82c103f5311e03282f51805311661786c6988714242654c418ac2083a61fc157022130f65f4823104222ccc1074c3b8b1e084261cc58f041d30de142820e89c705f4254c0670952138a61ac06d0332027a619c045041530c62cc8b79970e15fc5bc4c0b80de302a617cb7503f530b60978c2b86e6300629a839a97ff15fc2d74bf1807e0edc0fd847917e12fae2cc82430441112602e82431801110e221850d089116862d0806916362fac1104a5f94be285a033c06717fd30a62a7866f0d61309e1368576984b2e3436285a8984712641e84a5f94b2113c52f4b49969216a25c4c429171130861c58358983f18cc57f4c1d8af216a2327c0650c9d306e020809e98331a8c3184c17872230462a38b1497cb15f41114bcf8312296a5e6c12b022110ae01c842a976b0d2c18846a180de3042272c6a109c92e06159811096ff14d40e44b698a6216ce24e85b18a2e11022abc5b30aae16c258ec49916392d0e21180b6964f285c07c89f4964b15f42d6442b88562e22316c42b007215f45a58b88801718b400543e38b4e0f8a07ac01701e9052629281488467094c1194b0787f22f3a379c1b5164d1ba61b58b06899f090426746dd86da2ed236bc1f116d11b560208bcc8d8301ac5e646bf87ea2f9202bc1e700ad18be2ff862e8d7311745c041c1836207020e9c1b303a507660d981d88d6f14d45a141fd83ce07f20fdc1e703f5070e0d881c2837f06c40df43b3873e0eca356c3151649075e0d981d683ab06cc0ea421d83d20872110c1e90441087e0f4821e83c70e340f146038bfe180a302c5ff0c091a061fe8b7e8c8b1a04322463b8d0218ea313c6810c4d19c635c86708d571ae435b468f8d721a3a307c6ad0c1d1a2635686888d1b1b5c34646238dae188a337c6e90cdd1836374860c8d171ba434546a38de61a8a332c6f30cc91aa636a86dc8abf1b042af46a78d7e157a283c6ab0a0d1a9635385068d471a8c28346718d52141a337c6a50a0d0d2633883488c1b19bc1a4400b8c1a002a307c60f00152fd60da8bf497c301a45f0430f87520c3a177c3a905dd2ebe0f78bae83f316140fc49f1807627c206ec1b701b930562a08a14970f091c5c343e5874e0f92088c1b9022109be0f9826e846307c4118422f83e208ba212c3ab0849071e0da81c6839306d40e441cf836a073a109c1ef042508460f78210841b07bc106420f83de083a116c1f104590f2e1d383ca87a30e9c1e843e387520f8a15bc1f5056d11de1d68476841707bc10541df836e077a0f2c1b703c907760db81dc96470dbc59143cd874e0f32182c07906092fee2d18bfa96ab01f45aa4b77874e2dda609c1530051304612a80a2981f14cc0a342238b3207a45cb8222981b1b1c315811e97a301bc0f88255053e08c25d9c40b16cd2dfe01e8bd096bf01c45af43d78b2e0f5c5bf8bb296670e1c5994bf18572051a343c6b10a99193e1208bf087af07a41d0864f0d0e088c1eb82f1094e05ca17dc2fb06b1302e12a809e979b097c04f4bc7808e103c5e64bc184822f1a5cbcb970b5d2d965ec8bc0860b07c41828b6485ff0bfc19b423383e208cc11882fb05392ede29a8bb68d9707c436543dd8b460f72604c6b10d2f1ba434b4bd1873e15f45e8461f80ba16bc30f8c00980f2cf41c94bff87422ffa5b9c5a505fe2dca5abc07d16ad0ede1cf83b6980b15ec2d74c0383d2088a5f8c1e90b322fc211ac07903e20c1411a4c01805e061c0474bff89520f5a5fec0b10a35)) (q (ReplayFast.packedGroup 6 0xa94668c8e706c6250441e837b1ab12f261b98c2d025e34346478b1519620a945d1804b05ca0bac15a8d4317910bfe1b182ff1a3d12fe4a0831b0fcd0bfe66882ff12821f9c41e84bf15f50bfe6898547071e25c429a81b706e62d0459d82fe9a0b008c68289289ab3341c6abcb3d07313556442897b0fce0dfc6728b0f073134161b18d051a3f345c4424d059a0a3342684c3b9088534161588d0519c2056c14f83489a0b344c4b882a7115a1e443c68547036e1f9c192833b0cee18cc68382ff1079334615288e6998b0bac61c84a098cf2c3c0ec44358a56170421a4c1186fa0dfc42c4b9b884634d211ac2350dae01d41a4435786aa0d3c1ab8c2696cb0d541a782e695f303a401446c3824600a2335c04f041d195615980288047008c4ac46158a620ee4684849a85ab0d8c16a45b986e6319c5db8d348a1f14d40e744bf8cee12d63198d06888302d4056844086230e4c33b863305350bb62e882ec860317e468f42ff8a6a0dcc63386b70736078c5db82db824e00a20a8c6150cf9008e1b189290cd60c4c01182ab065235141c986770c660a6c16d836306260aac1948d45072619d4586825f065e0bfc0a842cf8b4617dc137c4150d8610620a8c53506e60ef4633839b18222edc167835904de16e418085430a8e0542180c56b0ae2182457c85fd096a12fc20c42ff872234fa16dc36306260aac19482d59a8a0e4c33b86551aa903d606c8ba301ea0792011c313054e0cec33b863300460cdc6a68c2d0537239c683883c80470c4c19d86770c660a6c16d80230a12144c693844480470ef419582b1071e016417f85f9060217d40f08311069e0b4c16a82a118a634145cd80ef0042008c2bb43bd8a1e14646688444862317e42fd838f06b209ac1888443074e0eec593431181aa00341de804116b2105216dc2b1036a0dcc14e838f036a0ac41b9835904d614d465c8b410656319c35b839b05b60b5c0938d0500522c9c02c83110a8630d403d84f108312c9e1c785f90bea309a14dc8ad198a0e3c0da82b106e60d64135829b053a0cac6ab8c6700b217ec2788b65038e0b5c6ac8d5b01f22c9c501823d13ed356e54e8a59047a29aa6acca19142e08f45124b6596ca0364026841a998b0d8c4738971198a20f2613cb41184e0d62433c37f06f6219a6abc5150a120dcc1cd81cd059e01241ac826b01b1355648688e712e2098c67f4d1d811234726a9c1e106021822608c0df182234f26a8c04b1759353e1b18d3e9a8b0df46a24d4d91ce344c4b846cb80ea1b2a6a5c07517d1352644588011a0e351e59e833a8cd719ac4ac4d4586f623c20a8c885128225ec0a881d28b23177c2c845658aca350e2b085fc9a0334041764d3f921a34ec1be8c4e8cd70a94189866b1a7e0cea6a0c6cf0c9519ae152866a9a7f19d45868d3a8cd70dc40db8547072231340f0866b162934f607280e310b134ee4868d39982a2212523cc4f148d34de1338d3583c22c5403980f0989b0dc41668c4c9a67007c0b945cd8b9a15da698c06b069134be037822c9a5b0ee421f4d2b816609ba694c0e30a820762693c0b919be20f2692c3b909da1282691c54707221822690c13d039d347e2fa85769a3b039422f810299ef14cc67b44358186117c21a4cff8b8233fa68dc26918a5346629f81d89a2f150468ac0e31621344e1b18c890dba1bc41a08d118cfe0e62687c38906b130de0258c369a1b0dcc6334d0b82a214fc0eb4d098a2e10fa683c52f158934161dd85909a070c9419d4d0186aa0a2267fc0c304f52c7e1b9839a849f0e1458f4233849e08ca667c599199d33060da8cc0994b14e46524ccb80ba332a316c3fb0c592f961fe8be4976f003c5db4b378a6e2cda67ec59518390b1e2c382c699230e2c6484acf88e22b3a0eac53f03a931d61b98c7498d70d9c6354005805a0012639c37118e511262038448978305ec5e04cfb86d6331266fc36f19bd315e01f8c56990b149c6424c678a66319a1eec3a907b91ade0da86b683c706dc0f14c238b16308a61cc05318712ebe0298bae998b14b46624cf98a5a301c6624cf7873607340568b5c99eb04ec0e74cf38cfe2622678c527022e0dbc0e04cef844a2e9a676c35f072533762968cdc99d7053457e4ce98a6e14942a74ce786320cea055c3730395002e05580350015339629f814f03ad338e26d84f8966f135459b4ce182b60e241834cdf8a5e070a66ec0c103850d261c881dc85e70dec131839306920bcc1484cdb8b6e171266cc0310afe2c1a5f8cb4f16ea2fc2611c05118452f961208be4858f0b1c0fd4c49972e088217ac2f504452e6e00e8b9a932f1624624498f931e092c4cb4cd782c606a266ac193013d334e11b80a698b7163462d46498c922e1a2f3c4910bcd334628c81b50a1e06ec06d80d5009a10fa667c579048616b2666c52f06de1812627cb0f072d047e03e8c4e8017002c08f4213809e084a665c23f0316023a664c53b193d331e1bf839683ab053c0ea461b8b4e01f430d4cc5818a070a661c137065e06aa1d6c3ad07521322333c6670cf1330629980b50a3532fe2928c6a997b0ef420d4cbb82ce05ac01444d1899a134423884f685c711c4273849c84270b8c1094cb9874e0eac21f4cb7871215140b681e0996b14945624cb38712056c0ee4cb18a8a05740f04caf871205a40ee4cad8a4a) (ReplayFast.packedGroup 6 0xc1a16dcd0d06e606d429a8c2d0d6e2edc16d421b92fe243410d81b505720b544e882630dba21d42a3839112e230b42dc48758436274413186dd10ea262433a8b0d1a7121d6437894b128a038443a42db85b62c7a244c5d10226122247fc8b518c20b9245ac2e50b1a0ba243ac53506e6073443788f9017221d460a487b87122f2a42cc2b11a1d203e041808b04451efe10a83088abf04cc43d421b907a25fc297895904362c244e8421b8046025415c890f116a203c05f86310c6e2c34311890f0f7e086c16a8c1711fe037c04580fe8437304469488588433086c10c855e82df01cc0b74d3d80d6027a185c2b1061534ee2fe8d229a5714c421f42cf8bf6314215ac2b51a0d09e6167827893a3025447349cd9a560d624e0c9cd1382091c4e84d378a12127263dcc7b135e29941218a7c9a63151c59d4c7588be0394080498d870626323e4c7c918ea226a693c52906c2045c0e04d21847a299268fc02312b1057e0af860e964f2c9c4ac4c7598ea25020dfc0c1037d34665868d28816f144c06380b69a230dbc66e4d0586de2cc266bc08d05aa2512310c0e30c41277e1f689de99a301b469842ed86de0bb2611c0b9184532860f080731629324e04f8c1b0086071a4c7c041014126064c789808463169403a82308c43337c31080fe98ff31fc122823f14a531fe4d68239135531ee63d8241047e26e263dca6f049626b263bc2d106b131d618e87e6984718e466f420586e2081409c82e4812b02544ac4c1380de2fa25ecc3e70b5d2f2e0b48c7e8fa734443784095854a0252185c16d061502564bf82a9012909f62998d20812b0d8c0118b27012a0e4c1be890c812b243433d862300460ae404a88ad179619ec31187d3011a09f25e5c965011209f25aac52b085a1812116c22f16aa08b403c84cc9143022404588a084fb039413e4bc386f60c6c1cb42ed96622c8c08982ec912f14c463d47c98f920c9418d88968f931f2418c87ae96cb022404687d2967f0d8c3014b398a862ca62fd860896232c441ac4b278fce0c944564b118a8e34da57cc32b19ad29fe6ab8cdc931b1a0c694488b84020b9243dc20105d520762d28d22900303845884225844a3382011c02312fd16c61b08cdc81eb17b46914023804603d42d88c2d1a9916c618982a51a9e0a261c88547046903d6011832b01ea33420cec19d03c103d6152802306260d8c69f8547072206dc1b18313065635141c986770c660dc46ac837106aa0b34693828881370dfc6944023813621ec07a82b90046347c0978373071a30b46478b291a1a32c42848b15179613bc0d7429b8a1616c207ac09b054e03d2101c1370566263207ac2b9004621ec07a836304060a6c319867707320dfc442420382b60d2406f820312ca023414d86370c4609f623181028407222c400827d114103d607a833b1a9219dc319881d0406118c18c8a78918f07d432a487b854a026a287c51d165512d6134835882a30544081443582b2304a17cc0d30a1d09f62318b3881370ae4011809b04fa192c69e864b096a04bc1b9890d096a30441b183990cea19dc33d8b0d0d16188c60a843484fb026c17c8d3d07160ac407982b904fa28a217cc37105620be243ac463167e190221ac875109e118c21a810110f602e4287480f916a341c40742038406231a4c6c15318ed20ae23183d508ad20764158d0711a91b5e2e882f789d211c45e1428d868e0a3417b44d78a5e0dbc15a81c0897f03ac57c447799121a3c21a43bb82723282188c2b1036a0dcc0978c7505ca1634593820f00b2012c6a142ff81c20e1468c42f9871606dc670815b06b20d24133807501e10b560118958856b2d145914023804624a417f84d7012a026e04d82b4859f195c31b42b5856a34f41b185ff11ce24344a088851a7606cc3208b0d0c86197433a82f2856b0aa407a80f31a7a286a04dc3910a8e026c6ae823591e2323a101cd071039026e154809b01eb22b418c894081370e442a38d23046a17b46a28363073219d41b885ff036e34dc64982f8812b0bfc494802309ae025469e80f3097e286a04ac2ff1252008c26b8d4506c61b5c04a84bf062102561c8892900460bfc26b86d7012a151c6ad40958722151c6918235036e12fc4c68b3b06e62d0415a82b3040617dc15580f504c2026c04a802902e60d2405680b5039e146c09e847681eb0dcc1c88547036e0b4412d8201039e0b3c07a420385660ad41aa81b7097e263459d837316820aac53f85770406098416a809b012a0eec01480c9088529fe25f8c5305a9263629a82d491e32c540568d348daf0e442a381b71a8a0d8c2ff8371097e2c540f08d3700e60d6469186d7055a17b41cb867505f319940f08a7f131a29940a5866d05f20a3447846cf86e2081c14444d789ae347c325c54714e1135e682838b05620d8c69e80f3145209f432585fb09ae343425acd3b11ce20f425a863e89af13c451187e712f6135c4bb464b871618242a18d5484fb2614138837117b20d644f6827d144e0b945b28a170b6e161401b81fd0c961b3c2e18427085e308c50e4d058a8e0e2c1588d051ab6357648688e7107a14bc5844d5b836e0dcc6acc3591a6f2c540598d349a0b151c0db838b05620dc469b83589793049c09c802885ff3414011892905fe2f2468fc3631a3d350e28481ce97930e3c2a38d231792))) (q (q (ReplayFast.packedGroup 6 0x2a6c1f98a9288ff11fc51b847d148511fe240847f15190fc61f88a9d07ea2a421f8c40307e22a5266acb890dc531266ba8b4f0d8e30721dac06d19a90616121805d189100e601c83b480bf017c0178185011d31660d180a69713013c62c403380662e226bcc6c70aad0ed621783b48b5715e42d54d7789762faa6bac58108fa10a41d945c38b6e09dc2e14c498b3231226b9c8a10492090c5294d7186fe14ec24b49cf870e273a6b7c0e308ca3532334c66917c135b61428c389ad70bc46094a6594aa299411d89ae9ad31354674450d8a2e143424d4bf395822fca6b3c53109353026604854c829b05341c18abe9a030dc40ff8d0098df0ac41958c6e9acb0e342a38c1703c2054c25f4c87990a176c6434cd986ce070265fc67f067506fe29681be976f092466c48b5836a2eda32fc3611169157e197855e84db09b462942c780760b1a1ebc367197d0a56121829485e7197c179406980d20f5a1f1c07b07c5358e3dc84db11c935861b68602916b0dac45a415582aa0442610c123184134ce0708d32968b2d146444aeb86fe3392560c017001a03524f3cac10aa1278618284c693b72bac4ed89e113cd350e28b850d093d0b9e1a8834b05cd346627c8bcd88660cea469c01f00220362417c5230a4a20ba45ac36f11a50ace00882b3025622d213ec37304f92bce2398bcc90b306dc42c4aef86c2070a575caeb15de0fbc57949e187da2782575c3f908022baa67cccad0fe526b64d68ba2984311d4610489f88d6227a665c5230a3e255264ccb0f0b7130fe43f84d51105231e1b58cf882730dcc09c804d038d0ba61b988c705d20b9c0f78bc88fdb03043f64bcd85662f32610c2b3187d2bd61bf8398906b148c29285211069258e68c84db09c2258a233c46714a9186630c8cca9073148c292851f10712bc64a688d119f6209a4f1caf115ea0fe44f14ad9848629b2361c0430d86029256ac313072d2b364388d43108d2b26099805495870d841af8363101527b64f68ac313fe03dc4da4ac381f203ec4d24ac18c7a075a4f6ca2113da03f44d34abf8a7632640eb47f7818602fc3fb49d786fe319a4e7c3010c11271e1588c20938715945a849c1918232b440d423f847e271c4e1823d049227024e3c23f049609044e049c39386090c55f423f847e271c11c82451381271e56a823b13ad08fe5648ac3047e271a4e2cacd138a08f412489ce938b27141218ac0959b2b344f3823b15b1357e3d884e1114535766ae8a009a1f343c3f184d50fbd357654d80fd136d347e68f89569ab7137c27089609ab3057427584c89aab148c29089729aa7148c290894e8cab0dcc0da8b410caa0d623e9c3630fa62cfa6a7c7ab09be21fa6a6c53b06fe35262a8863d03b135164a984dd128d350e18c8868908711a44214d3f8f9e137c4a94d39989e0762699c385199134861be89890b72214a44fc469113d25b629185210a3e25b268fc4d512a5327e29d837f193d34663f184d90fa9343e26d84df12e9257e235846912bd05460a8833a9a1714dc2564cf589b6255a66bc0171a6531866278d2897ab04c40e7458d8b1a178a567c533159d05be29981cc81db03b40b7488b819a04b40e3430386062f52333c37b0ccd003e007888a987706640f04b3b84762862076c01f003203b22e6cb3b0b9a146a5eac10f0b9f173c15b4bbd83ee226a329c535025a194a5cdcb2d171d0be61ba82f8967b0c7c4ac4b398a660dd40668cf4862315145e9420d841a2ef45d7820b0621194e06781c8843f07a4329821e96630d8c3024b298a262e6a593c26306ca18323dfc00f003e051a156c63f0c82183432e82ad0f7e0a42333c3150ccd0d1e010801b01d908561a382ad042a0a4253fc01f003203c231ac5fb17a90b2e1b385290c6a0b2a4a8c95912a22502164c2af059129f62ed852702322d1a4c6c36114fd116620f845f08b1254618a89289263038c0ea48ff87162ca243ac36f10e90a5e1bd8cec85270a5c1a0829290eb18cc3738b31058a2c8a333c6670d590b2e08d82ca8ccf199c1c9452986ce14a408d81c090df0dec1cb47c98706342a3afc053187518860088019013d119e6908a7c8763346433a427b86be09ea112c32f0449086e00b800d01b1025602086a08047025410d8023071a0ec4233413f878e04fc5ad44679a3e02543e4821a8763151c6a943118a62111c28b84a2812b25fc10d82b91a3e025216ac37308cd097645a804505c9008e4bf821b04ba0e1c011832b167225641b18d548047086c15c8023012b0b5415380a7164e0ec2011c21b04ba008c43782a700460ae410d875f012a233c44d831119ae18844124467825e23fc647425d88ce086c12e87c9854e0cda347cb3d19d9119e12e821b05720b5415387c9014e0ec643a89ae84bb0ae401182d510de251404a8023119e24c44128d0d185a323c4a8894b0172170423383b104ba1a3c644493192620254467898d1a0d2f2e13580c91685180613986008c4302fc310456b8ae215ac2fe4b7b89ce11c45b2c3b916b52c7e1b9827d027a23fa45ac2e5116a083a584c47109ce14c41dc849a82d305a40b28028844b0ac411249d1870634a24d6c04900960baa487c53116f522864dc89ad047a26aa445c00d01e121d65b288a10f5d0eee29a837307751b7623a851a8d6f0dcc09c888a8b730d7c1cc4215842a) (ReplayFast.packedGroup 6 0xd2c183478b8172323c2b48575193a17a40f78a6104ee2ad21decc1f18a2303405f80c3046e02e4532832b05560e1c1de8bf901fa07c40f7878b14d50ef60f981f5033e068c63e8c63077a0d6263ec569002615d40f787030e7e32740fb85e90ee20f4423f8a5a98c72dfc1bb4c518dee1c2c6068c2714cb2994622c2370671309e19587270e560dfc1ae8c608def192c11b81f10026006c0f7809f0dee02244504c1f83de07c460f81f10472091c5374c1f94a6090452e4c0d83e207bc2334a6581722994382823700360dcc6478c9317f1299605c81f103de02040448c7f14ca0cac37a86f706e6073406185350df12fe60f881ef11411bd637a80bf0ded1c1638280bf0e5d2fae1ae831f0725040e25f8c1681af040c3138550802f005c00680d697b7313c0eb476f8a761494270876e979317fc293866e88b714f423183d508b52f1e26c846b09f12ece29084691ae12e760a784db157d2e5e2a3862483a7052c0e94b5d8c7a28da5aac08b03212d1e3138102968b136c2a74593962a32842c94b358a6e287a562c5f70be6133a54bc4db19d129de219854e94af0d8c63e839889772c3457e40ad8c661b9c6828b350c05024e04c8093005101262be84bb14ad00560568049002929a658a834b03991b8603586e0949b351c56243df80ee0f7a51ccaa5145a03ec4df4a1f8a3e153a005cd050016337a32dc46f0a6e12ba00ac0150cb5273e00a89ce8ebf00546b242e9802a0ba232ac0150ca91b0e00a8bc882d300540b44435802a10d216dc01505b512fe00a84be8c3700546134357802a0d5a180c0150601164e00a8cf68aef005465d4135802a04d228cc01516b913ce00a8b9c899f00542bb4029802a00a2122c59900ba15fc1228031099e300c279808f062e311463144f38afe2f6a267c5990afe09145cb4107943e041c5bb8423087612dc3af84cf02562df453b8b7708762d12267c107096e2ddc21d85190a2e1d7c37182d9164229dc30d8c7b1aba357c4564107802a2ddc21084230876145c25b84790ebe0ae4029858f03de133c05280290d8605dc0838af318421b8c5f585dd13fa2a5c1f88a95147215dc01a8593181a3072267c06f00da13cc0388a69149a2a5c1f884cf1529287e5bb8423087612dc3af8b47178e2bcc50f8b7c968f12dc5bb842308761d7c53b8d7715e62df45a2c07713d929de54889fd01fa26ca50fc07100d62a444fe80f9143d13ce0388a770152335225dc07117650ea60cb84bb0812124c279424d849a186a162c3a9058a26ca58cc06f04aa2fe2587c527190d016e018805b011d2bb618a886e85470a8c0514aad964e19da53ac06d03260282525c19f014d28de2328b00941f0dfc1b085251aae070a504c3210e350d3e1aa834f05c91ec63d889e7912a0c8444e4799863e0cea3c8c38902b60cac628478386fe3292399c5230e651dee60f86b08eef0d7419083968ecf0d8c5dd4015802a1e423a8ca09047a283a215c42b07ad1d2e1bf85b88e770df41cc4117822e06fa399c36308711c6e5758b0f198d1c0626d8438803b14941b08d70802b00542918798802b1d9c00a801d036a14d46988d6f0e3500763bb877b0ece00540da801d1a621174380401d88ba1d9c00e87018f321c6c1b18d70803b0054299845d0a721d9c2a886b10d761b9c33f81b50f321e0c6448c850e661d2c00e870109061d4459989890e75277e219839693bb1494374478b8476296200ec3910a8e29c400e81e08ef7148c290877a8edf153434983d68e132d1c378833f16311bee1c88cb087df0fbc4dc4625872234d22b9c363190115b61b486251909159e2a28d5889070d8c5e1442f88ba18ba215c69309f10ff65568a7b0586296a1fbc6b10dce32121f5c4690aa10fa60788c16802b00543cc43ad854e03c21d5c50907350ea61fb840707fe2bb21d3c5430a350b161f583f513b9009e29d838313cd00762b6857302ba34ea00ac709075a0f9c1d4801d002a0e9c1d58a8515160fe44d880a3074e0eac1d48a85075a0fa454583f5004e13e435886331a0a0fe44d88a8907ce1b9c59182c5034629d40cd8a4b1782095453342c5803a0054050402788560eac1d383a9150a0eb454583f515120fe44d881bd0572009c51b8115058a1bec0d18a74804f009c00a81a102810b1615c85670ae60e9c16285e315190eae1d683ab07da0fa454e43ab875a0ea41f48a9507fa1e4427c86b10c66120c2178cdf0f061ddc05c83aa87d30eb41d483a707d22a141f98a8a87d30fa41fd8a94888f10044ef43ab87560e9c298844688f72d1467d43ad875a1e42209c47b0d450eb61d6852f16021e2c209876f0d6210be31986e719be10bc666476f875a14bc5804413875a0e9c54343ad8ede1e4422e841307591e2e3588413874e18cc20943ad8d620eb4269852f0f221d1629c854e875b0eb43c8442b80461d121d6c3a70a720eb4358863316aa104e66f80b908861dda1d6c3ad082610ac3c144139ad21e2a1d6c52f0a9e0e9c1d484130ace15cc2158d75197214241d685e10f060e9c26f8701032611fa5aac36f0c661b9c5aa8cde885710ac6bac45d0eed120e31986e71a0a120c5914d2b8ba2044c26b442b87560e9c69542fd88560fec5a442fb85fa0bea339c06f0ce505fe02d803102fe09140474d3788e234dc63840398b0600e21f8c3f1154e)) (q (ReplayFast.packedGroup 6 0x2a5a1abc54306ad130e2e886e5167d05f61b086750cee2c343198afd02fa070217ac24b18bd019603282f48613119418444c18a6234b224ac4d50cb5119e1ae8a08876b15e45f6435782c618d21a9c5950b55093e29d824e867f010c1da425784ae19ca10cc35306ad07a60f4821885e719f41794215867e085217ac24105e9111e1ae8666882314f441543fd86da33fa146c38105190fa609882f8877b148c45843b791e232721bcc9df0a9d0c3e1bd80f98a72125a00ec36106fe14ec00e839901f2319a184c0e513b90c1e1b38cdc85d32a1c2238a9c85c30dbc18c839685970dec3478d06800f001c19f8a7c858b148c59f42c389be287a13dc5230fa5087625e84f483eb14ec50a41c587f62d2a0c8c6ed0de2195c33f827b06820e5205ec2c513b501266b988a114de08ec52e4025855e0b2a003cc85165a1dda000c1f10026006c0fa81ef00420bc405e83bd0322001c2e8821d004a0e2c183804905d20bac06a819313ea27dc05083e70b0e08dc501855704461b1c0008c2e80931d1c012c21d000e17440c883bd017a004c01281ef00420ae4170809d0586035406c8535061e0de41fe81c5069601240a383b918d107160da81f103ea0c241838b410982130c29a81b50ba2071421e82e308fe1dfa1bcc1f1002600940fa84e7028e01241a58309097a0c1a187c025003608741de82e1013a0c3c0b882a7003600841f4430f8322001c0f781f103ea0c1c5d38389061d0b0e4fa82c313f10b8610e819103e2004c00d81f50042028467080ef032207d40f88007043a004c00d80a119c207bc17080e30e2d0d1e07280e30e1d0c3e1a382e10de607bc0c8800703e207d45d3834705c2039438742e194360b0c50b421d877a06442c4406381ca2882003c191077a02f4178837905c20e241c380068093004c01080d518020362003c347069608dc18783b7092a126423383e70b1202740248007082101260f88013004a07bc5298a6f14ce2fc46bc4007893211e4009802503de001c031804914ba2a2c5f8865101ca0872024c56f03de16646018b1b0d8a16b45ff8048800f286c5118a25143a1664003458983e207bc1304467893207c40f7826103e2004c00d80210142072c23344958ad215d42f04467832603544f989f713f228044fd806517ca280a1ffc46514410ede2b48575092a1782187c5690aea07d40f782e50bc50b861bc8191077a08dc05e856903e2004c2ba81f503de00841788309060e119c06a89f513ee27e42f0847905c2125424889ef13f627c42c489970c8e193458d868517c20edc4fe83e717f50b8605e801300420de423380d5130607cc2ba856905e20ef40c881f503e20c2418383590bc227e44fb81ef13ea08dc50082e113de0b040c486fd02c615540d7830f0cd227f2170c47905c212642f589fb032600fc2c489a507fe18645f1446783e206440fa84670611001e0038be488cf15a400981f30036008432a8baa86f300840098191017a281406a838b0042004c00d82e903de2984540899d03e607d41ac81c514860b043a34191877a15a42ba83290322178c12f89bd08ce0de45154467854e1bd21bcc0fb154506462e8801300420bc405e83bd06520cb423380d501b214d437e872f0f2a1d1c3b1836d0bb617643bf819106f21dac270878c86f3134c1dc849b08e21e1c26d878c83230c4c11b81f106f20f9c37c8a6d154e0ee4250819100ba088a1bcc013003607bc050876b011626a40c8c1b5022607140c88087168219e41bc83928df3139c3c687870a6e148c37bca770675119e2b485750bc6281437e81ef13ea161c0f889f7046e097c501880f13490ef605e81f10026006c0f78021077a1c7c23383130df203544fa89f704761bdc4d2870b184e027a37cc0bd077a119c189871f002607cc00d80210dee0aac3858387184e195462244678e3e07c40f786f908ce004c01080d501b21c7c0f8801b03de31fc60d872b185a0c7c39343bd8e4a0ef405e86f9004207c400d81f503de1c0c52a8c7f183633840778a5e8e07004c01080d501b214d40f8801b03de07dc6068c7f18362cac3a346f983e207bc4fa89f7047227e21dec0bd03e207bc1de89f513ee1c9411e8a02877b1c94009802101aa0ef41b981c501b215a400d857503de1be4519870313561b5405181a314b6178c5308d2509021dfa381c1ef03e2294c1218a5c8df3004c01080d5077a0dcc0fb8746877b004c01080d5036a15bc2b4857503ea0aac1c3861a817b0ef439780bd0df21cdc37a8c170e1e0ec61bf83b119d91be61de872f03de1bd407287048deb006c01080f08de7038439c43bd854e0ef4392414393ae0cea05ec72f0172004c0f9802503ea07bc06180bf017a1dc4381873f0eae09dc1ac86f914b2110c07e83b913561bcc0a1840f0dea2f3c51947578172004c0f9802503ea0d6437c8a9f088603f41dc89bb0de6050c20786f514820624554473f8026006c050873f04ee26ec07e8a9e8e7f07bc4d580fd14b11c0e4c5827713311bce00980250a6a1bca37cc7030df20dcc39f83210ead1dc63b880f903de2dbc52c477187120e1c1a381ef0e0b285c13b8a26817b1c141de878b0f2a02e464e8c8f062607c40fa8ce102ee02f4061801b03de008417883270ee229944d580f701de285a3b8c73f0bb61dc2532c1f103ea14d45bf81cd0326) (q (ReplayFast.packedGroup 6 0xb41f3802f1506091453181ef0146281c1428213157a15ec0328a51002a0612018cabb089e07c401683e7005e26842048aaf154a2aec2ca824d14c609245ff86c90c3a03ec516829f023e094c541818b02fe00145288015140d00b60178b1d157a00ec02f8037137e00b4531803118aa2dd43638ab706a62aea016c037137e03b40f8802f163a2af402f803b0af6014425b8b7708f2124c5eb8aaf1532101c0c5859709522c1c3ea8a51005a049409b8079140e00a40658bae806f03b4017805100de00dc531858f096e09441088137014900de0838aaf01da017c01d802f163a2af40bc802f163a2af462a8037012a281a0bccb750d8e1afc13a410781da2c6401740ed805e2c7455e805f0af629cc0bc8493096e298c0768065048a29444df8193020d03b60178179092612dc5318a7300be00ec58e8abd01da26fc1fc8031153231541d4864714a22c6c327410780a20f3c2b4810d00da041c01440ed805e05e40d0805101da02820bccaaf0806017c0178b1d14e6166455e803b0af6014460280650d92294430e817914ea26fa0bcc313005e228c55780810316098400287d5096e281c09b8285175d017e0178a8300be298c07bc25900a5017e541805f01ee094c539410780a20f9445a8b8481ef2a0c02f825f011d017e02f89bf01ee29cc08383f904e9041e01d88a281ef017c047c187137d017e525802e807700bc11b803b1506014c5318249047a26fc12b8a7280a7163c5c4403b846e00bc028824b048e09044df8a6314e616242c784b7026e0842017cab3005e014c5418107007608dc1258247048226fc5318a73008e2e442c4858f096e083c108806f05060a8c6378d2e807700ec54c8107011e294407b805315062acc522805f157a0bd45e089bf14e6011c350405f820e00ec54c8053150600bc5598a45172212444df84b707f2017c3248a62820f00ec54c8053150600bc5598a4507ce103c27189be811f023c07bc02f156615fc2bd8a63052a2af2047c05315062acc522803b153200bc17a89bf008e2e2a01dc053150600bc5598a451342102401d8a63049a12dc5398491157a2f046bb8a50807700bc204805315062acc522803b048e023c4df804717222af45c58a51178205ec53983270b4e09546b5408f80a62a0c559808f14e605e4122408f805e10245eb405d88922aca029cab3089200bc4d0805d14e6094c04789bf020e298c029858f046630dc03a80f7140d041e017805d14e62aec08381db0812113a083cab3005e094c0478107137d076e02e8a7304a600bc04789bf15762acc1248ab70b6e15fc522803b03ce1c8c5ff86c716ea1af416381fb0b8e2af415c858b0bcd023e023840f0346312a02ec05d14c6023c4df8ab3030f2a9402b8272811f023c01741799566041e2028aa480bb00bc55989a10b1e096461b8a0700ba0f9c25b848f02f226fc1fc8a99020e12cc1ef80f781ee28b20bcc3e718b103b60388aa507e62a6202ec02f1566017412180ec80bb014c2c78259041e26841088c4d186e281c62d8abd005e2acc522805d01db26fc047c40f17bd01762bd805d006a16bc11186c50d920bc458d861d0442023c07b828b02ee05e45168a5103b603b2017cab3148a2684557844b137e101c0178a99030e2a0c224855714c6014c62d824d157a29cc2bd82430c3d155e5598449155e112c4df8407148a15fc12485570c3e29ca2abc44b005e2a640c38a8304a6047c14f8a38830f2acc557844b137e101c522824b030e298c5bc84498b2a2aea0c3cab3155e112c4df824b005e2a642038a45134209345398187089100be5228aaf089626fc5598407005e2a0c271c24b00be061e30e86c90aad00be5598597148a2abc22589bf030e101c01789a10af2298c0298c5b157a15ec2408b0709c6090c5288a7300f208ca2bcc187176d112e557844b14c6168454c8ab30b2e15e42bf8a450bc218645418c251566165c0238067186a294230cc24716f1178611b825f16f22a0a2d0caaf0896298c2bc8ab3148a168411b825504be29cc6188a828b432abc2258a63156615e420588a3047a2f5c539457988062aca225caaf1566112c201c4031549112e2258a9908161152225cab70b1e096c61b8a070896011c10782711566165c2bc85a90d8e1b345f68aba88ab2a942328964889710b45524295892212da13acbd7153109ce07d8a2c83f3115455d4185810228e2051c0fd1549015e0fc8a07009a015c4df806b030a0f9c20180a3155e097c5c88b8b0dc21864541418580d6013411e85990afe16b436386c516ea2c6c2d08a990816028c050825f15062e1c62385e080af07e45038ab7047a15fc06f899f134600c42028ccf030a1b1c362828b16ea2c6c02b81fb04ea09cc14a844b153201dc5d24619957a29445e08a4483f308f455d81f9156d1786522819314a1176612589be876b2aec54183b5081a113e54c844b15490ed61238a63156e0f9c55d8255015235b461c8cfd154a281c13886c7085a1b341da40a9955e08dc1f38a8f01522a642cb8abb156e33f436386c5169e2e343408067148a0cfc52840a987ce2a942278a730b3208f41208a63150602a455b8c491579113e2d38abb17a2113c51645c3867e019c528443d836a150c238843d159d16ae008800d02e516260228c4a83f310b42c281f91a82170a2c3c3d70d26) (ReplayFast.packedGroup 6 0xa043ba86fb185a1c643a481b30a76320a108cc9d04221d6421e875d09b20a0a108c1cb06b604c429185ff09a60e941d18211036614ec1bf81ef0d46052c33a8ad50351084664e80b903960d2c5b18523058632c41268210858714e4098852309a60b0c0e5834b193a1dd432980c907720b1c38a8547014a0782163c4d90ed90b0e2ff839f074a0e8c4c884a10d46130a140c78909aa1e020efc54508e204a409d81df1982023c01483db0345077e2a284710a6606d40ef8a6917fa023a0e2c1c50f2e0a043c442958a7210ba140c78f050214ec16142818eca1e3c29187190df61bfc14087490a720a52140c28106260c6c3a7829f872217ec18542818a720a0213ec3a5074606cc29d8c2884af2e6c644424588ea059c0938b8083e714e422b41c58e0e09f40e2825703e61e3c29b82c7073e0e8c122875908d2152c31786b10e5a1a2c1ba8c970861091629b85ff074a0e8c1b18244841f0e7c1d1820f166107ce12b812f026207cc3be829f0e8507ce098812d058e17fc1cf83a507420e8c29b8c29132a26440f9899284af0e7c1d287790f2611a429b852104ae044c09887851812121a12bc7930a4214dc234839f0746095c2a686b10d1610c4061873506ea071a12bc7930a4214dc234839f0746095a163c5230a561dca108c39f07461c34108871283e710241e541c584fa1e3c29b81c503e60b0e0d982c2850705e43aa41f3838a07443c7876906fe11940f941c5838a0b1c141871c858f07143c7853705061c441b182d68507194c16d8c9c838b1e3c29b82c705060714616874106d20b5c3ad42db819202945ee42d78a4617fc1d283a3048b30a41a18438838b1e3c29b82c7050614dc3318c2d0ca609141cf83a10e7a07142ed8991132a264c4cd858b1879091629185ff074a0e8c13a824518521aec39483430cfe16e2141c71d0f0a30b428f86630e9a1cd41b282830ea61da41bd84388507147c1d083a31966037c232828308ad0b1e3c78797036614dc161c3a3074a17fc2918c2885470e3404f81dc853f149c12241c58bfe0e7c1d283a30a4e176c0e2427d84fa1bfa141c6910a990a062918363050509f6140827c852b0d741908283874a0e8c1bc8343068a30a2140c14b029e2f7438c427d8f1e0e841d28537095e1844359846509f109d6291854e84e701bc5fa4257817210c4345868684ab108403442519a0a14bc60c424d887a32720f9c1f30e39092e26485a305dd09161cf83a5190a176c5ca41f381c607ca120c5ed095908ce1b08321180e31aa111c08f04430f04171416d82da17ec188421385620cac648416f877207e40b7421199121704107c6ed0d1a10da0fcc5d10c2907ce1d083a30a822db40ec41f18aa601a20f7c1b3074a0e8c283864503ad079e1b18cc683b717ec26641cd884601f20e2c4850d49068e2a28c708327027c0f2413d84fa04f41b98b1f05020b920c5c53300de128a0c3cbb90f6106161c08c8a82ff0e8c1d2866e82f313b4098806482df14c426b8b2302261bbc61185b282d3137c6428b0f0dde140435582c282a3054418b831b122d05463e283150f9d051e49489770bb625fa0a0c5e5150104d60148141028e031c0b7409386ea0732000c001012504960008ac482070004081410d8002164a083c001139d03de000875e81df00042e640ed80021b0a054c00102d1029600084348147000416d409f800212fa04ac0010601023e000857680fb000409a406f80021462034c001099d00a6000802880cf04dc27680658982145c5b2405f9392017c56d823b13d1017e124823d13a5017618f88c680af303c0e3405388ca125a028c4690c15013e29d8800807f148c51b403d8a4631b4642402186f6004c1cc401b8676004e33e86ab146d00063c6856f03e2004c0f9801b0aea07bc010803f000200f4153838f054203bc5ee8d23010a17f437d84bd013e0fc402484190e4100fe152803d803600840788c17068e0ffa01dc371138d00e656f8ae907f62b9201bcc1701be0542019c52314ad00be61c804f094100b65a689e0802b00545478ab3005a0fec552402d802a00bc5528a8f137e2acc01686c7169e00cc55b402d802a0174547802d164a2aca018c3ab03c100be0168015151e2acc2be8ab7154a10a402e85ad038a18b436386c5005600f401f8a07169e2c6c5228a63050a0ecc109825b18662af419f82d708fa29445418aaf0c9e06846058a72805b2adc22a8015156600bc5398243047a09044df8a63150602a402281a3081a1b04016402f88aa00545478ab30afa00c4017805d14c609244df80a900de068c36a8a0705fa2a92017c455006200545478ab30afa26840178abb0b2a08cc0258a07169200e2018cab315060ed42ec402f80ea01f4016ca2d03f22a6200acab3005a00c454c803714c6005434486c90afe0f9c2cb85a8802b00ec00a89bf005a103c55783e700622a642cb85c3005d00ee01b8a63002a26fc552803115321134516805704aa29ca01bc02d07ce00c454c8597002a26fc2078aaf006e294403386890d92307455b4037802a26fc017805100da064c01b8a7304a2027a01bc015137e00b4017810d032600dc55e857b00da0f9c0188a9900d208dc1208053150500de24c8b70806300544df840b005a2aca00acab3002a00c45394015810200540478a62802b005407b802e802b))))) (q (q (q (ReplayFast.packedGroup 6 0x150c238851b084a15c42b1826911fe0adc2f18359071e1024269849b079a0f6c30384c688130cd420483ff14f6139c4af8a788813119427c86af161a102a1d9c3750a8606141c8810c82a3054449941858cc6061437d82a5081225b4079840d076628da206c5e510e20a3423280e3146110260c286fb054a198c4b6821308120aa42038d6f159910260c282130df60a94331896d0036101e4388b5d081106160c28d3f0cc625b4152829f146e1aec33f840706750ece6b783b2830b06141528663081e10321d9c6bb0cfe216c1be898907660e62207c96d146e1aec33f8d6f10b62624443440d92da28dc3578b0d10e207d447d440b90e210260fa89d111d90ffe0a883fe880f101c4c4840287ff1f2c1908912830b0ffc14f81850df60a94201837d080e148c1b185390871101e4a1831b0fd1100e479831b0f810ffe0c2831d88ca346214fc54311fd061637d81850f9e245c4ae811912a50a3648b895d0bb6254a0c2c6fb030a0c4c14f87cf12660c741fd41858cc6119427c86af0cca1b6c32c82a50a86253447d853901ca116447f8d23126617b4146818507f70aa444e43f38b7604921f2c3e5159d03361ba812f184203321f5c50b18850f9663c82f687a30f440144193968e13e20b4c38d0325046608c8168820b13e4313810487bf0f146b343d189e62d0a1e7c35d15d90e960b083a4819b073c06380cc876b120c47941678a8a0e3458a81e102ce027a1d9c35d10c90ebe28f852110f10eae2ed8878875321fc2ed8862874b055c01441a982ae04840d443a189d60e821d1c4f306b10e86014800116bd0e7e2ed87de870314ec30b81f4839b343c54d40659a1213040328ac103990336066802886a703846a6434f86922f2c054418f81120c8c0c74205836e0ca40ff82b1138e0d3c43d820504ce049c014434b8bd628d21a3c0f314550d1629c803c862f344431986b1007d02de1c6826506ea0c9c01882a3013e029405b8b148063054c090803085c70d9c0e142d78d2616c2005c00b12f90b0e1e384a0801725ec161895700160b8a161c2c312ae0b1c07b854714e20a941a2831706f60b5c41d43458ca60c5c1bd88c51a2624e2171c36305c60e6216bccab11890b0e4bd8957058e0b0c16b4311872208d2161c3630a8e29c4188837d05850c9e1ba888a85af0d8c16b8310862f0d8c188c399061719f4355803e860328dc31e89d085fb148c2a8869d19110bd65ae81f485df1a0c65a42e38cea2c34441837f1a52220a16dc6a905b5002e1bf88828007000c005421f8006087a0f4c00303d10b6e00186a685af0dfc1be8856858f0b1c4bd40d381a63422163c7e312fa255c23282c6859f23c468442c7858e00fc35d867f06760c9415388aa858f0d8c291890b06fa03e2161c37b11dd0b061908bcc8507027c5e5428181720ebc2184251807e093635886bb10ea32fa111c3b909ea350a110c16f12c5084618d8a4683f3148c6b7417383f2180a027c363009d007600e8a0e821f043c0b941ef8a4607ba0b9c07902e507be644869d07d5077e1bf8c99182905fe2e886e28007077c3b2824d09a605fc001878f0a4a06c41d283a30a72084437f81ef02da1d3c110867504461a8a108c25103bf09343c782810f1214dc108877503be1e5a0f2c5a303c908463c7817f00060e841d18210849b1d943c78539049909f60928d2284a31bec0bf41df8bfe000c3c7852503620e941d18c2909a6077a126c00306c21e3c29281b1074a0e8c61483450871088600183611785084622e8c1701be2d820efc0030bfe1e3c29281b1074a0e8c35181df0c621b940898cdf164602e42e8889682ff1c64001878f0a4a05fc111827c82ff1e3c29d80030a4a06c41d283a304421e5c2ff836f0a0e19c40bf863b0dde1ac4591814904221d6a110c221044717fc3cb4221800606c41d183a50f1e149429d86710dde088c11085d116461e5a111c78f0a76044c0ef87968443000c110836106de1da2110c0030f1e149429d83a3074a06c4283863b038602e42698d4302fe1ac433886ef1706088466683eb0ef10886001878f0a4a14ec1d183a50362141c31d81c302fe1ac42a8842d0ee9084600181b107460e943c785250a76141c33f8af4841f0e2c16741e596b2021403b834883bf000c0d883a5074609420e2c5fb00b105ae1be898c8007000c3c740cf86420ec2047c545011e0792001c0030e0d032606480cf0051000e001879680df14cc0b5808f00de088208ec349034601dc05a809f01e1000e0e2800303de1bfc29984d309c2136c3b687650f12047423885430e322f7460b81df1982088a0f7c6ff09be1e0208ec5230bfe0e941d181b30a760dfc35181ef0cea060c0f3401586c6148c38482c4801328dc21984828007071400182110f022d8c64e80b90eca148c10785c10e61000e3b285230006044c0978749073e0e942ed8c851726122a001c1c504220d8c26a84dd08f2109c0bb8523073e002400183a5049a1b9437586f10d3219fc141848b002a047415c85e5151a317453082c1067500562ae839f0ab61564314862b0db21b1c2f785a9002a2ac42e58a8b0b160f4409c85e88507148c2ff83a5074612044c386a30a9228ea126c479084e000c2ad85591912180c64285d1090211fc62e8a3303fa2dd436385a9147d084610887810422148c2ff83a50746) (ReplayFast.packedGroup 6 0xe1e00988d0831306243dc42fd86be2eca0c4c2fd0fd1060e1c38b9882fb0d840c4817d198e18c40c184ba83132bfc1b0817d0312331a200c0c3018220221ffc52312e50cf6290833c87f31ee426f88e087e7244464488b687df030c3f643df90ee13843d543d186de0da43f743b586be0d8c46f417b82f61dea102c371040905f6292817c800f0c8400343a385ba31da1aac4d5166904f61aa813c873f004c005406b80d6306a179c35f05e506461af819086a70dfc5ed42e186f60b821a8c5250a99083e18d893a83cf0df41bf885a81f3148c1b1837880c7119403140c799121eca031c35100c614ec1bf80f9018e154435786bb161a19fc0eb814b0f8233ac1bf87771222079c18988f3041e23aa07ccd5506a20d4c031c06310fa018c07c885a80670df401940f98a420d44031801306fa21441af80f886a323ec4a680630a4214e42a886af161a3054438433d85fa32242e0850318c90a3e1478a6a8613148428f87d685cf33cc35d40338b8200ca12bc3b51221091e1be85b880c732dc0314239818631d2117c82706122342116c35f171d076e1b18256838b0f0402a406388ca018a0d1c7b30f9a1ef464a87d080c7018c00981a301be354c51b86b50c4604044a680c311a1018e23280628347355451b86bb0cfe0cec201837d131216e44744063838a257400980631166068c47a41c59aaa305c5108d6f01ca216a0d1c53905f905b62e783a282571374453411f84d2228a08ec11f045a058c0ed411789be24fa021c04700861272068c5230a4a20fa00fc01f002229fc04740cd94b20334123823915ad0336571823d15a5032e29185210fb9031e2918521120d01ee6868d3e80270a9400940718a8a05740b44013819a01c403d811d0026028623280a080f7031c41c8071019a084c009840700f6068a038c0cb00e20334063801308ca068c05040cb88ca033400980cb00f60282065c0131a7e031c066846509f21abc3588b0d0c661a2c06881f50346032a068c8f7101a05b447a40a181e6028451040cb90da1fcc3d3811710d5028607180e510a901fe09b8b7a80f70dc460b8bdd00e61b7c10381c51a45004e1528013067a01c61cf80cd01e6034403d84e709d201c425e84b90bf62bcc15480cb014e08bc03f40718a8604ac0508b8b00e21342095c54306e227b414282a911fe182419b835105ce1294172407b8a8611c41ed81c500f6032c1e8812b16c90f6e2ef83de80f711c4263807b17a50f4629884710196308409581b901422d6c21d89ec873f14c423881b70a8a0a9428d84230c490cf615280c7067a11940798a2101ca0d16408801d10b50cf615280cd018e068e2a28c17072229fc0078b9f194234d427986cf016a0fcc691411d89d211c45e2815d0346168c6108371182e17cc00780770dbe13cc08e82070b7601a2009c2a5068a0cf400e8361073e0cf42928012873f1cec42d4345854a0cf41b08525146e1aec33f8cb707320dec1be88f2867b031c1528839146e1aec33f8811131220fa0e2cd1b024905fe29c841f08ba115a066c17f068a071406680c7067a14941b38a370d6218cc66c81c302262dec1cf4345838a033419e8525146e1ac431983d0867b031c0668826838b033448b41bf81be0d140d1416d8a4a06c429c8cdd0182107c0df833d08261ae2066c46502fe031c066816d0a4a00740e283db146e1ac431985b115fe044c5bd887c87b7149400e8a370d6218cc294887e838b0074431416d82da0d7429c8d150ff505b63f78d6f0a462062066c3db0a4a28dc35d867f0d6218cc2d880cd02fe139c57f811316f624841e7816d127503361ed80cd0a4a28dc35d867f079e1ac431985290a8a23fc49f40cd87b605fc2928a370d6218cc57f81130d7619fc37380cd09d61514492892d07660fbc0e2891287df0d841bd886f05c20c4c2aa889487b7031c60b80df02fe0fbc273816d08e20f6c29c83f9019a159c1e98457083a107c260883287f31a54309867f0d6a0f3c01f882087df031c1ed8839146e1ac43738837190a20fa1edc0c7102d0d161e981f2830b2c246958b7a82ff11941a280c702fe06141ed882687db150c0e243db8a7614942a886af161a251c48b89d10ede24cc1ab87ce830b05fc0c2887082ff031c0bf801d0a760ea440b417f868a11c406381850ff605fc27c86b10c662bfc43181150f5613a454d417f86c214942698a370d6218cc3738cdd15fe044c443887d02fe2cfa1a2c46506890f46294895287530d7468a43458bca0d141468aa2868b031c0c288391ade0d1444383a916461bbc3558b00868b1fe43fa87fd0fde13741a243a98752221a1e6c5230a4a20a21dfc5250a3e208a0c2c465030a11c406684e90496305a068c3c701a2110a0c2c0c70df613dc65b8184849705742a2824b1789033665b80cc873f25340608826830b17940a2833502a2061451a8a811ab612043e1839f0fc10ece4c48c8511d50ade1e0841684d309a415b83ed07dd0ade54a8401136509a65428a8b07f226c20dcc1b90db9009618a802481970f44065802884cb09945f34185866a054453d41358a763522066c151066a29e2063c54306ea06142998b39026a0fa42748acf02620bdc1f283bf039e031c1d28bd318e22eac1ed80cc82a30ffc0a84135830a14cc1d98093018e0dd45d08d0d16720e6c09a8663036a)) (q (ReplayFast.packedGroup 6 0x147c440422f86c6148c26a8bba80c3244401d885b03f223ea001c06100060702114c123035d088e26d89310c7a1d120f8c531077211c458483d907b617740f842178a461d9a0d8cd4f1ade34fa029cb29121d00ee01d805311f500ee01d8053122d068e0f28d228077014c01d86fb0016068c2a38391046a06c410b82e1104e257418b806780ce253210bc537104e257423280e5062e0d444a686af0db61a6c0338947041f0f542088505044506c61b8820f0a8e0e4411a86fb0016347c1df85371266209c4a9895d08ca03940d8846f0bfe153435786590d361a8c154889d042e0a4c22882238482348a107c1b705620cac0ad8791138e33841a480b3046208a407841a380a600ec2a38391046a08ba05ac5310c661b9c6828cdf1646044c05c85d1088a028e28b85310446128a01dc0530a8e0e440db8bdd11e234d405180130075028e60b80b517ba028c66b80a308ca083c0b280a90345083e0058329041d028e29c83910a8e32840db8009121e028c69f83bf0a9e1ac431987cf069b254c4ae8cf1104d0d0e35587448653136c3e7431188a61252170c95709b2251a163c3d508221414685428989aa20da13ec5230a3e34344aa422189a608820e8c3c504f905961218d22812b0594579405380a623ac02981d1122200fc35886bb0c661b9c33f8289073e151c04a8811058e0c443e042c7855e340c1c388f2812b1b9c16285d10c66148c04a8aff15de23cc08980b905c234044484289916e0fcc65a8905102230b4194405380a60a2435d867f08150a26029803f125907a629185251031003e0078ba28217042c0f44053858e0a241be8343073e0e0429b837d107e14941b0805286870df456183990cee19f431986ab007e0bce4748cb5107d0b1e17982c7073e004c1be83811a1a343c3f4846501ca064c04482a911610b1e1be834d058e0d0c1c0c4650c150d3600483299a1a0ca21a1c37d1a1a0c6a194c8b5172d0c6e474897906be119429c851f092d0c3e23487da85e70df40db82f315860e6433e86ab061e0b1c232803f19c61fa2187c1b7001215141c88c171a6a02d44878839146d0bce00983910a8e0fec5ee42d7985a26b464742c986be1eea157c53706f60d8c291831b0651090e2fc85f50485095615783650cee095433082c884ab17fc33a86770cda1b9c300424388862e0c1e28254847708ec4e58ad104862b1a16ac34d176904461a68110847b0ddc1ac423b847608f412489d484772b7411d89ea84f3213c13c8860852f0e94265427983ee2112133c133125109960d284bd035d07b615882d482672cf44564123824604cc01441eb83d607b433642578a7a326a056c36f01590316062827919f5081e60a80e70c860bca102c37d062a0abc556822c839f29644f2824915ed042606180c10f35000e0848002821b0dd4086417f836a0dd413240a982fe25cc00482c702fe02a449d8523037e1aec33f8483129902a610281cf04ae0a5c686896d0012002c0df86bb0cfe0dcc42c817f04ce09ac05482068583148c598429782fe0024005894d09b614dc4b98921058209d2133c9731312241212bc17f07020ffc12b42079a0622920e7c17f106605fc4b981cf04ce20d4004817f12de06fc358863319be2c0c04ac2b1012a0dc41034267906a00240bf896f04af06fc3578b0d129a2bac43e41cf906a00240bf81cf12dd08160bf894c839f0c3c0dfc537168905fe1338521001205fc005853709b6153c35886bb0dce19fc64482471222340c15388b082ff05fc13380091ac623940df85210a6e153c35d867f0d621b9c1f98d03054e22320dfc5210a6e153c35d867f131223a20bfc2970a420e0426d82670a6e153c35d867f037e0a9410282570a42099c0df8381052e0814152852109b614dc2a786af161a2bac35d867f0d66021c35886e70d161b6c1ba8911083e11742ff82c51a0617441c388eb07660c843bb8909068619bc236817f165e073a102c4db0a6e153c35d867f040a262457d8942840b0df43bb8d0305ae0814205c98912590b5e4c488b0852f0e04133852109b614dc2a786bb0cfe340c3578b0d15d60aa442341bf852e002400584db037e099c00482d700150a5e152800904ce002c14b883f05af148429b84db05ae153a14bc5210012099c005853709b6153c35d867f05520cec4c483251121099e1338009001633d429b829687f700ec69a4267854a23ec290839f09b611a429b854d0d6a188c68e83fa8077099c01d8cd687030024005417f829612ac1a480df02fd0636089813b025206340a5816885db11741c042078dce18cc176409586e20e2c15881b7096a081c04a8d2285032f3467141cf8a66073c14084a28653136c1bc42e586420cea0ffc2b1065207fc172848918e50e1e0da8b3310b60814448429788d20a5a054c2b106521adc0548cee852f2344317895c841f13c454d41bf90120a5441f417d870a2e72004c009070d018e0df8348801300240be8063041e004c4b9893b11ba0c2c14b406387da018a204c37f042105f6004894c82f70d84292853b06fe05f42a7837902f62afa187c6b10c660c3a1c3c0090fb50c3e4198c6b124106263da8ca90f3900262348013001214e40c4400988d2148403183ed070e00241af8d13061e250a203c37b092d0026009852111d200244644387870e030c201c33d12b9) (ReplayFast.packedGroup 6 0xc4c05e84190206136423289e28207039c4e284d512c102f6065800900d2002c29b807b03ca0cbc1898c39017a105c23288390aa21aec33f833b128d039e44c8889149a1ffa03dc00900d2305c07480eb045101a62a3838d0012305c0ce806906e6072c37d8a7105ae270c06540698012192c0658547071a00240ce8c1700d201ec07b855f0b9605f42fe407b80e208045b540698196002460b80eb01d2048c06f8547071a0674269806905d601ec2b28b510406124404f8ac908ca02e4651407b982e07ec0658547071a067427584e909722d4411f858b01a901a60348009182e068c61c8d5109a6040c276844301ce1ac435d86330cfe2bc4561839906f601ea081c41509dd01a661c80090196134c27580710be617dc25c820900d2086462980d501ce1ac435d86330cfe2bc4673807a81cf257c27c40d588ca0ba445140cb8a8e0162038cc2100e1031e10180a50052024466140b5840613a409f8070811f13ac04c81aa80f7207c65588c88013002415c82a500fd002603d80a9001201ec05480b5019614e4047854f0d6218cc37380d501ce085c06387cc81cf34340734009801214e46b187db03de1fa2073c7dd0f7633ec3d040b580f60024054808f1a1e02d43e780e7042e0dfc0f887e081cf00243ec87e5052a1eda05ac009015214e41848d0f0a9e1ac437380d480f7039c269807b016a343408189630fd205bc3cf4103816a039c26982b900fe11c41ed854300b217cc2fb81250432314a05ac0e700f6023c05a81b081db14c42a1805904da04942ef83c516a5039e03d808f0f5609043e740b58a46147c3f0407b811e03b4686807b016a136c15c807f01ce343c1fc853b06fe0d7c10883ed022d03b603d80b51586023c26d82b900fe039c29d817b06fe084408440e781ce220a03dc0b500f602d426d84df09c2209c4a98957128e06144ae40b5820602d410b8103016a05ec15c807f107e3434615810b02f620fc0a68c9f01be2f2c076853b0a9e1aec33f837f157e052c08382b10c1e0c4c1bc810f86be23a2084c81f07da20ea083c74b119102d6081853b03660ae403f895d0bfe148c0a6854f0d5e2c3434d80b51a1a24cc1f6895312ae053c0ea831104ad02d6081853b12ba148c2a786b10c66053415c807f069a27041f680b5104d040e15c807f011e21c40838c2b024e34341dd8373036a040c291828b10a221fc29c854f0d621aec373867f1ac20b0424185d70ba616f443483ed138e13c4135802904562aac5368d030b3e087a083c08f0ff632ac4284103811e221a06ac7a90f5a32243d140959872124c175408f811e14dc25382b900fe025405482a5061e073468680db031204244ff4095857201fc110826d0a8e035404a8165020e040c026804b0b21035611082b900fe151c15382a5011e129c19b810f182e2f7407485ab01aa34244b184f503fd043e1c6837307762c7c09e82b3013e05a408782a08443023c25384f11a1e07fe2328a9a839b13c40e641d188e206dc29883a7084207420fdc81d1a9505f61138b1282cf09ac5a1408f857201fc00580130012023c0b381fb02fa134c09f83f919561e7a0fdc2b900fe002c004808f02ce004c0be84d309be04fc0f1c837195623820bec2b900fe00240b38545071a2c5407481e103c600ac008842705160ae402c84bd098a2aa45558a9304da05f42ce812519b60f2410486d31512296c5a78b7518ae07ec1f38cd3017905f62c1858515122df452d413f88e204fa047c38d048a0eec04f8bcb011d05260a48537094e153c3f482210f3d052629187e880ff00ec030807f02921eac02787e882931f3c03fc03300c200ec13e837d03fe05f46728523161a19d41238d03077a052468682a900fd0526154814883ff09f41be84db0a6e07fc6868293037e1aec33f8d0305221ccc154884883ff09f41be84db015214dc11881bf0d621aec31986970cfe340c148866303fe1ccc44041ff86e2349c3fe87eb055e07fc3f842919a4209f6438817d04fa0f32120c2170fd1081e64c8aea83e314dc28f84d50872085c1644149870a339458686af0cea05f41aa85231996091c4714035806a214a073c00909a6353c0f883de806b32ac3fe4033801600cc0308035015b14841764035806602b40308035073e14ec1da8800815b00d46a98033129a0bb403040338076018401a80ad0066221a05dc53906f100ce009887d00662142056c03b10e100d601a800a80ff1eec0bd880a806b01841208035015a084c05d839f040e0a44269814908e214c409b807f093e17440738c151a9a18fc58684610dce19d459f824711b1052660a8ac30a7618fc58686330dce19d4357824711d20b14404814911c1081e0d984fd0a461494410820710150a465618bba817730b4056c39f052211c42988d0d01a202ec60a84d30c7e2c3433a8247101205ec05687ba8523070c05d81df07f1070e291810b8a3e25e205dc0e7193d00d61208061006a34341e6853108e234cc2698c150c7e25740568826806b0e7c66583850a76039c60a8cc90c7e19045868d3f0c661b9c32e86af042630b4413865f0382070c4ae8b23029224bc46586e7164633342c085ff006a0e140d98263017618342de82910b92042a120c0610076090444142938a4614943fe424190e2004c690867d0d5600fc44342358a4a147c3fc42318a46))) (q (q (ReplayFast.packedGroup 6 0x10615c8009012e01c4000803300c2010404740978a1e20e2020c4a70082009c26a8c2d049e25aa047c2b9000234cc0304071857200040198537094e00ec038808e80f30bbc17f40718572000403080330a4a01c429281bd00f234ca047cc3f195a0ae4040c00100762142038c4a7004e34ca000c2a7000101a6656806789a61364443816f10ed000e37286ef161a18e40eb8b0d0bfe06cc0ec81eb0005017e46584d5119901161af8bba80830a2441d402780d22392000c0011a1a009a01ac2e102f225740f7894c804f00040208027008a00d429d8009026e134c02f8af9079a01c202fc00905c225740f78066808b009c46840118d6228da000c02700220004004805f008a21c466580b480f332ac144406989aa238202fc0351072010401380b51a3e084c0044041804e257401a853b0a46153c3578b0d001200440208045004e01e2022c12f06e60ac4195825c808300d429d802711a232b44134035804e00044384027804e343401a81c31add00d60008027001230b402040279586345c013402d8cea2c3404d4027804e00040048293006a00b404b403589a6002461f8137110e023c3fd885106260ad42e88cc4804f1e0c00080270016002418e802d84262b32015c46b10ed009e29b878300220004149854f0d621aec373867f06760c4c5668035058a174423280090562057c0408001020a035c05c80df004e059c09182eb008a30e4014829b02a9009e1f787f710990046004801106560c4c000802b09a600b40978b2b185a069c28e814b0082017c4998465004d017e29d835306c6043a020c87d110e21c46898850805b00ac269800900220cac189802d0a76010409b81a70296017c1e6806900e30c04655881a80d30c04460405f95860d4a020c02d001200441958839016a20e46b7402d80220c4c000808e805700240088313005a00ac5958d0d0a3a01c402f889c805700ac0048041026e13a44db80ed01b6280407e8a9a808300b4004801106560c4c034402d80560024008832b062600040168041191e30b405c831d10e6212c43580bd88d20cf2016c009026e13a423881a7136e150c54d80ed154e00b456c88428083004400083130a720102047c7fb0a4a025a020c2350a9e1aec33f833b011d00ae004801106560c4c000802b0082343406880971ade02d61808932812f1fec4388095949a2142047ccf9109501ee23280e30269017e004832b0626017c034c0690a76153c3578b0d00e201e64e8893280e314ec37b405f80120cac000853900bd0106005804109aa30fc68f81f912f1010629b805f008201a63c18cca808314dc02f854f0d5e1aec586867f0f920104499405f8462153c35d867f008221c2024c04d18f100ae1de88471ade2272008c05f001200ac0d7812f164206b400080110a860164182808518f60fc420c88a28023002c008804880bf002401581af025e2c841c780010562057c1098123001606ec13583a3177e01260248847114e08bc44e404180820cea015c4d300020024015819700f6017c03484ed00e235dc04740698012000403d8079191e30b4469821b02e9017e000838f001200ac0cb807b0a72052c26982b103da017c276807107c609a4417854f0d5e2c340348bbf18f60c1402c85110a12145425182df0539017e29c814b09a620e4277854f00be2efc63d8c3916ae1052047c011023d01ee2a1826500b101e641c814b0a7200442a7805f8d5e2c3402f4011977e31ec03c817517d20044620407189220252034c84115fa226202fc89d15fa211a015c4d30012069402f8009025e04dc0bb802b09de150c02c83dd00d211944da8a91153a2edc52c406985ba0b4461c80d518f6260414e402b9072044c26985390a9e1ac4319802b177e01246828802805713ac3358c390ac2159402c85090a2610fc01580db13d9017e004812f026e20e408980010562057c5d3853902460a642a781bb03061ac41ad86330382209c5dd87fa80832b3418c8217128500ae2758bf70829000660b80cb001200ac0178cd10a8e0e3461d808101be03a4091800102ba0a7c038808f0bee025c0208047008a0f841258c131a6e0a6c03d8465114604ac0c940018056334400480e90246032c0178547071a30ec0008225012e15940638b5104b60baa000c00b0056334400480e90246037c065802f0a8e0e3461d808100be15940fd8b1705d62d44101809f000201040238b6900d201ee4af80cc80d3228c23284d90325017e325800880932014655888e805f066c5ee402b801201a40158c8f0df604bc06580f717ba06bc0f2813900960cbc182841b00920352015cc17001201ec19780cb00d203a407586cb024600ac101809f005e017c05a847101b60714125405f8626079402ac00b056e01544e284d901a20b8446b8a4d1059015615b83bd08ca039c26c89e2805f0b64017402b80f60ae400480bd00e2032c2f985f7020620e407580e902460cbc36580df062601a40158b6700aa271400d8d4480ab1194073812b13c500ae01580cb0bee17cc189828b197a036c02a83c3024a2d4410c85b50b76106420e83d3020e017c11d858108ca29640e7875104ee07f432386d10b8a16542cf8ad6820f119441c8107111a0cec3748826820f19d436d81f282070e340db82d3059a082430d40bd81960024034807b03ca002c41c832f0d96) (ReplayFast.packedGroup 6 0x6c4b9403194e200c4691407192ba221c00e883f1ade148428f897307d225e2036c0e5041d01a66a98ccb07d20f32032c06500060ae43e787b900d21f0401f86bb0cfe0cec153818680d31f3c1858246802320fc292801080cb000c3f4401180220f5a018c1b706ea3284193803102d9017e2998bd480bb2c14171405580da05c2026c35d063e2e3a019c05d03ee0d04019400980121f142788d0f028a1f7c08d8a3c80970df4119404586420df407c403d8ff6119c413402f805e00ec3d2403587060dfc499403386d60312017c2b900fd009e0bb80a8803f11a46538d10803713b41dc8cd905c6044c05c8b68801f13a40d7400380062344001800f018611a4201400f8006007c4a64003800614846b7800e8007000c00f88dc801f006c001c00305fa003a001c00f000600ca007c027003e003c001887d06fe00bc17b85d104f625ca017c02f003e25b46b7402f803e000c43e4027805e0bf401340339a26221a013c003005e003c013813117ea02e405e8886805f007c4b7801f000621f41bf838112e5009e01785211ade009a017c027003e25bc00f802f12da0112017c4d512d5009e00188830002000c00f8c3f075e14dc2a786b10dce221c64482c50756217a00fc01f11a2007c0078001004e00bc0208032805f003c013801f005e002a013c01f001e000c00086af0d622c343738027006a00f4020c543036a13a417b8acf121e0f1c5d48423052d00f629d8a150002332c1468d6113a223f41f68934806b21744398365190a148c30186d710d9009e00586af161a009c3e48001003e1ac4373800f0a6e1a6c36d803d02f200d448b876112ba251c1b285230c0a180c07183d508b610442df85bd0baa1414685859b05b617c201ec01f00021ac43738ccb051a35844ae4033999628da017c465146e00fc27c8ccb09b205e44a44027800621c400fc003003e2144020835d1a2d007e00f802680570fdc1aa4027801e000c000802710fe05e401580030066000c000835f10c6221c29c803f092e1aec0f3867f0f3200ba019c523110d009e28f8a370d621b9c4318c85110d003e0078071004d00be1538846804f209c007c00f003a32ac00d400f8002003c29d801f0752201a00fc02d0e95006e0018850801f1fec001c3910a8e000c00d83b70036003c1c88547000606dc0008027182e05741ab84710992007c69180770b9e03c4059823c804f00041bb801b182e29fc3258391036e0204691401b8df6151c02c8c1701d6000c074807d0002003c00d864b01ee15940238bab0941006e60b80eb000603a403e800f035e000432582a70665003e00d8003182e009c0078c9d0066009e00184e9001614dc2a38391033a13b460b802f09a6006c0db8001019603a407585ed004e32742998a7117ba03dc1ce804b0aca052c0268425175603bc0c585a508da098411f84b1113e0ef4034402780020ddc0658c17072206dc5ee830317dd006e0018547072200f4013801b182d00f664e807911e1009e2328027006700041bb80651a45009e00083770722151c00180330196079401e834901d203ac03e805f0b962ea42c682a7004e2da45f98bad035e0c4c5b980548067000400585370006134c60b80e901d6032c03e84f900661aba032c06517b902062b585cf139901961c881b706062c4202fc531093e128423983c702d100f60db815b02b20c0c2b28359175609ac03e82c3014900ce34d8bdd0bda14c40a5815b014a12c42b283c708da2eac251401b803613a4238854502ba1324298824b00ee03c41dc8440803713a4238854502ba13241c680dd049601dc074801a804f13b4032401b80fa2d92001c08100361bec04b80030c9600cc4bc890912d600f464a80268067020400d86fb012e000c5ee814b0c9625e44b5808f00be1b9433280cb0bda1ab4019405f99122382019c05f00650206001801b012e0004040403d806600f418a81db11c100f614a88c280670a5446540038036025c32586fb0156002c5ee814b007600f426a85370a3e11940198002807b135429b803b0a3e1194019803d120d000e28f854b007a1aec46f894f127a19fc00140ab97ba052c37d800b019617b459b86110d660d5204bcbdd02a60e442a386fb036e14d403c8b290a363234691408f88ee230a02fc47700bd020645d891d08ee249a03cc65300f2054c14180a480f30e3415181e1024200c428881108037006c0f140719956234200dc01b0a3e01c429480118c660042038c001195622f2020c0011179006e413851f008201e400d829f00e101e6000880708ca0d7c29c849706f60a7c40940418002002c29b84d506aa1ac431980410a5232b445e404180160d5435886e70082321431982f280e30c5440f40699616152a020c001102d00ce26a845d0a961abc34d80f5166d000e18a822c80030104038800300820ae40008033007601e403487fa80cf019c21c4069910e11ec43e853700d101e615c8081000701e4068800280f30104038c0ab0011000e15c800100660184001808f06da14dc03c8070811f077c4ae40719002209a001c2b9000200cc03884d900c20e140048041026e11e429b8177011e000a038c009008202ac038400391d220241b780031645023e46b85d105da349446e407181a2023a020c2b90012000401d80330a6e01c402087fb185a214444381ef10f9)) (q (ReplayFast.packedGroup 6 0x1600282370492082c565400580022b9c2728004809f00044678bbd122901160008278807f0004133403d8002259201dc5270ae5006e152800106ea004c00581cb028e179437d80150036008a01ac01300161bec0118001053e254400a80e10a82050a018c0011281004e00f8001002624a2017c0011159009e1b483950ae613fc12a401380020024009802700f20a94153888511ce04cc1d84027800200240018013004e00ac153813312e217040618191191100ae00088e6804f0a94009402380022212009c0130043007400fc0010045007600089288027000448680090006004c00082b90c9625441c8854706fa15b41db80108027000444280010006002460883690bfe0ae40d9801d026203cc48680e300260bfc18989510c7e19041c58623003e239c1318b27055a0afc15d82bd0bea28442c68a12803f0004098837505f2017c4b880b918e9007600082b9028e17944bb80010a7e06cc60883690bfe0ae4237890d01c2004c17f83130266254431f864107162f2432e80f30552239c1318bb1164e0ab42288215010a28ba00dc0e1068d0056000890c80270df462782fe802300044bb400980022562001c97f000300240018001003e000c00082a500060004009839f0012018405080110cc6005400d837d0a6e0a4c1b1843900ce30fa00dc887002b000c00080110cc602840048061009e007441f401180120184050837d000600041cf83810012018444380ad12e5000e0088009002a00ec00d852306c6000c00583ed0042244a001c01b0a46000c0088009002a00ec3e281bf0d7619fc68182a71129007e152803a8007002400a80030075006e004892c802b00244318011002a009c004853b06fe006c005839f07da22e40a880e31a71006e00482a503f20dfc45f82070f8d00560048061003e005445c873b0cea19f458686ab03ea00fc43240158012018400f837d004e0e7c29b802b003607a400a83d10e0200ba00fc009003e2c34357803f1231009e0138003854a000a015c0090055009e0048061004e00c44318015809e0052018c00900c2000c1cf80270057198c1be802b10ca014442f402b815a013c49140278006002403482f510b9007e00481f510b9006e3e3886502f6206200ac01d1031004648b800985720024008801f06d204640158031006a148c01e80cb07da0054010893e802b009c01e82b906d2046401a83210a8e148c0da817708e2243c211801509a6139c10e834901d6006c2e8860306861bba01ec2b906d2046401a81b5007a24241858988807b0e442a38053004d00d629180270a6a05dc4a98471196e054401f81d10d621acc37380870c0617445848b530936251c08984d316a900c60158009003e04641b4852300220ae400581bf0d5e1ac435986bb0db61a6c37380870cfe180c2e882e502ee009c00584db0a8e254c01880cb0bda00d40c681290276054404f834e806b002c29b8535036a028c28d846d098212b41ea8946806323ec00584db0a6e0e442a3802700da0b3c4a3402b8012007c1b48119005600c41908523006a0fb429c8d6f10d2119420340358a46079c1cb86770dce180c2e880bb004e05dc2708035161224240278d4e806b240402788768063148c438807b006a0e141f688fa8057002400f811906d200ac1908539179a148c0138177037e09d444184d312c6331c33b86e702e625d2015c52312ae088c438401f801225741ae8321003e221c01580311222032c1f685ed1286004c1bd83cf0a72119433a867d0db61aac18d8447092e13e40a584fb09a6018a018c95d06ba0024190837d072e19f4355801f110e00ac00988e9146e32dc27e84ff040a250a015c95d12fa1194140401f80122574190835d0a76119c2048cc712fa250c33a83ed161a3054488401b88e207440c54015836e150c48781d10a1a00545ad4011803e150c004801100360c8408c8523004e004c01581b707222f74018853108e2243c59481d1019612f424e8d67002b044c2e880148063238452688368057007c00980090022006c19085230056202406787fa805705ec04a401f8012004400d8523001614dc26d8587007a06fc0228bdd0d6620440a58087031e0a9c401401b8232009c41389530b0e255c0c2894709c211842154011802200260328009003601c41b485230572004c1cf853700561f3c3ef801f00621f6c23482a50aa20b9c3e040318a8e2ce43e782f9025200c43e080cb02fe0c0c0b4403186fa10e40698962803f1f3c2918d6f0f55002600d80710a460194009839f0a6e1e7c3e78009003e1f6c1268148803701941528065057201f42a383910062006c03880650026002c03f8251102101fe1be838080fb006c03880650026002c015807d16c62424027887e80fb006c03880650026002c0f3807d068a013c3fd898d10f901f60f3802b06d20d14027887f00cf14dc291804f00ce1fea00dc07100ca004c005802b12a623ec00d8b63104d006e03880650026002c01589530a6e148c00f894d00fa21c401f86af0d621b6c34d86330036251c170806c80fb148c69984d302de0b82038c0650fd2004c005895d00e201f448880b70196034441f85ed146e1abc35886db0d3618cc294830712f225cc00d8c1712d2037c26c82c680fb0d7439d867d0d560d545e3897912d22d8c1ae873b0cee18cc068883f02d6) (q (ReplayFast.packedGroup 6 0x3615380f280130024002801f00ae00fc041808701160a9c00a800d01f629e45508253051d003611b8a1b144228a419a825304b202042ca82f1143215fc0484009800201c44d34003800a012a000c005003e015c01f8011066a000c5ee85ab0002003c036802080030044002800317ba335c60b8005003e004419a8001075a334403b807504c2019403f40038012000c0038c1717ba00340078185002500362a28471198201ba004c00500ae021c008801f066a00fc00389af00e6005a002c01f00120034002800f000600fc19d86770c660aa400d400d805e00240068003000a003c01f8007067619dc31986e70b623414591806302261744692803d011e00da006c019000a00fc00680588033001400680188037341c0154019800a003c01f801900360044001802b059600c200dc03f0036001c013820d14aa01141bf8c60803300fc003804f0032083452a401d80aa053c52440178d3e263c51a8bf5005100460168001054e305c0048007005a00fc32580571a1a00541be80330cf6188c0088d23003a09c400a837d006619ec3118016803b037c003864b196e090c0d18a7f0172032407f8cd104de021a008c007005a151c1c4810d005500360168332800f007c00680570012000c00880070039003600f8005001e00b4001800900620044012801c8003025400f800100ae01f40068331005e02244d7806b182d003602b807d00020ce40068085135d00360358caf183500060008375038e024c29987bf001a324c4f682a501e1000602b807d05560e3402680e901d609cc00083390281013658a81dd0a12072419f89ec805300a4007402d809600fc007800906c2019c01686770726192c0f3402d805a00ac319800f1a0e000a016c0670096192c025803f001e00241b081e701e601c41c98985143619d4196802d161a269c03d8a2113da0a1c142827f05f62cec040404b80ce000c02b800f0a5e0084004804b002900a608a8020802f005403182390055004e00980630182117c02989fe8027014400f804d00c6005c0098038802f0134031803f001e00a40608a0b00b6036c00b8287050a0a9436f8c1680b7009c02cc2a500f1014602b801f00fa0ce453c804d88be018a019c77707260d8c02c4029803e0c4c00d8d4719b9004e014801901820a94009401980a200cc0304013803e0064030805b002614b402e4019803e00643118101006b037c60b8070803318dc33d803500be013400c40918122300a04ac01f0009024658d86c517b102364d78a7b03022922040c9ab01f6285a024c0a7135e00f40438048808f011c38d803a805b02041958199005e002400e8bdd00460dfc0168bea807b023401e408f88c600f201ac5b1006900361ba800c811726e454e80fb1449021e045803c810b02240174081803e0cca03fc41504d200f203ec9e7064a0c8c02d407397ba01cc60b401b80fa016c1b0801a80fb0d741b3802880f7026c01d407981e6286c038c0e30045014e15480da804f036c01389f88027039400940278802009c029406d82ee06f408a834a80d3038c50d40678012000c01f82a500560cec33b86331a0e003a01ac01f060e016a019c03f000a00cc02d801b0a5a2932019c005007e002400785b10066231c31b83410cae0ff401a4027818602fc013406585522eba01fc06500ae007c004803f000a0a9c007801506c21cec33b801d10ea000a032c00906420082000c001028d018e000897080c300044a5405f8002247a02dc00112290166000892a80af00043f340538002236a028c001119d012600087ae808f000445440418002224a01dc001108900e6000889a806b0004457402980022092013c0011061006e0008814803300044814013800223e2006c00d0032015c049400f800220f2002c005001e004c005829f04be0cca007c00f0026002c00d82f7193a2b3c02080488037000400d80050626004c00586fb028e003c02980270002051c2f289bd15621014551400f800a006c009800b036a150c014800f05ee327456781790782123405880d8805313ac0cc819f013a0ccc1f685fb023a0fac16a839a801f00040a385e50026002c002800f066608dc014816102ae065401a80c916fd00d600080050026002c0a384eb001e179419982370052150c01a8059098a106201ac01b006a0004467895b1296325447c40298026002c275801b02ee0f9c52789bd1562106c5d78a610afe016c30e86c90b5a165455c400f800a006c02f40058026002c2a180050052003c299847109d20142007c0010026002c37d8543000a00a400d85e5028e003c01c8951004e2ba4573803b07ea0f84570403982c617ec186400f8026002c37d8543000a00a400d81a10072011c1e5800f0a6a2dfc21d809100c100e600081470bca0a7c4a88039004d00a6009800b036a13ac04c809d03520e8400782f7193a2b3c058848c801f000401f85e5028e2a02002c01300160014098800e800b0004002801300161bec00d85e5028e0a7c4a8802713b22ba42028ae4800b0004009800b0a861bec00d81b502ee0f9c27581ad035206bc0b08163025a04c401489510bca051c4ec8ae9000a00ec5068607060602ba013c001128a235448d8967126e219c01340618372032202fc0130016014e19683ed05550146021804107c900ee000805912b225fc4bb8c110075) (ReplayFast.packedGroup 2 0x12000c12f8003000200fc01a800d1435000e0008007007e001402b80030a66002400f83390092008c310800f003a002a007c47109ce010c69e806880130014000801f00ae00fc0038009067201244d7808914f2010401c803b01f60d741bf8cc7008e19d42738b0d03a60232004c0090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19506 : (runProg 6 (evenMask 217) (s19506,get4 s19506 0) p19506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h72 h80 h88 h103 h120 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s19506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5083 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R (R Z6939 u16 16) u80 80),Z923,Z923⟩,Z1834,(R Z3180 u64 64)⟩,⟨⟨Z141,(R Z5296 u126 126),Z141,Z141⟩,⟨Z1127,(R (R Z7441 u16 16) u80 80),Z1127,Z1127⟩,Z2152,Z3620⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5548 u60 60) u124 124),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,Z1396,(R u45 Z2302 45),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z574,(R (R Z5970 u16 16) u80 80),Z574,Z574⟩,(R u29 Z1564 29),(R u49 Z2527 49),(R (R Z4663 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5136 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,(R (R (R Z7074 u16 16) u80 80) u104 104),Z959,Z959⟩,(R u109 Z1905 109),Z3393⟩,⟨⟨(R Z189 u72 72),(R Z5377 u112 112),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1200 u119 119),(R (R (R (R Z7464 u16 16) u80 80) u104 104) u119 119),(R Z1200 u119 119),(R Z1200 u119 119)⟩,Z2186,Z3729⟩,⟨⟨Z486,(R (R Z5622 u60 60) u124 124),Z486,Z486⟩,Z1425,(R u45 Z2331 45),Z4274⟩,⟨⟨Z606,(R (R Z6342 u16 16) u80 80),Z606,Z606⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2591 49),(R Z4919 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,(R (R (R Z7197 u16 16) u80 80) u118 118),Z998,Z998⟩,(R Z1972 u104 104),Z3464⟩,⟨⟨(R u8 Z262 8),(R Z5443 u96 96),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1321,Z7494,Z1321,Z1321⟩,Z2231,Z3773⟩,⟨⟨Z506,(R (R (R Z5699 u60 60) u112 112) u124 124),Z506,Z506⟩,(R u29 Z1474 29),(R u45 (R u39 Z2397 39) 45),Z4443⟩,⟨⟨(R Z694 u16 16),Z6793,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1753,Z2754,(R (R Z4976 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5242 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1039 u116 116),(R (R Z7408 u16 16) u80 80),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u39 Z2035 39),Z3564⟩,⟨⟨(R u8 Z308 8),(R (R Z5491 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1352,Z7702,Z1352,Z1352⟩,Z2260,Z3866⟩,⟨⟨Z547,(R (R Z5771 u60 60) u124 124),Z547,Z547⟩,(R u29 Z1503 29),(R u113 Z2506 113),(R (R (R Z4541 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z773 u80 80),Z6849,(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1814 u103 103),(R (R Z2993 u124 124) u126 126),(R Z5040 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5099 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,(R Z6963 u104 104),Z929,Z929⟩,Z1846,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u8 Z158 8),Z5317,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1146 u118 118),(R (R Z7446 u16 16) u80 80),(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z2159,Z3649⟩,⟨⟨(R u1 Z408 1),(R (R Z5569 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1408,(R u109 Z2313 109),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z581,(R (R Z6234 u16 16) u80 80),Z581,Z581⟩,(R u93 Z1591 93),(R u49 Z2532 49),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5146 u96 96) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R (R (R Z7078 u16 16) u80 80) u119 119),Z970,Z970⟩,Z1936,Z3412⟩,⟨⟨(R Z193 u72 72),(R Z5403 u112 112),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R (R Z7469 u16 16) u80 80) u118 118),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,Z2198,Z3739⟩,⟨⟨Z492,(R (R (R Z5644 u60 60) u112 112) u124 124),Z492,Z492⟩,Z1441,(R u45 Z2336 45),Z4319⟩,⟨⟨(R Z614 u80 80),(R (R Z6749 u16 16) u80 80),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R (R Z2649 u56 56) u60 60),Z4928⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5206 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z7296 u16 16) u80 80),Z1005,Z1005⟩,(R (R Z1976 u104 104) u118 118),Z3489⟩,⟨⟨Z282,(R (R Z5451 u60 60) u124 124),Z282,Z282⟩,⟨Z1329,(R Z7516 u116 116),Z1329,Z1329⟩,Z2237,Z3799⟩,⟨⟨Z511,(R (R Z5715 u96 96) u126 126),Z511,Z511⟩,(R u29 Z1483 29),Z2440,(R (R Z4459 u60 60) u124 124)⟩,⟨⟨(R Z719 u80 80),(R Z6801 u118 118),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1757,(R u49 Z2902 49),(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5255 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),(R (R Z7414 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u8 Z2045 8),Z3581⟩,⟨⟨Z340,(R (R (R Z5506 u60 60) u124 124) u126 126),Z340,Z340⟩,⟨Z1356,(R Z7720 u116 116),Z1356,Z1356⟩,Z2272,Z3875⟩,⟨⟨Z555,(R (R (R Z5786 u60 60) u124 124) u126 126),Z555,Z555⟩,(R u29 Z1507 29),(R u113 Z2510 113),(R (R Z4547 u96 96) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6869 u116 116) u118 118),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1819,(R Z2997 u126 126),(R (R (R Z5054 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5112 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z7039,Z933,Z933⟩,(R (R Z1865 u104 104) u116 116),Z3333⟩,⟨⟨Z175,(R (R Z5337 u60 60) u124 124),Z175,Z175⟩,⟨(R Z1169 u24 24),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2176,Z3680⟩,⟨⟨Z455,(R (R (R Z5584 u60 60) u124 124) u126 126),Z455,Z455⟩,Z1412,(R u109 Z2318 109),(R Z4211 u96 96)⟩,⟨⟨(R Z591 u16 16),(R (R Z6309 u16 16) u80 80),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u127 (R u93 Z1595 93) 127),(R (R Z2574 u116 116) u118 118),(R (R (R Z4700 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5160 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R Z7149 u104 104),Z985,Z985⟩,Z1946,Z3451⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z7476 u16 16) u80 80) u116 116),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2212,Z3759⟩,⟨⟨Z498,(R (R Z5658 u96 96) u112 112),Z498,Z498⟩,(R Z1460 u96 96),(R u109 Z2360 109),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1723,(R (R Z2653 u56 56) u60 60),(R (R Z4949 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5219 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R (R Z7305 u16 16) u80 80),Z1018,Z1018⟩,(R u39 Z1989 39),Z3500⟩,⟨⟨Z292,(R (R (R Z5461 u60 60) u96 96) u124 124),Z292,Z292⟩,⟨Z1341,(R Z7554 u116 116),Z1341,Z1341⟩,Z2241,Z3818⟩,⟨⟨Z531,(R (R Z5733 u96 96) u112 112),Z531,Z531⟩,(R u93 Z1489 93),(R (R Z2459 u16 16) u64 64),(R (R Z4504 u60 60) u124 124)⟩,⟨⟨Z724,(R Z6812 u116 116),Z724,Z724⟩,Z1763,Z2946,(R (R Z5010 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R (R (R Z7419 u16 16) u80 80) u119 119),Z1095,Z1095⟩,(R u109 Z2110 109),Z3595⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5527 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R Z7769 u104 104),Z1360,Z1360⟩,(R (R Z2291 u112 112) u124 124),Z3879⟩,⟨⟨Z560,(R (R (R Z5808 u60 60) u112 112) u124 124),Z560,Z560⟩,(R u93 Z1531 93),(R u113 Z2515 113),Z4594⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6907,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1823,(R (R Z3021 u60 60) u63 63),Z5061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5125 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,(R (R Z7069 u16 16) u80 80),Z953,Z953⟩,(R (R Z1869 u104 104) u116 116),Z3352⟩,⟨⟨Z182,(R Z5363 u96 96),Z182,Z182⟩,⟨(R u88 Z1175 88),(R (R Z7459 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2182,Z3710⟩,⟨⟨Z475,(R (R Z5606 u96 96) u126 126),Z475,Z475⟩,Z1418,(R u109 Z2326 109),(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z599,(R (R (R Z6330 u16 16) u80 80) u118 118),Z599,Z599⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u49 Z2579 49),(R (R (R Z4724 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5176 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R (R Z7193 u16 16) u80 80),Z991,Z991⟩,Z1950,Z3456⟩,⟨⟨Z247,(R Z5432 u96 96),Z247,Z247⟩,⟨Z1307,(R (R (R Z7483 u16 16) u80 80) u119 119),Z1307,Z1307⟩,Z2223,Z3763⟩,⟨⟨Z502,Z5674,Z502,Z502⟩,(R (R Z1465 u96 96) u124 124),(R u45 (R u39 Z2384 39) 45),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1749,(R u113 Z2726 113),(R (R Z4963 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5230 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1026 88),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u39 Z2001 39),Z3536⟩,⟨⟨(R Z296 u72 72),(R Z5471 u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1348,(R Z7612 u116 116),Z1348,Z1348⟩,Z2247,Z3850⟩,⟨⟨Z543,(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),Z543,Z543⟩,(R (R u93 Z1499 93) u125 125),(R u49 Z2493 49),(R Z4519 u96 96)⟩,⟨⟨(R Z748 u16 16),Z6836,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1799,Z2964,Z5023⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5278,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2136,Z3616⟩,⟨⟨(R u8 Z357 8),(R (R Z5537 u96 96) u112 112),(R u8 Z357 8),(R u8 Z357 8)⟩,Z1383,(R u45 Z2297 45),Z4086⟩,⟨⟨Z567,(R (R (R Z5850 u60 60) u124 124) u126 126),Z567,Z567⟩,Z1553,(R u49 Z2523 49),(R Z4615 u126 126)⟩,⟨⟨Z906,(R (R Z6935 u16 16) u80 80),Z906,Z906⟩,Z1828,(R u127 Z3043 127),Z5066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5085 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R (R (R Z6940 u16 16) u80 80) u116 116),Z924,Z924⟩,Z1835,(R Z3181 u64 64)⟩,⟨⟨(R u8 Z146 8),(R (R Z5300 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u88 Z1132 88),(R (R Z7442 u16 16) u80 80),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2156,Z3633⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R Z5554 u112 112),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,Z1402,(R u45 Z2303 45),Z4154⟩,⟨⟨Z575,(R (R Z6042 u16 16) u80 80),Z575,Z575⟩,(R u29 Z1565 29),(R u49 Z2528 49),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5141 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z7075 u16 16) u80 80),Z960,Z960⟩,(R u109 Z1906 109),Z3395⟩,⟨⟨(R Z190 u72 72),(R (R Z5379 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1228 88),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2187,Z3733⟩,⟨⟨Z488,(R Z5623 u126 126),Z488,Z488⟩,Z1427,(R u45 Z2332 45),Z4275⟩,⟨⟨Z611,(R (R Z6343 u16 16) u80 80),Z611,Z611⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2615 113),Z4922⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5199,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,(R (R Z7199 u16 16) u80 80),Z999,Z999⟩,(R (R Z1973 u104 104) u118 118),Z3465⟩,⟨⟨(R u8 Z263 8),Z5447,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1322,(R Z7495 u116 116),Z1322,Z1322⟩,Z2234,Z3774⟩,⟨⟨Z507,(R (R (R Z5705 u60 60) u124 124) u126 126),Z507,Z507⟩,(R u29 Z1475 29),(R u127 (R u109 Z2420 109) 127),(R Z4451 u112 112)⟩,⟨⟨(R Z695 u16 16),Z6795,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1754,(R Z2757 u56 56),Z4984⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5244 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R Z7409 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 (R u8 Z2037 8) 39),Z3566⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z5492 u126 126),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1353,(R (R Z7706 u104 104) u116 116),Z1353,Z1353⟩,(R Z2266 u60 60),Z3868⟩,⟨⟨Z548,(R (R Z5776 u60 60) u124 124),Z548,Z548⟩,(R u29 Z1504 29),(R u113 Z2507 113),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩,⟨⟨(R Z774 u80 80),(R Z6856 u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1815,(R (R Z2994 u124 124) u126 126),(R (R Z5044 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5100 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R Z6984 u104 104),Z930,Z930⟩,Z1848,Z3320⟩,⟨⟨(R u8 Z159 8),(R Z5322 u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1148,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1148,Z1148⟩,Z2161,Z3672⟩,⟨⟨(R u1 Z414 1),(R (R Z5574 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1409,(R u109 Z2314 109),Z4194⟩,⟨⟨Z585,(R (R Z6294 u16 16) u80 80),Z585,Z585⟩,(R u127 (R u93 Z1592 93) 127),(R u113 Z2556 113),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5152 u112 112),Z35,Z35⟩,⟨Z979,(R (R Z7079 u16 16) u80 80),Z979,Z979⟩,Z1937,Z3413⟩,⟨⟨(R u1 Z195 1),(R (R Z5405 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R (R Z7470 u16 16) u80 80) u119 119),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,Z2204,Z3741⟩,⟨⟨Z495,(R (R Z5645 u112 112) u126 126),Z495,Z495⟩,Z1442,(R u45 Z2337 45),(R Z4326 u96 96)⟩,⟨⟨Z615,(R (R Z6779 u16 16) u80 80),Z615,Z615⟩,(R u113 (R u65 Z1704 65) 113),(R (R Z2650 u56 56) u60 60),(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5211 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R (R Z7297 u16 16) u80 80),Z1009,Z1009⟩,(R u39 Z1983 39),Z3491⟩,⟨⟨Z283,(R Z5457 u96 96),Z283,Z283⟩,⟨Z1330,Z7519,Z1330,Z1330⟩,Z2238,Z3800⟩,⟨⟨Z512,(R (R Z5720 u96 96) u112 112),Z512,Z512⟩,(R u93 Z1484 93),(R Z2456 u64 64),(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R Z720 u80 80),Z6803,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1760,(R u113 Z2921 113),(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5259 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u8 Z2048 8),Z3582⟩,⟨⟨Z343,(R (R Z5518 u60 60) u124 124),Z343,Z343⟩,⟨Z1357,Z7734,Z1357,Z1357⟩,Z2277,Z3876⟩,⟨⟨Z556,(R (R Z5799 u60 60) u124 124),Z556,Z556⟩,(R u29 Z1508 29),(R u113 Z2511 113),(R (R Z4578 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6871 u116 116),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1820,(R (R Z2998 u124 124) u126 126),Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5115,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z7050,Z934,Z934⟩,(R Z1866 u104 104),Z3335⟩,⟨⟨Z176,(R Z5347 u112 112),Z176,Z176⟩,⟨(R Z1171 u24 24),(R (R Z7454 u16 16) u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2177,Z3684⟩,⟨⟨Z459,(R (R Z5595 u60 60) u124 124),Z459,Z459⟩,Z1413,(R u109 Z2319 109),Z4219⟩,⟨⟨Z593,(R (R Z6313 u16 16) u80 80),Z593,Z593⟩,(R (R Z1627 u16 16) u24 24),Z2575,(R (R Z4703 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5162 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R (R Z7188 u16 16) u80 80),Z986,Z986⟩,Z1947,Z3452⟩,⟨⟨(R u65 Z232 65),(R Z5420 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2217,Z3760⟩,⟨⟨Z499,(R (R (R Z5660 u60 60) u96 96) u124 124),Z499,Z499⟩,(R (R Z1461 u96 96) u124 124),(R u109 Z2362 109),(R (R Z4360 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6784 u16 16) u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1733,(R (R Z2654 u56 56) u60 60),(R Z4955 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5220 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1020 88),(R (R Z7398 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u39 Z1990 39),Z3506⟩,⟨⟨Z293,(R (R Z5462 u96 96) u126 126),Z293,Z293⟩,⟨Z1344,(R Z7580 u104 104),Z1344,Z1344⟩,Z2242,Z3820⟩,⟨⟨Z539,(R (R (R Z5735 u60 60) u96 96) u124 124),Z539,Z539⟩,(R u93 Z1490 93),(R (R Z2460 u16 16) u64 64),(R Z4507 u126 126)⟩,⟨⟨(R Z745 u16 16),(R Z6813 u118 118),(R Z745 u16 16),(R Z745 u16 16)⟩,Z1765,Z2952,(R Z5016 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5266 u96 96) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1102,(R (R Z7421 u16 16) u80 80),Z1102,Z1102⟩,(R u109 Z2116 109),Z3613⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5529 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1362,(R Z7776 u116 116),Z1362,Z1362⟩,(R Z2292 u124 124),Z3881⟩,⟨⟨Z562,(R (R (R Z5814 u60 60) u124 124) u126 126),Z562,Z562⟩,(R u93 Z1532 93),(R u113 Z2518 113),(R Z4603 u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6917 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1824,(R u127 Z3037 127),(R Z5062 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5127 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R Z7071 u16 16) u80 80),Z954,Z954⟩,(R (R Z1870 u104 104) u116 116),Z3355⟩,⟨⟨Z183,(R (R Z5368 u96 96) u112 112),Z183,Z183⟩,⟨(R u88 Z1177 88),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2183,Z3716⟩,⟨⟨Z478,(R Z5612 u112 112),Z478,Z478⟩,Z1419,(R (R u109 Z2328 109) u125 125),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z600,(R (R Z6337 u16 16) u80 80),Z600,Z600⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u49 Z2586 49),Z4906⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5180 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R (R Z7194 u16 16) u80 80) u104 104),Z992,Z992⟩,Z1957,Z3458⟩,⟨⟨Z255,Z5436,Z255,Z255⟩,⟨Z1309,(R (R (R Z7484 u16 16) u80 80) u119 119),Z1309,Z1309⟩,Z2224,Z3764⟩,⟨⟨Z503,(R (R Z5677 u60 60) u124 124),Z503,Z503⟩,(R u29 Z1468 29),(R u45 Z2386 45),(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z6788 u16 16) u80 80) u118 118),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1750,(R (R (R Z2731 u118 118) u119 119) u125 125),(R Z4964 u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5232 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1027 88),(R (R Z7404 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u39 Z2002 39),Z3538⟩,⟨⟨(R Z297 u72 72),(R Z5476 u112 112),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1349,(R (R Z7618 u116 116) u118 118),Z1349,Z1349⟩,Z2249,Z3854⟩,⟨⟨Z544,(R (R (R Z5745 u96 96) u112 112) u126 126),Z544,Z544⟩,Z1500,(R u49 Z2497 49),(R Z4527 u96 96)⟩,⟨⟨Z767,Z6841,Z767,Z767⟩,Z1800,Z2965,(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5280 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R Z7437 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2145,Z3617⟩,⟨⟨(R u8 Z360 8),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1388,(R u45 Z2299 45),(R Z4104 u112 112)⟩,⟨⟨Z568,(R (R (R Z5854 u60 60) u112 112) u124 124),Z568,Z568⟩,(R u29 Z1554 29),(R u49 Z2524 49),(R Z4616 u126 126)⟩,⟨⟨Z907,(R (R Z6936 u16 16) u80 80),Z907,Z907⟩,Z1830,(R u127 Z3044 127),(R (R Z5070 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5086 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z926,(R (R Z6943 u16 16) u80 80),Z926,Z926⟩,Z1837,(R Z3182 u64 64)⟩,⟨⟨(R u8 Z147 8),(R (R (R Z5304 u60 60) u112 112) u124 124),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨(R u88 Z1133 88),(R (R Z7444 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2157,Z3639⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5556 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,Z1406,(R u45 Z2306 45),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z579,(R (R Z6110 u16 16) u80 80),Z579,Z579⟩,(R u29 Z1567 29),(R u49 Z2529 49),(R Z4667 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5143 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z967,(R (R (R Z7076 u16 16) u80 80) u116 116),Z967,Z967⟩,(R Z1920 u103 103),Z3397⟩,⟨⟨Z191,(R (R Z5387 u60 60) u124 124),Z191,Z191⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,Z2188,Z3735⟩,⟨⟨Z489,(R (R Z5635 u60 60) u124 124),Z489,Z489⟩,Z1430,(R u45 Z2333 45),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R Z612 u80 80),(R (R Z6716 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2616 113),Z4924⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5203 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R (R Z7200 u16 16) u80 80),Z1003,Z1003⟩,(R (R Z1974 u104 104) u118 118),Z3467⟩,⟨⟨Z267,Z5448,Z267,Z267⟩,⟨Z1323,(R Z7496 u118 118),Z1323,Z1323⟩,Z2235,Z3793⟩,⟨⟨Z508,(R (R Z5712 u96 96) u112 112),Z508,Z508⟩,(R u29 Z1476 29),(R u109 Z2421 109),(R Z4452 u112 112)⟩,⟨⟨Z714,Z6799,Z714,Z714⟩,Z1755,(R (R Z2809 u56 56) u63 63),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5245 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 (R u8 Z2039 8) 39),Z3572⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5496 u60 60) u124 124),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1354,(R Z7709 u104 104),Z1354,Z1354⟩,(R Z2267 u60 60),Z3873⟩,⟨⟨Z550,(R (R (R Z5780 u60 60) u112 112) u124 124),Z550,Z550⟩,(R u29 Z1505 29),(R u113 Z2508 113),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩,⟨⟨Z776,(R (R Z6859 u104 104) u119 119),Z776,Z776⟩,(R Z1817 u103 103),(R (R Z2995 u124 124) u126 126),(R Z5045 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5104 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z6989,Z931,Z931⟩,Z1853,Z3323⟩,⟨⟨(R u8 Z160 8),(R (R Z5324 u60 60) u124 124),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1161,(R (R Z7450 u16 16) u80 80),Z1161,Z1161⟩,Z2170,Z3675⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5578 u60 60) u112 112) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1410,(R u109 Z2315 109),Z4195⟩,⟨⟨(R Z588 u16 16),(R (R Z6305 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1593 93),(R u113 Z2557 113),(R (R (R Z4698 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5154 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,(R (R Z7080 u16 16) u80 80),Z983,Z983⟩,Z1940,Z3417⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5409 u60 60) u112 112) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z7471 u16 16) u80 80),Z1254,Z1254⟩,Z2210,Z3756⟩,⟨⟨Z496,(R (R (R Z5650 u60 60) u124 124) u126 126),Z496,Z496⟩,Z1447,(R u45 Z2338 45),(R Z4327 u96 96)⟩,⟨⟨(R Z616 u80 80),(R (R Z6780 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2651 u56 56),(R Z4935 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5213,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1016 88),(R (R Z7298 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u39 Z1984 39),Z3495⟩,⟨⟨Z290,(R Z5458 u96 96),Z290,Z290⟩,⟨Z1335,(R Z7546 u116 116),Z1335,Z1335⟩,Z2239,Z3811⟩,⟨⟨Z518,(R (R (R Z5722 u60 60) u96 96) u124 124),Z518,Z518⟩,(R u93 Z1485 93),(R Z2457 u16 16),(R Z4463 u126 126)⟩,⟨⟨(R Z721 u80 80),Z6807,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1761,(R u113 Z2933 113),(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5261 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2083,Z3589⟩,⟨⟨(R Z347 u72 72),(R Z5521 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1358,(R Z7735 u116 116),Z1358,Z1358⟩,Z2283,Z3877⟩,⟨⟨Z557,(R Z5800 u126 126),Z557,Z557⟩,(R u29 Z1509 29),(R u113 Z2513 113),(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6886 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1821,Z2999,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5122 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R Z7053 u16 16) u80 80),Z936,Z936⟩,(R (R Z1867 u104 104) u116 116),Z3337⟩,⟨⟨Z177,(R (R Z5349 u60 60) u124 124),Z177,Z177⟩,⟨(R Z1172 u24 24),(R (R (R Z7455 u16 16) u80 80) u116 116),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2178,Z3688⟩,⟨⟨Z471,(R (R Z5603 u96 96) u112 112),Z471,Z471⟩,Z1414,(R u109 Z2321 109),Z4231⟩,⟨⟨Z594,(R (R Z6321 u16 16) u80 80),Z594,Z594⟩,(R (R Z1628 u24 24) u64 64),(R u49 Z2576 49),(R (R (R Z4722 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5163 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R Z7191 u16 16) u80 80),Z988,Z988⟩,Z1948,Z3454⟩,⟨⟨(R u65 Z233 65),(R Z5426 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z7480 u16 16) u80 80) u118 118),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2218,Z3761⟩,⟨⟨Z500,(R (R Z5661 u96 96) u126 126),Z500,Z500⟩,(R (R Z1462 u96 96) u124 124),(R u109 Z2364 109),(R Z4363 u126 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1735,Z2681,Z4957⟩⟩,⟨⟨⟨Z87,(R Z5224 u96 96),Z87,Z87⟩,⟨(R u88 Z1021 88),(R (R Z7400 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u39 Z1996 39),Z3528⟩,⟨⟨(R Z294 u72 72),(R Z5468 u112 112),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1346,(R Z7582 u116 116),Z1346,Z1346⟩,Z2243,Z3823⟩,⟨⟨Z541,(R (R Z5736 u96 96) u126 126),Z541,Z541⟩,(R u93 Z1493 93),(R (R Z2461 u16 16) u64 64),(R Z4515 u96 96)⟩,⟨⟨(R Z746 u16 16),Z6815,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u39 Z1770 39),Z2953,(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5272 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1113,(R (R Z7434 u16 16) u80 80),Z1113,Z1113⟩,(R u109 Z2122 109),Z3614⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5533 u96 96),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R (R Z7797 u104 104) u116 116),Z1368,Z1368⟩,(R (R Z2293 u112 112) u124 124),Z4050⟩,⟨⟨Z564,(R (R Z5840 u60 60) u124 124),Z564,Z564⟩,(R u93 Z1534 93),(R u113 Z2519 113),(R (R Z4611 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6932 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1826,(R u127 Z3038 127),Z5063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5133 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,(R (R Z7072 u16 16) u80 80),Z957,Z957⟩,Z1871,Z3357⟩,⟨⟨Z187,(R (R (R Z5370 u60 60) u96 96) u124 124),Z187,Z187⟩,⟨(R u88 Z1179 88),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2184,Z3719⟩,⟨⟨Z480,Z5618,Z480,Z480⟩,Z1421,Z2329,(R Z4247 u126 126)⟩,⟨⟨Z601,(R (R Z6338 u16 16) u80 80),Z601,Z601⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u49 Z2587 49),Z4912⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5184 u60 60) u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z7195 u16 16) u80 80),Z993,Z993⟩,Z1968,Z3460⟩,⟨⟨(R u8 Z259 8),(R (R Z5440 u60 60) u124 124),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1310,(R (R Z7486 u16 16) u80 80),Z1310,Z1310⟩,Z2225,Z3767⟩,⟨⟨Z504,(R Z5678 u126 126),Z504,Z504⟩,(R u29 Z1472 29),(R u45 (R u39 Z2393 39) 45),(R Z4427 u96 96)⟩,⟨⟨Z671,(R (R Z6790 u16 16) u80 80),Z671,Z671⟩,Z1751,Z2743,(R Z4968 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5236 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,(R (R (R Z7405 u16 16) u80 80) u116 116),Z1029,Z1029⟩,(R u39 Z2032 39),Z3540⟩,⟨⟨(R Z299 u72 72),(R (R Z5478 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1350,(R Z7620 u116 116),Z1350,Z1350⟩,Z2253,Z3855⟩,⟨⟨Z545,(R (R (R (R Z5750 u60 60) u96 96) u124 124) u126 126),Z545,Z545⟩,(R u29 Z1501 29),(R u49 Z2502 49),(R Z4531 u96 96)⟩,⟨⟨(R Z771 u80 80),(R Z6842 u116 116),(R Z771 u80 80),(R Z771 u80 80)⟩,(R Z1812 u103 103),Z2982,(R Z5027 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5282 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1122 88),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2150,Z3618⟩,⟨⟨(R u8 Z366 8),(R (R Z5540 u96 96) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,Z1391,(R u45 Z2300 45),(R (R Z4110 u60 60) u124 124)⟩,⟨⟨Z569,(R (R (R Z5860 u60 60) u124 124) u126 126),Z569,Z569⟩,(R u29 Z1555 29),(R u49 Z2525 49),(R Z4655 u112 112)⟩,⟨⟨Z908,(R (R Z6937 u16 16) u80 80),Z908,Z908⟩,Z1832,(R Z3049 u124 124),(R Z5071 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5089,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,(R (R Z6944 u16 16) u80 80),Z927,Z927⟩,Z1838,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u8 Z148 8),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u88 Z1135 88),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2158,Z3642⟩,⟨⟨Z406,(R Z5557 u126 126),Z406,Z406⟩,Z1407,(R u45 Z2312 45),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z580,(R (R Z6173 u16 16) u80 80),Z580,Z580⟩,(R u93 Z1590 93),(R u49 Z2531 49),(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R (R Z7077 u16 16) u80 80) u118 118),Z969,Z969⟩,Z1924,Z3399⟩,⟨⟨(R Z192 u72 72),(R (R Z5400 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,Z2189,Z3737⟩,⟨⟨Z491,(R Z5636 u126 126),Z491,Z491⟩,(R Z1437 u60 60),(R u45 Z2335 45),Z4318⟩,⟨⟨(R Z613 u80 80),(R (R Z6733 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2617 113),(R Z4926 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5205 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z7294 u16 16) u80 80),Z1004,Z1004⟩,(R Z1975 u118 118),Z3488⟩,⟨⟨Z281,(R Z5449 u112 112),Z281,Z281⟩,⟨Z1327,Z7498,Z1327,Z1327⟩,Z2236,Z3794⟩,⟨⟨Z509,(R (R (R Z5714 u60 60) u96 96) u124 124),Z509,Z509⟩,(R u29 Z1477 29),(R u127 (R u109 Z2424 109) 127),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R Z718 u80 80),(R Z6800 u116 116),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1756,Z2893,(R Z4989 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5253 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),(R (R Z7413 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u8 Z2043 8),Z3575⟩,⟨⟨(R u39 Z320 39),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1355,Z7715,Z1355,Z1355⟩,Z2270,Z3874⟩,⟨⟨Z551,(R (R Z5781 u112 112) u126 126),Z551,Z551⟩,(R u29 Z1506 29),(R u113 Z2509 113),(R (R (R Z4544 u60 60) u96 96) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6863 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1818,(R Z2996 u124 124),(R (R (R Z5048 u60 60) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5110 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R (R Z7010 u104 104) u116 116),Z932,Z932⟩,Z1859,Z3325⟩,⟨⟨Z165,(R Z5325 u126 126),Z165,Z165⟩,⟨Z1167,(R (R Z7451 u16 16) u80 80),Z1167,Z1167⟩,Z2173,Z3677⟩,⟨⟨(R u65 Z446 65),(R (R Z5579 u112 112) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1411,(R u109 Z2317 109),Z4198⟩,⟨⟨(R Z590 u16 16),(R (R Z6306 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u127 (R u93 Z1594 93) 127),(R u113 Z2558 113),(R (R (R Z4699 u60 60) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5155 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z7142,Z984,Z984⟩,Z1943,Z3434⟩,⟨⟨(R u65 Z226 65),(R (R Z5410 u112 112) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2211,Z3758⟩,⟨⟨Z497,(R Z5656 u96 96),Z497,Z497⟩,Z1453,(R u45 Z2339 45),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z617 u80 80),(R (R Z6782 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1712,(R Z2652 u60 60),(R Z4947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5217 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1017,(R (R Z7304 u16 16) u80 80),Z1017,Z1017⟩,(R u39 Z1987 39),Z3498⟩,⟨⟨Z291,(R (R Z5459 u96 96) u112 112),Z291,Z291⟩,⟨Z1336,(R (R Z7552 u116 116) u118 118),Z1336,Z1336⟩,Z2240,Z3813⟩,⟨⟨Z519,(R (R Z5723 u96 96) u126 126),Z519,Z519⟩,(R u93 Z1486 93),(R (R Z2458 u16 16) u64 64),(R (R Z4503 u60 60) u124 124)⟩,⟨⟨Z722,Z6811,Z722,Z722⟩,Z1762,(R u113 Z2934 113),(R (R (R Z5009 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5263 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R (R (R Z7417 u16 16) u80 80) u116 116),Z1091,Z1091⟩,(R u45 Z2084 45),Z3591⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5526,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,(R Z7748 u116 116),Z1359,Z1359⟩,(R (R Z2289 u112 112) u124 124),Z3878⟩,⟨⟨Z559,(R (R Z5804 u60 60) u124 124),Z559,Z559⟩,(R u29 Z1510 29),(R u113 Z2514 113),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6902 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1822,(R (R Z3020 u60 60) u63 63),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5124 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z7068 u16 16) u80 80),Z941,Z941⟩,(R Z1868 u116 116),Z3339⟩,⟨⟨Z181,(R Z5358 u112 112),Z181,Z181⟩,⟨(R Z1173 u24 24),(R (R (R Z7456 u16 16) u80 80) u118 118),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2179,Z3708⟩,⟨⟨Z472,(R (R (R Z5605 u60 60) u96 96) u124 124),Z472,Z472⟩,Z1416,(R u109 Z2322 109),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z595,(R (R (R Z6326 u16 16) u80 80) u116 116),Z595,Z595⟩,(R (R Z1629 u16 16) u64 64),(R u49 Z2578 49),(R (R (R Z4723 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5175 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R Z7192 u16 16) u80 80),Z989,Z989⟩,Z1949,Z3455⟩,⟨⟨Z244,(R (R Z5428 u60 60) u124 124),Z244,Z244⟩,⟨Z1304,(R (R (R Z7481 u16 16) u80 80) u118 118),Z1304,Z1304⟩,Z2220,Z3762⟩,⟨⟨Z501,(R Z5667 u112 112),Z501,Z501⟩,(R (R Z1464 u96 96) u124 124),(R u45 Z2383 45),(R Z4378 u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1736,(R u49 Z2682 49),Z4960⟩⟩,⟨⟨⟨Z88,Z5229,Z88,Z88⟩,⟨Z1023,(R (R Z7401 u16 16) u80 80),Z1023,Z1023⟩,(R u39 Z1999 39),Z3531⟩,⟨⟨(R Z295 u72 72),(R (R Z5470 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1347,(R (R Z7606 u104 104) u116 116),Z1347,Z1347⟩,Z2246,Z3830⟩,⟨⟨Z542,(R (R (R Z5740 u60 60) u96 96) u124 124),Z542,Z542⟩,(R u93 Z1496 93),(R u49 Z2490 49),(R Z4518 u96 96)⟩,⟨⟨(R Z747 u16 16),(R Z6833 u116 116),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1789,Z2963,Z5022⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5274 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z7435 u16 16) u80 80),Z1114,Z1114⟩,Z2133,Z3615⟩,⟨⟨(R u8 Z354 8),(R Z5535 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1382,(R (R (R Z7804 u104 104) u116 116) u119 119),Z1382,Z1382⟩,(R (R Z2294 u112 112) u124 124),Z4062⟩,⟨⟨Z565,(R (R (R Z5844 u60 60) u112 112) u124 124),Z565,Z565⟩,(R (R Z1552 u96 96) u126 126),(R u113 Z2521 113),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨Z894,(R (R Z6933 u16 16) u80 80),Z894,Z894⟩,Z1827,(R u127 Z3042 127),Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5135 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z7073 u16 16) u80 80),Z958,Z958⟩,(R u45 (R u39 Z1873 39) 45),Z3359⟩,⟨⟨(R Z188 u72 72),Z5373,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1180 88),(R (R (R (R Z7463 u16 16) u80 80) u104 104) u118 118),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2185,Z3725⟩,⟨⟨Z483,(R Z5620 u112 112),Z483,Z483⟩,Z1424,(R u45 Z2330 45),Z4254⟩,⟨⟨Z605,(R (R Z6341 u16 16) u80 80),Z605,Z605⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2588 49),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z997,(R (R (R Z7196 u16 16) u80 80) u116 116),Z997,Z997⟩,(R (R Z1971 u104 104) u118 118),Z3462⟩,⟨⟨(R u8 Z261 8),(R Z5441 u126 126),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1311,Z7490,Z1311,Z1311⟩,Z2229,Z3771⟩,⟨⟨Z505,(R (R Z5690 u60 60) u124 124),Z505,Z505⟩,(R u29 Z1473 29),(R u45 Z2395 45),Z4434⟩,⟨⟨(R Z693 u16 16),(R (R Z6791 u16 16) u80 80),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1752,Z2752,(R Z4974 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5238,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1032 88),(R (R (R Z7407 u16 16) u80 80) u119 119),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u39 (R u8 Z2034 8) 39),Z3542⟩,⟨⟨Z300,(R Z5479 u126 126),Z300,Z300⟩,⟨Z1351,Z7694,Z1351,Z1351⟩,Z2255,Z3861⟩,⟨⟨Z546,(R (R Z5758 u60 60) u124 124),Z546,Z546⟩,(R u29 Z1502 29),(R u49 Z2505 49),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R Z772 u80 80),(R Z6848 u104 104),(R Z772 u80 80),(R Z772 u80 80)⟩,(R Z1813 u103 103),Z2992,(R (R Z5039 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5295 u60 60) u124 124),Z139,Z139⟩,⟨(R u88 Z1124 88),(R (R (R Z7440 u16 16) u80 80) u119 119),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z2151,Z3619⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z5546 u112 112),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,Z1395,(R u45 Z2301 45),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z573,(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),Z573,Z573⟩,(R u29 Z1556 29),(R u49 Z2526 49),(R (R Z4662 u60 60) u124 124)⟩,⟨⟨Z920,(R (R (R Z6938 u16 16) u80 80) u104 104),Z920,Z920⟩,Z1833,(R u45 (R u29 Z3115 29) 45),Z5078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19506 ok19506)
