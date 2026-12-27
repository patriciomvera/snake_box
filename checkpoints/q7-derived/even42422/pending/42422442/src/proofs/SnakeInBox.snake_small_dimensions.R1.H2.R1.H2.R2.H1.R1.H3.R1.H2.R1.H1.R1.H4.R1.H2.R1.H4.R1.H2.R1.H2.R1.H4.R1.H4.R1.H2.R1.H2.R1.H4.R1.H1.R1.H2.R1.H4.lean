import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s42998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956300021) (lf 1130537662727225452) (lf 57349)) (node (lf 15906218155) (lf 3457393) (lf 15906218155) (lf 15906218155)) (node (lf 125907840311429) (lf 105563585773596) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925283) (lf 8855401024664405458996) (lf 1925283) (lf 1925283))) (node (node (lf 111062084173963) (lf 9408965512754617893054) (lf 140748628738060) (lf 111062084173963)) (node (lf 31339638464533) (lf 13691543628) (lf 31339638464533) (lf 31339638464533)) (node (lf 59928820162573) (lf 123157382692916) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205353373736) (lf 137998641561608) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1286299) (lf 3162391) (lf 828753596270444582) (lf 1286299)) (node (lf 35737953542185) (lf 1135014319085289502) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 7896026204447548293148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856929839) (lf 738675561106538518) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 88859811084653856798556166) (lf 3260741) (lf 1153055660864077932) (lf 88859811084653856798556166)) (node (lf 16980091061) (lf 918839888039215168) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 9298023796645367906344) (lf 8389369933) (lf 8389369933)) (node (lf 16980549875) (lf 140749836845083) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1138823) (lf 141303956185305) (lf 17179967496) (lf 1138823)) (node (lf 11745452199) (lf 3449251) (lf 11745452199) (lf 11745452199)) (node (lf 8486466154191170060422) (lf 112160789856286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 9150548930943806783542) (lf 16443580645) (lf 16443580645))) (node (node (lf 1215988393071165446) (lf 141304224555201) (lf 1108015258624950286) (lf 1215988393071165446)) (node (lf 103915996881045) (lf 16644595832) (lf 103915996881045) (lf 103915996881045)) (node (lf 130856783528134) (lf 117660629778496) (lf 130856783528134) (lf 130856783528134)) (node (lf 9150666052579047833768) (lf 138003205521416) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 999903581552459926) (lf 3178789) (lf 1153056755678101542) (lf 999903581552459926)) (node (lf 864792845495992488) (lf 1144006675268616232) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1777753) (lf 9298077833243826683932) (lf 1777753) (lf 1777753)) (node (lf 16040943791) (lf 828752501791981604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1384489) (lf 3457357) (lf 1384489) (lf 1384489)) (node (lf 12953575607) (lf 1135017065582231619) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 8264925065921484406828) (lf 8523604055) (lf 8523604055)) (node (lf 66528440377399) (lf 1130538759554515012) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 2483200005) (lf 2089211) (lf 972868784883023880) (lf 2483200005)) (node (lf 1974447) (lf 3506559) (lf 1974447) (lf 1974447)) (node (lf 48933166948361) (lf 131952670539816) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 9298167925027583557696) (lf 7449927719) (lf 7449927719))) (node (node (lf 1243022085866012676) (lf 3285391) (lf 9076861016248450646038) (lf 1243022085866012676)) (node (lf 65424633258007) (lf 878297595318222876) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990867) (lf 136353133035596) (lf 1990867) (lf 1990867)) (node (lf 62129722662989) (lf 138001057775628) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1351843) (lf 3391789) (lf 972885277557784644) (lf 1351843)) (node (lf 94905178124558540946620442) (lf 1144008874291871788) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16711950553) (lf 8855211861385427648542) (lf 16711950553) (lf 16711950553)) (node (lf 16175194349) (lf 140748495478820) (lf 16175194349) (lf 16175194349))) (node (node (lf 128104447402149) (lf 3490139) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223028280) (lf 1144026468625399884) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 9298167914032467279916) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775440087) (lf 140754334302278) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 2617434119) (lf 9445872513899808129212) (lf 1044943972181000200) (lf 2617434119)) (node (lf 3691405331) (lf 11677491246) (lf 3691405331) (lf 3691405331)) (node (lf 127557845983428) (lf 98967723868206) (lf 127557845983428) (lf 127557845983428)) (node (lf 1908841) (lf 9150593979034708475980) (lf 1908841) (lf 1908841))) (node (node (lf 10256632915856606773254) (lf 3293449) (lf 972867685371740196) (lf 10256632915856606773254)) (node (lf 135801968418967) (lf 783715955963707422) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269854691524) (lf 139654620758136) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057823949) (lf 698140415546802196) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99517413499013) (lf 3309881) (lf 1153056757825585222) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 1116991674574110772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 8264916056523206393896) (lf 2056413) (lf 2056413)) (node (lf 9224480056519836713138) (lf 140748629696550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745468587) (lf 3178857) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 1117024657037197379) (lf 1614019) (lf 1614019)) (node (lf 843811) (lf 8265105211006091182126) (lf 843811) (lf 843811)) (node (lf 2039929) (lf 1071975468972752984) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 548869) (lf 141303956300009) (lf 1130538762238869612) (lf 548869)) (node (lf 15906349229) (lf 3195253) (lf 15906349229) (lf 15906349229)) (node (lf 12027736550504451858498) (lf 123155772080156) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 9372026952319524274228) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888517) (lf 141304359002305) (lf 17180524556) (lf 24740957888517)) (node (lf 93089501971846011145191444) (lf 14362632278) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114947084) (lf 139650057355316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 137999715434504) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1286173) (lf 3293463) (lf 1153029267886997542) (lf 1286173)) (node (lf 11511056563710617616424) (lf 783718705078321192) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119311441649815) (lf 8265006121918684200988) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826438324271) (lf 1130511268676403222) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96218610196615) (lf 3211591) (lf 96218610196615) (lf 96218610196615)) (node (lf 9298023808193998979228) (lf 1008911880586788928) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305037) (lf 9150485872852442087464) (lf 15101305037) (lf 15101305037)) (node (lf 16980582645) (lf 1130512371275055172) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204363) (lf 9445854497302812360920) (lf 891795194289242120) (lf 1204363)) (node (lf 16040583343) (lf 3375485) (lf 16040583343) (lf 16040583343)) (node (lf 57729259987013) (lf 136350046027806) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 9150666024534118629430) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 9482770506747171700960) (lf 1153022669609173012) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 16913031292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15973728454) (lf 138551351017536) (lf 15973728454) (lf 15973728454)) (node (lf 109412288176133265261412394) (lf 138004547862536) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1581215) (lf 3309861) (lf 140749837041720) (lf 1581215)) (node (lf 1116998273120780456) (lf 864785697394393132) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769417) (lf 9150548916650155622428) (lf 66526963769417) (lf 66526963769417)) (node (lf 9372026984762366017710) (lf 1130512369127571492) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31338833174537) (lf 3359063) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 963882476215304259) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 8264961094718503436332) (lf 1843423) (lf 1843423)) (node (lf 69826975260759) (lf 108862053679174) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074183301) (lf 14020088513050675347516) (lf 101160438923272) (lf 11074183301)) (node (lf 1581229) (lf 10469531676) (lf 1581229) (lf 1581229)) (node (lf 57729796874249) (lf 95669054717996) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563847118569510) (lf 8855355999663247949896) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 12147925139) (lf 3350935) (lf 8560036937906308562980) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 918823944650850332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449555) (lf 131955757547606) (lf 16443449555) (lf 16443449555)) (node (lf 62129722466349) (lf 129752774836236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1351717) (lf 3408175) (lf 8560262135479863541828) (lf 1351717)) (node (lf 1548443) (lf 918829992434565166) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 8264925058224903012382) (lf 778333) (lf 778333)) (node (lf 141303419347177) (lf 1130511269750145062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416524453) (lf 3408225) (lf 12416524453) (lf 12416524453)) (node (lf 17248559295) (lf 1080981565829988419) (lf 17248559295) (lf 17248559295)) (node (lf 15101321433) (lf 9372080991117006307372) (lf 15101321433) (lf 15101321433)) (node (lf 140204310421687) (lf 138004279394384) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13355901063) (lf 14093884496544902529086) (lf 17180524552) (lf 13355901063)) (node (lf 16308936883) (lf 12214255651) (lf 16308936883) (lf 16308936883)) (node (lf 1679563) (lf 112161863598126) (lf 1679563) (lf 1679563)) (node (lf 62129454227529) (lf 9298240000213807661152) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118208171532435) (lf 3244301) (lf 1098968476817162276) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 819741998096760862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269451923604) (lf 8855148809891132719132) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507057627309) (lf 1130494775867523092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6641602578041397330052) (lf 3522875) (lf 1108015258624950352) (lf 6641602578041397330052)) (node (lf 4362575901) (lf 918834390481076278) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 7379508369780556333096) (lf 2056415) (lf 2056415)) (node (lf 68727597867061) (lf 138001057972280) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15772016811) (lf 3309929) (lf 15772016811) (lf 15772016811)) (node (lf 1613893) (lf 1144046255204073539) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 9371954891426951331886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528440295513) (lf 140751984877656) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 286739) (lf 136905775456441) (lf 1130537662861443182) (lf 286739)) (node (lf 61026049810471) (lf 3342709) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430052551) (lf 139648446742556) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 9298023804341949300790) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887652997285959254020) (lf 141304358904033) (lf 90165322481678) (lf 9887652997285959254020)) (node (lf 101716973740181) (lf 15033720928) (lf 101716973740181) (lf 101716973740181)) (node (lf 1062970472097464516) (lf 117659958689846) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 128108474212521) (lf 138001057775624) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 85837127663780156267462668) (lf 3473693) (lf 140748629082150) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 900812295390167080) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 7896107269240841109532) (lf 135804653068487) (lf 135804653068487)) (node (lf 140203907735787) (lf 1062934734277804054) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100617059360903) (lf 3342663) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 1144019869408149568) (lf 4362592287) (lf 4362592287)) (node (lf 1810589) (lf 8265060171711282511912) (lf 1810589) (lf 1810589)) (node (lf 16712114357) (lf 972885282054144068) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1089541) (lf 9445854497302006923448) (lf 90165322481672) (lf 1089541)) (node (lf 12953444525) (lf 3473789) (lf 12953444525) (lf 12953444525)) (node (lf 44535120453641) (lf 95668786282536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 8855337980866691924032) (lf 15369543845) (lf 15369543845))) (node (node (lf 5570224147) (lf 9482770504547611443392) (lf 738672807629848598) (lf 5570224147)) (node (lf 9002857885867424645268) (lf 17047249022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 123158724870216) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 138005084798984) (lf 16040943819) (lf 16040943819))) (node (node (lf 15101075613) (lf 3227943) (lf 1153051259327840312) (lf 15101075613)) (node (lf 499755) (lf 1008900880973791267) (lf 499755) (lf 499755)) (node (lf 1549304248956297288) (lf 9150593952646429409308) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 62129856913489) (lf 1044925283906158628) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 57728185999397) (lf 3539287) (lf 57728185999397) (lf 57728185999397)) (node (lf 17114325167) (lf 1080976068271767619) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 9298023798844391161900) (lf 14967038111) (lf 14967038111)) (node (lf 113039213253971786519593014) (lf 1130522267014070342) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 1105927) (lf 141304224719085) (lf 891820483057057800) (lf 1105927)) (node (lf 16174817449) (lf 11274616867) (lf 16174817449) (lf 16174817449)) (node (lf 119310502125765) (lf 109962706092076) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 9150666034429723279432) (lf 15638257831) (lf 15638257831))) (node (node (lf 12147925125) (lf 3482023) (lf 8560118002699601379364) (lf 12147925125)) (node (lf 101717107957927) (lf 1008895937198424092) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443482329) (lf 131956428636256) (lf 16443482329) (lf 16443482329)) (node (lf 110016824868412175078228012) (lf 137999849668622) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 55528894341157) (lf 3359031) (lf 9076861041537218084932) (lf 55528894341157)) (node (lf 1564827) (lf 819754099167117364) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 9371765731446508404766) (lf 778315) (lf 778315)) (node (lf 1153054011731837160) (lf 1044926383417786406) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1044936279962468516) (lf 3514795) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1581241) (lf 1144031964036055126) (lf 1581241) (lf 1581241)) (node (lf 17248821465) (lf 8264961095818015064110) (lf 17248821465) (lf 17248821465)) (node (lf 140204310192311) (lf 138005084799056) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1188989884648439812) (lf 141304358953199) (lf 1108015258624950280) (lf 1188989884648439812)) (node (lf 8929043885775664726162) (lf 12886237248) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663115) (lf 136351119769646) (lf 1663115) (lf 1663115)) (node (lf 66528037642281) (lf 138004682096667) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 118209782145159) (lf 3244303) (lf 1153040262869221412) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 900806791725080606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587159) (lf 7527046286976412385308) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104127393965) (lf 137998642053140) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 8412526040113556504708) (lf 3440961) (lf 1153049062452035672) (lf 8412526040113556504708)) (node (lf 8389107765) (lf 963877534855512118) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 7527091329569755938856) (lf 1728667) (lf 1728667)) (node (lf 112434676557187077582389300) (lf 1062950677531951160) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 59926403964941) (lf 3244397) (lf 59926403964941) (lf 59926403964941)) (node (lf 11953940559313576148996) (lf 1144052852273938499) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 9150404814656219037748) (lf 1876163) (lf 1876163)) (node (lf 66528306077753) (lf 1130534363923857512) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1138821) (lf 141303956283577) (lf 1130538762775740532) (lf 1138821)) (node (lf 11142328850567594852390) (lf 3277175) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 118210990497927) (lf 98966650126366) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 9298059833138968330294) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797121271134789636) (lf 141304224751841) (lf 140750642249742) (lf 9887797121271134789636)) (node (lf 134702859493557) (lf 16107462768) (lf 134702859493557) (lf 134702859493557)) (node (lf 1062970472097464516) (lf 138550679928886) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9150666052579048063176) (lf 108862053597192) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10551816850382935736334) (lf 3408159) (lf 9076861025044543668262) (lf 10551816850382935736334)) (node (lf 136901614297257) (lf 1008898686447255592) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798002144061571222) (lf 9371846795140289593372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114734831) (lf 1130538756467507222) (lf 17114734831) (lf 17114734831))) (node (node (lf 8486322024707362447522) (lf 3244363) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341879) (lf 1008916278633300040) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 8265105207707556298792) (lf 1826911) (lf 1826911)) (node (lf 16443547829) (lf 1130533261996294212) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 1040507) (lf 140748494503944) (lf 4630585349)) (node (lf 1433769) (lf 3383707) (lf 1433769) (lf 1433769)) (node (lf 48933703852101) (lf 109962437656616) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 8265060184905422045248) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3195139) (lf 1153022669743390742) (lf 1220629)) (node (lf 65424767508519) (lf 756694358065217564) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513271052884082760) (lf 139651399532616) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 68727060930667) (lf 17181925384) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 303139) (lf 3424553) (lf 891820483728162884) (lf 303139)) (node (lf 516139) (lf 1116987276527599660) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 9298275991627431346204) (lf 123709622509769) (lf 123709622509769)) (node (lf 1657386792662138960) (lf 1071946881670430756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10920940896786378440712) (lf 3342681) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1441187619047702584) (lf 1135019264605519939) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 8265105209906579554348) (lf 1843297) (lf 1843297)) (node (lf 136905775538359) (lf 1130534361642156102) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4764803079) (lf 139104664527069) (lf 1098986069003108360) (lf 4764803079)) (node (lf 1466419) (lf 11544059948) (lf 1466419) (lf 1466419)) (node (lf 1044953874296258756) (lf 131952938975276) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781959) (lf 9372081006510169096264) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830836371475) (lf 3178761) (lf 882795692287361060) (lf 47830836371475)) (node (lf 101717107859607) (lf 1144003926019784732) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482309) (lf 136355548954736) (lf 16443482309) (lf 16443482309)) (node (lf 139104127639757) (lf 138004279394318) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99517413531813) (lf 3522871) (lf 1044943972181082182) (lf 99517413531813)) (node (lf 2056371) (lf 900818892459933748) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 8855446048566051340318) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443662547) (lf 1071947981182058534) (lf 16443662547) (lf 16443662547))) (node (node (lf 7181017131) (lf 3228003) (lf 7181017131) (lf 7181017131)) (node (lf 565315) (lf 1117015863829921888) (lf 565315) (lf 565315)) (node (lf 827459) (lf 9298059828740921819182) (lf 827459) (lf 827459)) (node (lf 9372063017957968232630) (lf 17181925456) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1188989886728839172) (lf 9445881521099734106334) (lf 140753998102536) (lf 1188989886728839172)) (node (lf 64325255864371) (lf 13423108168) (lf 64325255864371) (lf 64325255864371)) (node (lf 59928551710733) (lf 105565196386356) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820840) (lf 16844423176) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 963870385950048390) (lf 3195157) (lf 1153052357497307172) (lf 963870385950048390)) (node (lf 66524279136309) (lf 963857187447791646) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003799) (lf 9297933718055750565916) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298240007368015970476) (lf 1130534358286712852) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 30239724199943) (lf 3547567) (lf 1153056759033544792) (lf 30239724199943)) (node (lf 12953559221) (lf 1116992774085738550) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 9150404808059149271080) (lf 1810525) (lf 1810525)) (node (lf 13724936103172250566708) (lf 1098979474550980664) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11068532857727317475340) (lf 3285391) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15369576645) (lf 94568469331996) (lf 15369576645) (lf 15369576645)) (node (lf 1892547) (lf 9150485879449511854132) (lf 1892547) (lf 1892547)) (node (lf 13872496543863466164280) (lf 140754334580840) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 90117) (lf 136905775554793) (lf 1108015258624950299) (lf 90117)) (node (lf 130303739125925) (lf 3482023) (lf 130303739125925) (lf 130303739125925)) (node (lf 15369543813) (lf 109961632350236) (lf 15369543813) (lf 15369543813)) (node (lf 1990851) (lf 9150593965840568942644) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 141304359002361) (lf 1062950674377408524) (lf 24740957888523)) (node (lf 64325255864357) (lf 13690830915) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928551661581) (lf 131953475846196) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803303) (lf 85222217662472) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302683) (lf 3211543) (lf 8560118003799113007142) (lf 1302683)) (node (lf 66524816023605) (lf 1144003926154002462) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748167) (lf 8264961085922410414108) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826572574823) (lf 1130494776001740822) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88859811120682653817520134) (lf 3293509) (lf 1153056760375722092) (lf 88859811120682653817520134)) (node (lf 12684992669) (lf 918839882200670272) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 9371810772940340330536) (lf 6241755165) (lf 6241755165)) (node (lf 139104664576181) (lf 140749837656120) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1204359) (lf 141303956185273) (lf 17179983880) (lf 1204359)) (node (lf 16040452267) (lf 3539321) (lf 16040452267) (lf 16040452267)) (node (lf 1646665) (lf 117658348077086) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 9298122883533751631926) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215997189164187654) (lf 141303956250849) (lf 140753326931982) (lf 1215997189164187654)) (node (lf 134702859460773) (lf 16912449571) (lf 134702859460773) (lf 134702859460773)) (node (lf 14899822790) (lf 123158187999296) (lf 14899822790) (lf 14899822790)) (node (lf 9150666052578913616040) (lf 127553751547912) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1302685) (lf 3195173) (lf 1153029269094957112) (lf 1302685)) (node (lf 9150449853405433594024) (lf 783720904101576748) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 53332287348809) (lf 9371864809538799108124) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114718439) (lf 1130504672546062372) (lf 17114718439) (lf 17114718439))) (node (node (lf 31338833174565) (lf 3490125) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575599) (lf 1135017070347386952) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 8264952087519248678956) (lf 6376054815) (lf 6376054815)) (node (lf 69827109511255) (lf 140750642962500) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4630683653) (lf 2056435) (lf 1044926379994693640) (lf 4630683653)) (node (lf 12953428137) (lf 3539327) (lf 12953428137) (lf 12953428137)) (node (lf 57729259970569) (lf 136350717116456) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 9371954901322555981888) (lf 7986798663) (lf 7986798663))) (node (node (lf 1243022086335799300) (lf 3293443) (lf 6789149506826970382372) (lf 1243022086335799300)) (node (lf 65425170161703) (lf 864780749122306076) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 138552156323916) (lf 1728659) (lf 1728659)) (node (lf 62129722662957) (lf 138001863180300) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1368227) (lf 3457325) (lf 1044942872669454404) (lf 1368227)) (node (lf 1564861) (lf 819750800632234030) (lf 1564861) (lf 1564861)) (node (lf 16711885001) (lf 9297933719155262193694) (lf 16711885001) (lf 16711885001)) (node (lf 141303419363561) (lf 140754334023716) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416524455) (lf 3539291) (lf 12416524455) (lf 12416524455)) (node (lf 175926223011896) (lf 1008923975214694486) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 9371954890327439704108) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440055) (lf 118757658394704) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 4764917767) (lf 9335178535360133824700) (lf 140750776483848) (lf 4764917767)) (node (lf 7717969971) (lf 12080021539) (lf 7717969971) (lf 7717969971)) (node (lf 1663051) (lf 100067235512366) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 9298167931624653324364) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10256777031044682629126) (lf 3326217) (lf 1044925280483409956) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 783713201077731358) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679371776148) (lf 139654889193596) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507057823917) (lf 1130485979774369812) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 125906229502117) (lf 3359035) (lf 1044953867785797712) (lf 125906229502117)) (node (lf 1548349) (lf 864791194952532022) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 8855211866882985787432) (lf 1810587) (lf 1810587)) (node (lf 2007157) (lf 140754334040102) (lf 2007157) (lf 2007157))) (node (node (lf 11611234443) (lf 3211625) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 1117024662070427760) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 8855446057362144362542) (lf 942187) (lf 942187)) (node (lf 66528440393833) (lf 1130534362850115672) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 155655) (lf 141303956299993) (lf 140753327317100) (lf 155655)) (node (lf 1062952877763674276) (lf 3228021) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12027664485213765386246) (lf 131951865233436) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 7527136373262611120182) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932933) (lf 141304358969585) (lf 140751984590860) (lf 42333143932933)) (node (lf 93091568025198314593337380) (lf 14362001475) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827939107644646129676) (lf 105565330604086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803301) (lf 91269867290632) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 33537050976269) (lf 3326231) (lf 1153030367398641702) (lf 33537050976269)) (node (lf 11511308765289750364200) (lf 810740302842593320) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804250415255) (lf 9298023790048298139676) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438291503) (lf 1130512368188047382) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100616656707719) (lf 3227975) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 1080969474624847936) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9298059825442386935848) (lf 16980386013) (lf 16980386013)) (node (lf 139104933028021) (lf 107762542051396) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1335435) (lf 9445854497302812360888) (lf 140747554865160) (lf 1335435)) (node (lf 131403384971431) (lf 3391869) (lf 131403384971431) (lf 131403384971431)) (node (lf 40136939708425) (lf 138549069316126) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 9372026953419035902006) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422724115) (lf 9482770506747171700928) (lf 1153049057888632852) (lf 3422724115)) (node (lf 9002857885867424759956) (lf 17046683683) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130856783528134) (lf 139650862661696) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040960235) (lf 130852286480392) (lf 16040960235) (lf 16040960235))) (node (node (lf 1843359) (lf 3326245) (lf 1153040264211398712) (lf 1843359)) (node (lf 1116998273120764072) (lf 900814494413422636) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1549291054346977352) (lf 9298122869240100470812) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1974385) (lf 90170356006948) (lf 1974385) (lf 1974385))) (node (node (lf 57728185999399) (lf 3408215) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 1008918477656555596) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 9150404810258172526636) (lf 17114603743) (lf 17114603743)) (node (lf 69826975260727) (lf 108859906195526) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221666949) (lf 14020088513050675216444) (lf 1044936275599491080) (lf 13221666949)) (node (lf 16174817453) (lf 10940039198) (lf 16174817453) (lf 16174817453)) (node (lf 57730333745161) (lf 98967589650476) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 9371864833728054919240) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3375365) (lf 8707610890496253411364) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 918820090991370268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443400389) (lf 136353804124246) (lf 16443400389) (lf 16443400389)) (node (lf 68726792429613) (lf 138004547862540) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 29140078370853) (lf 3457327) (lf 1153040265016705092) (lf 29140078370853)) (node (lf 2056381) (lf 1008901984982138926) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 9371729702649489375262) (lf 761939) (lf 761939)) (node (lf 16175177961) (lf 1130512369261789222) (lf 16175177961) (lf 16175177961))) (node (node (lf 15637749925) (lf 3440993) (lf 15637749925) (lf 15637749925)) (node (lf 12953559225) (lf 1117010366271782998) (lf 12953559225) (lf 12953559225)) (node (lf 17248821471) (lf 7084369475098456277038) (lf 17248821471) (lf 17248821471)) (node (lf 135805995245751) (lf 129752774836304) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13356032135) (lf 14093884496544902398014) (lf 1044953867785797640) (lf 13356032135)) (node (lf 12282388627) (lf 12215148598) (lf 12282388627) (lf 12282388627)) (node (lf 15772262603) (lf 117659421818926) (lf 15772262603) (lf 15772262603)) (node (lf 66527500738633) (lf 9372026976508780085344) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 100615985488007) (lf 3326221) (lf 1107975676206120996) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 864780749256523806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854576788) (lf 9297870667660967264284) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104127590605) (lf 828747553519894548) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8412526040113757855906) (lf 3350935) (lf 140753326932048) (lf 8412526040113757855906)) (node (lf 8389140541) (lf 918834384642531382) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 8264952085320225423400) (lf 1826971) (lf 1826971)) (node (lf 66528306044981) (lf 1130522266074546232) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 8633859947400709554314) (lf 3342697) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940561512800755778) (lf 1144046259834699888) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892581) (lf 7379517383576880857140) (lf 1892581) (lf 1892581)) (node (lf 66528440295481) (lf 140754334449752) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 548883) (lf 136905775325369) (lf 1108016360619688046) (lf 548883)) (node (lf 61026049810447) (lf 3162487) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503794375) (lf 92369580261406) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 7896107283534492270646) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797112474035109892) (lf 141304358904001) (lf 140748494503950) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 15033172035) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960038027460) (lf 123157516910646) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905372803273) (lf 107762541953032) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12684861589) (lf 3490077) (lf 8560262118987189125158) (lf 12684861589)) (node (lf 101717107974313) (lf 900827139132686376) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 8265042150715703230492) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194347) (lf 1130533258909286422) (lf 16175194347) (lf 16175194347))) (node (node (lf 127005875364007) (lf 3424585) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 1144021520621748288) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 8855355982071061905448) (lf 16980353229) (lf 16980353229)) (node (lf 16980549861) (lf 1130522266879852612) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 872488965) (lf 9445854496202495295672) (lf 972867685371379720) (lf 872488965)) (node (lf 1433773) (lf 3506557) (lf 1433773) (lf 1433773)) (node (lf 57730333745223) (lf 98967321215016) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 9298059838636526469184) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 9482761497348356702400) (lf 6789149499130388987926) (lf 10134659219)) (node (lf 1499191) (lf 734173611149213724) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 135250333057032) (lf 16040943787) (lf 16040943787))) (node (node (lf 1843393) (lf 3260711) (lf 1153052358839484472) (lf 1843393)) (node (lf 499739) (lf 1008900885470511148) (lf 499739) (lf 499739)) (node (lf 15101272279) (lf 9298167905236374257692) (lf 15101272279) (lf 15101272279)) (node (lf 62129722695761) (lf 1130531060825522212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 57727112224777) (lf 3178841) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325151) (lf 1117004868713644108) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 7527172396562072010796) (lf 2089183) (lf 2089183)) (node (lf 113038991888536552793096246) (lf 1130531063107223622) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1006706695) (lf 141304224719037) (lf 107757508788232) (lf 1006706695)) (node (lf 1974441) (lf 11275624488) (lf 1974441) (lf 1974441)) (node (lf 128106595147973) (lf 112161729380396) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9372026963314640552008) (lf 16577847527) (lf 16577847527))) (node (node (lf 810733704834072708) (lf 3514795) (lf 8707691955289546227748) (lf 810733704834072708)) (node (lf 101717107957911) (lf 1080953531236483100) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443449541) (lf 136354475212896) (lf 16443449541) (lf 16443449541)) (node (lf 139104396091627) (lf 101165472088078) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 88255274378863047984037892) (lf 3408183) (lf 1153051260133146692) (lf 88255274378863047984037892)) (node (lf 2056383) (lf 819754092724666420) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 8265006123018195828766) (lf 1007711) (lf 1007711)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395))) (node (node (lf 1400875) (lf 3539297) (lf 1400875) (lf 1400875)) (node (lf 17248559289) (lf 1144031961552699459) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942040) (lf 9371765740242601426990) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 135805189939383) (lf 138005219033168) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9740205152082650513412) (lf 141304358953151) (lf 140753326931976) (lf 9740205152082650513412)) (node (lf 1482805) (lf 12885450816) (lf 1482805) (lf 1482805)) (node (lf 1679437) (lf 138550143057966) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 138005084799003) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 819742003734659206) (lf 3260687) (lf 1153049058962374692) (lf 819742003734659206)) (node (lf 1515577) (lf 918823944785068062) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 7895981168451274506268) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298240007368016167116) (lf 1130531059751780372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1368103) (lf 3473729) (lf 9076861052532334362712) (lf 1368103)) (node (lf 4094009373) (lf 1008906383028650038) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 7896026211044618059816) (lf 2056395) (lf 2056395)) (node (lf 13724936103172250681396) (lf 1130533261190987832) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 59926403915789) (lf 3162479) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940561512599404548) (lf 1144052856904466556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 8265006135112823734324) (lf 1876131) (lf 1876131)) (node (lf 66528305946681) (lf 1130537662458789992) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1204357) (lf 136905641238745) (lf 140754334679156) (lf 1204357)) (node (lf 11142328842320922066958) (lf 3309943) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15503909063) (lf 100066161770526) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 9371846809433940754486) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750411) (lf 141304224751809) (lf 127550328799246) (lf 25840603750411)) (node (lf 101716973625493) (lf 16107044931) (lf 101716973625493) (lf 101716973625493)) (node (lf 129757137707204) (lf 139650191573046) (lf 129757137707204) (lf 129757137707204)) (node (lf 9150666052579048063144) (lf 138001997414408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10551960982613777399830) (lf 3440927) (lf 1153051258119880742) (lf 10551960982613777399830)) (node (lf 136902151184565) (lf 1080956280485314600) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076770979996205891734) (lf 7896125283639350624284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140203907735727) (lf 140754333909014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8486285992611741450374) (lf 3342667) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228243487) (lf 1080973872671359048) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 9371909852132142661672) (lf 6510338135) (lf 6510338135)) (node (lf 9298276040563618513076) (lf 1071964473856475204) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1409392645) (lf 1007731) (lf 828753594659684360) (lf 1409392645)) (node (lf 16174669993) (lf 3408255) (lf 16174669993) (lf 16174669993)) (node (lf 57729796874309) (lf 112161460944936) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 9298077853035035983936) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465171) (lf 3219847) (lf 1153029266813255702) (lf 29139004465171)) (node (lf 65424767508503) (lf 774708756574732316) (lf 65424767508503) (lf 65424767508503)) (node (lf 1513271053890756684) (lf 117661435084876) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129722712141) (lf 137998641561612) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 319523) (lf 3457321) (lf 7969885260326791331908) (lf 319523)) (node (lf 516123) (lf 1116999921515298860) (lf 516123) (lf 516123)) (node (lf 136904298930391) (lf 8264898036627138740254) (lf 136904298930391) (lf 136904298930391)) (node (lf 1657386792527921232) (lf 1130534359360454692) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10920940896786378424328) (lf 3359067) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1441187619047702584) (lf 1135019269370642508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 53332555800657) (lf 9371909854331165917228) (lf 53332555800657) (lf 53332555800657)) (node (lf 140204444672231) (lf 1130537660177088582) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 1543626759) (lf 9445872513900345131228) (lf 140750642249736) (lf 1543626759)) (node (lf 3691421747) (lf 11543273516) (lf 3691421747) (lf 3691421747)) (node (lf 118760746303684) (lf 136350985551916) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781927) (lf 8265105227498765598796) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327047) (lf 3211529) (lf 1153029267752779812) (lf 30238650327047)) (node (lf 135802102669479) (lf 1144021518205829148) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832672917) (lf 138554572243056) (lf 14832672917) (lf 14832672917)) (node (lf 139104127639725) (lf 129752774836238) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 125905692598437) (lf 3178809) (lf 140750776565830) (lf 125905692598437)) (node (lf 1400987) (lf 918833285130903604) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 9298167906335885885470) (lf 1827037) (lf 1827037)) (node (lf 16443662515) (lf 1130534359494672422) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154468875) (lf 3309923) (lf 3154468875) (lf 3154468875)) (node (lf 581699) (lf 1117015865977405536) (lf 581699) (lf 581699)) (node (lf 827427) (lf 9371846805035894243374) (lf 827427) (lf 827427)) (node (lf 9150697582724241866934) (lf 1130531064315183192) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1006739467) (lf 9445881521099734106302) (lf 90165322481676) (lf 1006739467)) (node (lf 29140480991253) (lf 13422362691) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928820162629) (lf 109963242962996) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 10401988616) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 963870386419851398) (lf 3277077) (lf 1153055656032239652) (lf 963870386419851398)) (node (lf 35737953558569) (lf 1008895937332641822) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 8264925057125391384604) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298226494919463764140) (lf 1130537656821645332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 56628540203047) (lf 3178821) (lf 9076861061328427384936) (lf 56628540203047)) (node (lf 16980123837) (lf 1135007172595253302) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 7379562412976084877352) (lf 6510321741) (lf 6510321741)) (node (lf 139104933028083) (lf 1130537659237564472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11068532865973856059404) (lf 3342703) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490495621) (lf 95667980976156) (lf 13490495621) (lf 13490495621)) (node (lf 1892515) (lf 9298059832039456702516) (lf 1892515) (lf 1892515)) (node (lf 13872496543863466033208) (lf 1071986464089030764) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 155653) (lf 136905775554777) (lf 1108015261108060268) (lf 155653)) (node (lf 12684992677) (lf 3539313) (lf 12684992677) (lf 12684992677)) (node (lf 8412634141899923931268) (lf 112160655638556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 9150666023434607001652) (lf 1990819) (lf 1990819))) (node (node (lf 42333143932939) (lf 141304359002353) (lf 140749836845068) (lf 42333143932939)) (node (lf 64325255864341) (lf 13691805772) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827939109294114947140) (lf 136351522422836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 137998775795720) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269907) (lf 3227927) (lf 8707691956389057855526) (lf 1269907)) (node (lf 66524279119913) (lf 1144021518340046878) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610110881991) (lf 7527136358968959959068) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856897071) (lf 828747553654112278) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 88859811120685952352403462) (lf 3342661) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091053) (lf 963875879145463872) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 7527172394363048755240) (lf 8389369885) (lf 8389369885)) (node (lf 16443662517) (lf 140754334187576) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335431) (lf 141303956054201) (lf 747680004065902600) (lf 1335431)) (node (lf 12819226791) (lf 3187075) (lf 12819226791) (lf 12819226791)) (node (lf 44535120453701) (lf 123155906297886) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 9371909859828724056118) (lf 15638241445) (lf 15638241445))) (node (node (lf 1215997190170861574) (lf 141303956250817) (lf 738671708118220820) (lf 1215997190170861574)) (node (lf 134702322458773) (lf 16912769148) (lf 134702322458773) (lf 134702322458773)) (node (lf 15973564614) (lf 131954281152576) (lf 15973564614) (lf 15973564614)) (node (lf 1925227) (lf 138004279394312) (lf 1925227) (lf 1925227))) (node (node (lf 12953313437) (lf 3227941) (lf 1153030368606601272) (lf 12953313437)) (node (lf 1116998273120780468) (lf 810742501865848876) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526963769431) (lf 8265105201110486532124) (lf 66526963769431) (lf 66526963769431)) (node (lf 16040911023) (lf 1130511269615927332) (lf 16040911023) (lf 16040911023))) (node (node (lf 22542605918217) (lf 3244369) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575583) (lf 1144024264971190339) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 9297969755648862617644) (lf 8523603999) (lf 8523603999)) (node (lf 69827109511223) (lf 140750642700356) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 4630814725) (lf 2056427) (lf 1062940778772611080) (lf 4630814725)) (node (lf 1417385) (lf 1335363) (lf 1417385) (lf 1417385)) (node (lf 57730333810761) (lf 138549740404776) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 9150666030031676768320) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 3318163) (lf 747687703466000420) (lf 99516339626131)) (node (lf 65424633159703) (lf 878307490923020316) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 139651667968076) (lf 16309215443) (lf 16309215443)) (node (lf 68727060930637) (lf 16844980236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1400995) (lf 3506477) (lf 1107993268392165444) (lf 1400995)) (node (lf 1548467) (lf 864786796906020910) (lf 1548467) (lf 1548467)) (node (lf 136904298930377) (lf 7379481342685233922078) (lf 136904298930377) (lf 136904298930377)) (node (lf 16175194345) (lf 828753601303609382) (lf 16175194345) (lf 16175194345))) (node (node (lf 15637749927) (lf 3318163) (lf 15637749927) (lf 15637749927)) (node (lf 1581247) (lf 1008923970718318659) (lf 1581247) (lf 1581247)) (node (lf 1585320401457315920) (lf 9298239971626505338924) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775308983) (lf 138003205521488) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4765048839) (lf 2089087) (lf 118753162035208) (lf 4765048839)) (node (lf 12282405043) (lf 12080930868) (lf 12282405043) (lf 12282405043)) (node (lf 7181279307) (lf 105564793733166) (lf 7181279307) (lf 7181279307)) (node (lf 66527500755017) (lf 9371954913417183887446) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10256777044238822162438) (lf 3178765) (lf 1062939679261327396) (lf 10256777044238822162438)) (node (lf 135801968320663) (lf 810734798842003486) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854691476) (lf 7526983236581629083676) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 139104396091597) (lf 1130493676355878932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 125905692565637) (lf 3391803) (lf 140751984590928) (lf 125905692565637)) (node (lf 4362575925) (lf 864791188510081078) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 8264925063722461151272) (lf 1827027) (lf 1827027)) (node (lf 66528306159669) (lf 1130511270958104632) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 15772000427) (lf 3228009) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 1135039058432458864) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 9150593962542034059310) (lf 876611) (lf 876611)) (node (lf 66528440393817) (lf 1130537661385048152) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 548871) (lf 141303956299961) (lf 140754334613612) (lf 548871)) (node (lf 1433647) (lf 3277173) (lf 1433647) (lf 1433647)) (node (lf 12027736542807803314182) (lf 136349911810076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 7896071254737473241142) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217674757) (lf 141304358969569) (lf 1108015258624950284) (lf 42334217674757)) (node (lf 93091568025198314593337364) (lf 14362894422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886871749) (lf 109963377180726) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 137999849668616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10478164998020038606868) (lf 3375389) (lf 1044926379995037734) (lf 10478164998020038606868)) (node (lf 11511308769138242404392) (lf 819747502097350696) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 135804116164807) (lf 9371810766343270563868) (lf 135804116164807) (lf 135804116164807)) (node (lf 13503521126143666995246) (lf 1130522263792844822) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 127005875314855) (lf 3260743) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592311) (lf 1135012670153392192) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 9371846801737359360040) (lf 1810637) (lf 1810637)) (node (lf 16712114405) (lf 107760394567748) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335443) (lf 9445854497302812229816) (lf 747687700647411720) (lf 1335443)) (node (lf 1071961176664260774) (lf 3416479) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933703852103) (lf 139648580960286) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 9298276005921082507318) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570207763) (lf 9482770506747171569856) (lf 9076861015148939018260) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 17046986878) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 112163608428616) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726091) (lf 138004682096648) (lf 15906726091) (lf 15906726091))) (node (node (lf 1581213) (lf 3162407) (lf 1153049060304551992) (lf 1581213)) (node (lf 516157) (lf 918828892922937388) (lf 516157) (lf 516157)) (node (lf 1549304248486510664) (lf 9371909845535072895004) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 62129856946281) (lf 137999715794980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 57727112241161) (lf 3424599) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 1008918479804039244) (lf 17114325175) (lf 17114325175)) (node (lf 1827031) (lf 8265006130714777223212) (lf 1827031) (lf 1827031)) (node (lf 69826975162455) (lf 138001997496390) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 13221798021) (lf 14020088513050138345532) (lf 1062950674377408520) (lf 13221798021)) (node (lf 1974445) (lf 10603749406) (lf 1974445) (lf 1974445)) (node (lf 99135754527527676485877828) (lf 100067101294636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 8855401035659521736776) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537312389) (lf 3416479) (lf 1153012775078117412) (lf 10537312389)) (node (lf 93696104703966975552176150) (lf 918841536836894748) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14161584277) (lf 138552827412566) (lf 14161584277) (lf 14161584277)) (node (lf 68726792233005) (lf 138005084798988) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139809902597) (lf 3391797) (lf 1153049061109858372) (lf 29139809902597)) (node (lf 1564851) (lf 1116988376039227438) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 7896026205547059920926) (lf 1007709) (lf 1007709)) (node (lf 17248952557) (lf 137999850012710) (lf 17248952557) (lf 17248952557))) (node (node (lf 128105521160357) (lf 3473761) (lf 128105521160357) (lf 128105521160357)) (node (lf 1581245) (lf 1135024764781297750) (lf 1581245) (lf 1581245)) (node (lf 15101305049) (lf 7379517380278345973806) (lf 15101305049) (lf 15101305049)) (node (lf 140204310323415) (lf 138004547862608) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 40134925950983) (lf 14093884496544365527102) (lf 140751984590856) (lf 40134925950983)) (node (lf 16308953267) (lf 12214362166) (lf 16308953267) (lf 16308953267)) (node (lf 13758980235) (lf 123156980039726) (lf 13758980235) (lf 13758980235)) (node (lf 57731139051561) (lf 9298276029010826690656) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 118208171532423) (lf 3162383) (lf 140748494864420) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 864777994370547742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 8264898035527627112476) (lf 1761367) (lf 1761367)) (node (lf 139104127590573) (lf 1130504671472320532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 8412490009117514285188) (lf 3375425) (lf 140753863868496) (lf 8412490009117514285188)) (node (lf 4094074925) (lf 963870386754863158) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9150395800859894513704) (lf 1728715) (lf 1728715)) (node (lf 68727329300533) (lf 1044936279022436408) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1417261) (lf 3359083) (lf 1417261) (lf 1417261)) (node (lf 11953832472922519257092) (lf 1144050655733727352) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925349) (lf 7896026217641687826484) (lf 1925349) (lf 1925349)) (node (lf 66528440164409) (lf 1062977065811017832) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303956283625) (lf 1130538762373087342) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 3211639) (lf 34637770711055) (lf 34637770711055)) (node (lf 13490512007) (lf 94568603549726) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 8855337975369133785142) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797121270128132100) (lf 141304358772929) (lf 1071957873766367246) (lf 9887797121270128132100)) (node (lf 103916265447589) (lf 15033983072) (lf 103916265447589) (lf 103916265447589)) (node (lf 129756131049668) (lf 131953610063926) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905372803241) (lf 107760394469384) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 990895282651873428) (lf 3522845) (lf 1153040263003439142) (lf 990895282651873428)) (node (lf 136901614297269) (lf 918826693899681832) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061571270) (lf 8855337961075482624028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203907735783) (lf 1130534358420930582) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 127005875298439) (lf 3457353) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228309039) (lf 963880277192015907) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 9150503887250951602216) (lf 14832738461) (lf 14832738461)) (node (lf 139104664461493) (lf 1130531062973005892) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 2056315) (lf 1044925280483049480) (lf 1409359877)) (node (lf 16174669997) (lf 3539325) (lf 16174669997) (lf 16174669997)) (node (lf 48933166964745) (lf 100066832859176) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 9371846814931498893376) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3162371) (lf 7305658333195195957270) (lf 12013723795)) (node (lf 31339772796967) (lf 711654507528044572) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396716473473078755400) (lf 136352864600136) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9224444023324234301610) (lf 138005219033096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 123158188507292) (lf 3309863) (lf 9076897063737167347768) (lf 123158188507292)) (node (lf 1007677) (lf 1008913530458210348) (lf 1007677) (lf 1007677)) (node (lf 14564384969) (lf 9371954881531346681884) (lf 14564384969) (lf 14564384969)) (node (lf 1657386792662171752) (lf 1062939682415673380) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 57728185999369) (lf 3211609) (lf 57728185999369) (lf 57728185999369)) (node (lf 9371810785588483047582) (lf 1117004870861127756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826975) (lf 9371846803936382615596) (lf 1826975) (lf 1826975)) (node (lf 140204444672243) (lf 1062958374113345606) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1543577607) (lf 141304224653501) (lf 972885277557686280) (lf 1543577607)) (node (lf 1974465) (lf 11274838056) (lf 1974465) (lf 1974465)) (node (lf 128107668906183) (lf 117659287601196) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 9298276015816687157320) (lf 16040911047) (lf 16040911047))) (node (node (lf 1237015) (lf 3547567) (lf 9076626836764408348708) (lf 1237015)) (node (lf 105015777091751) (lf 1116982328255512604) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564237461) (lf 138553498501216) (lf 14564237461) (lf 14564237461)) (node (lf 132507057873101) (lf 138001057775630) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 88255274414891845003001860) (lf 3424567) (lf 1153055658179723332) (lf 88255274414891845003001860)) (node (lf 1466539) (lf 864790095440904244) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 9371810767442782191646) (lf 778267) (lf 778267)) (node (lf 7986896979) (lf 1062940781927301158) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154485291) (lf 3162467) (lf 3154485291) (lf 3154485291)) (node (lf 17248559289) (lf 1144031966183538774) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 8265006131814288850990) (lf 843877) (lf 843877)) (node (lf 9372063017957968363734) (lf 17181139024) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 9740205152082650513412) (lf 141304358887615) (lf 140753461166088) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 13087801408) (lf 31339638579237) (lf 31339638579237)) (node (lf 59928820162635) (lf 139649654702126) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500509225) (lf 17181139067) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 963857191810515078) (lf 3326223) (lf 9076861023945032040484) (lf 963857191810515078)) (node (lf 35737953558581) (lf 918821190502998046) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 8264916049926136627228) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298240007368016167084) (lf 1062934734143586324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 30239724216359) (lf 3506497) (lf 1153051261475323992) (lf 30239724216359)) (node (lf 8389107757) (lf 1080963977066709046) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 8264961092519480180776) (lf 1663131) (lf 1663131)) (node (lf 13724918087124272316468) (lf 1071957876786708536) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11068316684945203691532) (lf 3211631) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13758963909) (lf 86871887822876) (lf 13758963909) (lf 13758963909)) (node (lf 1925351) (lf 8855301945472603127860) (lf 1925351) (lf 1925351)) (node (lf 66527500640313) (lf 1130538761970434152) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1335429) (lf 136905641238713) (lf 140754334695542) (lf 1335429)) (node (lf 11142328850567594852366) (lf 3342711) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430036103) (lf 105563719991326) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 8265060179407863906358) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 141304224686305) (lf 17180524558) (lf 25840603750407)) (node (lf 134702591025317) (lf 16644333688) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681671) (lf 109964048269376) (lf 16040681671) (lf 16040681671)) (node (lf 8855486620552901755048) (lf 16844980232) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10551960982613777399822) (lf 3490079) (lf 1153052357631524902) (lf 10551960982613777399822)) (node (lf 136901614280873) (lf 1116985077504344104) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798002144061472918) (lf 8265060165114212745244) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194287) (lf 747687708499165220) (lf 16175194287) (lf 16175194287))) (node (node (lf 8486322021408760414342) (lf 3375437) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523341871) (lf 1080973869248479299) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 9298167911833444024360) (lf 8523620447) (lf 8523620447)) (node (lf 2023543) (lf 1130534361507938372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 1007723) (lf 891803990382395400) (lf 2483134469)) (node (lf 1581231) (lf 3441023) (lf 1581231) (lf 1581231)) (node (lf 44535120437257) (lf 117659019165736) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 9298122889031309770816) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004465157) (lf 3227907) (lf 140747555340310) (lf 29139004465157)) (node (lf 30239992635415) (lf 878296495806578716) (lf 30239992635415) (lf 30239992635415)) (node (lf 12470512451469747699730) (lf 123158993305676) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68726792478765) (lf 137999849668620) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 352291) (lf 3162411) (lf 8560181070686570725444) (lf 352291)) (node (lf 1007679) (lf 1135001675037114412) (lf 1007679) (lf 1007679)) (node (lf 136903762043081) (lf 7379472335485979164702) (lf 136903762043081) (lf 136903762043081)) (node (lf 132507192107241) (lf 1130537657895387172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11342766245) (lf 3391835) (lf 11342766245) (lf 11342766245)) (node (lf 1441187619047702584) (lf 1144026466477916236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 8855446056262632734764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204444672215) (lf 1130538759688732742) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 2617368583) (lf 9445872513900345131196) (lf 108857020432392) (lf 2617368583)) (node (lf 3557187603) (lf 11677319203) (lf 3557187603) (lf 3557187603)) (node (lf 127556839325892) (lf 138550008840236) (lf 127556839325892) (lf 127556839325892)) (node (lf 15503777959) (lf 9371909871923351961676) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371463) (lf 3227913) (lf 891802891542118436) (lf 47830836371463)) (node (lf 135802102669463) (lf 756694358199435294) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443482261) (lf 139654083887216) (lf 16443482261) (lf 16443482261)) (node (lf 130307900154029) (lf 138005219033102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99517145063557) (lf 3211577) (lf 1153040265150922822) (lf 99517145063557)) (node (lf 2056363) (lf 963869287243235380) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 9371954882630858309662) (lf 1810643) (lf 1810643)) (node (lf 16577880275) (lf 1130537658029604902) (lf 16577880275) (lf 16577880275))) (node (node (lf 7181033515) (lf 3342691) (lf 7181033515) (lf 7181033515)) (node (lf 614467) (lf 1135030262339436640) (lf 614467) (lf 614467)) (node (lf 942183) (lf 9298077843139431333934) (lf 942183) (lf 942183)) (node (lf 9372063017957162926262) (lf 1062968269717995608) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2885787659) (lf 9445881521099733975230) (lf 1062939679260966924) (lf 2885787659)) (node (lf 64324987412517) (lf 13423370312) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 16844439560) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 237595) (lf 3293461) (lf 1153056755543883812) (lf 237595)) (node (lf 66524816023607) (lf 1080950779504255006) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151174) (lf 9371729701549977747484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298240007367613317292) (lf 1130538756333289492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 56628003266567) (lf 3195205) (lf 9076870070726705397868) (lf 56628003266567)) (node (lf 12685058221) (lf 1144014371850010678) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 7527136365566029725736) (lf 8389402717) (lf 8389402717)) (node (lf 16712114419) (lf 1107986673805738040) (lf 16712114419) (lf 16712114419))) (node (node (lf 11068532865973856010252) (lf 3375473) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15369609413) (lf 98966515908636) (lf 15369609413) (lf 15369609413)) (node (lf 1990891) (lf 9371846808334429126708) (lf 1990891) (lf 1990891)) (node (lf 13872496543862660726840) (lf 1130534364192292972) (lf 13872496543862660726840) (lf 13872496543862660726840)))))) (node (node (node (node (node (lf 286725) (lf 136905775554745) (lf 1108015258960576620) (lf 286725)) (node (lf 15906218149) (lf 3178869) (lf 15906218149) (lf 15906218149)) (node (lf 1630279) (lf 117658213859356) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9298239976024551850036) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217674763) (lf 141304359002337) (lf 140750642249740) (lf 42334217674763)) (node (lf 64324987297813) (lf 14362001443) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344237589254090412032012) (lf 138550545711156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 90170355646472) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 3277079) (lf 1153022670817132582) (lf 1269899)) (node (lf 66524816023593) (lf 774711505823563816) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804250415303) (lf 7896071240443822080028) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826572574767) (lf 1130504671606538262) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 100617059377319) (lf 3162439) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091037) (lf 1008911876090232867) (lf 16980091037) (lf 16980091037)) (node (lf 1843421) (lf 7896107275837910876200) (lf 1843421) (lf 1843421)) (node (lf 139104933028069) (lf 891820488761327684) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 1597575) (lf 136904835801273) (lf 828744798566531080) (lf 1597575)) (node (lf 16040452263) (lf 3219847) (lf 16040452263) (lf 16040452263)) (node (lf 48933166964805) (lf 131951999451166) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 9371954895824997842998) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 141303956119745) (lf 9076626827968315326484) (lf 1204243)) (node (lf 6936804533563976614036) (lf 16912449603) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15973728458) (lf 136352327729216) (lf 15973728458) (lf 15973728458)) (node (lf 7449976939) (lf 129752774836232) (lf 7449976939) (lf 7449976939))) (node (node (lf 15100797085) (lf 3260709) (lf 1044936275599687736) (lf 15100797085)) (node (lf 1116994424628740264) (lf 819749701120606252) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526426882121) (lf 8855401011470265925660) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114718383) (lf 891802896575283236) (lf 17114718383) (lf 17114718383))) (node (node (lf 57727112241189) (lf 3342675) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114341567) (lf 963882481382768716) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 7084369473998944649260) (lf 15101321431) (lf 15101321431)) (node (lf 66528440148023) (lf 140754334285892) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 78582687194285503361908741) (lf 2072701) (lf 140748628738056) (lf 78582687194285503361908741)) (node (lf 16174653609) (lf 10940022812) (lf 16174653609) (lf 16174653609)) (node (lf 48933703852041) (lf 139649252048936) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 9372081002112122585152) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537312403) (lf 3326211) (lf 7969741127546529169444) (lf 10537312403)) (node (lf 93694038668630720082395158) (lf 900805692213452828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564352197) (lf 123159664394326) (lf 14564352197) (lf 14564352197)) (node (lf 68727060930605) (lf 138004279394316) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1466531) (lf 3359023) (lf 140750642348100) (lf 1466531)) (node (lf 1548459) (lf 900815593925050414) (lf 1548459) (lf 1548459)) (node (lf 1117015867454570696) (lf 7527055295275178770462) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248952559) (lf 1130504672680280102) (lf 17248952559) (lf 17248952559))) (node (node (lf 128105521160359) (lf 3375457) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559295) (lf 1008923977362178134) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 9372026947921477763116) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310421719) (lf 127551604064336) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11208417415) (lf 14093884496544902529118) (lf 127550328799240) (lf 11208417415)) (node (lf 12148170899) (lf 12080144436) (lf 12148170899) (lf 12148170899)) (node (lf 12175328511995280900106) (lf 109962840309806) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 66528037642341) (lf 9372081014206750490710) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 100615985488019) (lf 3195149) (lf 1071946878650286116) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 819744752982736926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098997070428668052) (lf 8264852999531353325596) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139104396091565) (lf 747682760227078164) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 125906229436549) (lf 3473723) (lf 140753058463824) (lf 125906229436549)) (node (lf 4362575917) (lf 900819991971561526) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 6715425583125804515368) (lf 1827019) (lf 1827019)) (node (lf 68727329415221) (lf 1130512370469748792) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745452171) (lf 3260777) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 1135039055815114819) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 9298167915131978907694) (lf 942147) (lf 942147)) (node (lf 66528440393785) (lf 1130538760896692312) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 548875) (lf 136905775456473) (lf 1099009161364930670) (lf 548875)) (node (lf 25841409253391) (lf 3309941) (lf 25841409253391) (lf 25841409253391)) (node (lf 98531217821732469624815622) (lf 138548935098396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 8265006136212335362102) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 141304358969537) (lf 140753326931980) (lf 42334217805837)) (node (lf 101716973740197) (lf 15033172003) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306960629957) (lf 112162400469046) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899561) (lf 101165472088072) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10478164998020038606860) (lf 3391773) (lf 1071947978161913894) (lf 10478164998020038606860)) (node (lf 11511308769138242388008) (lf 864783498371137576) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 118211661586583) (lf 7527172387765978988572) (lf 118211661586583) (lf 118211661586583)) (node (lf 13503584176538450182190) (lf 1130531059885998102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 127004935774343) (lf 3293511) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592303) (lf 1135012667535679552) (lf 4362592303) (lf 4362592303)) (node (lf 2072797) (lf 7896125290236420390952) (lf 2072797) (lf 2072797)) (node (lf 136905641205941) (lf 138001863278660) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 7158066364012550996100) (lf 9187586568371679461560) (lf 828752495148040200) (lf 7158066364012550996100)) (node (lf 11745468585) (lf 3441021) (lf 11745468585) (lf 11745468585)) (node (lf 57729796874311) (lf 94569274638376) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 7896107289032050409536) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422740499) (lf 9482770506746634698944) (lf 6789140491931134230550) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 17046683715) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 117661166649416) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726059) (lf 134150821412872) (lf 15906726059) (lf 15906726059))) (node (node (lf 1843357) (lf 3211559) (lf 9076861034940148318264) (lf 1843357)) (node (lf 499763) (lf 963864889196724268) (lf 499763) (lf 499763)) (node (lf 12691900407449987498056) (lf 8855446047466539712540) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 62129856946257) (lf 1130522264732368932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31338833158153) (lf 3490135) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 1080976071694614604) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 8855301941074556616748) (lf 17114587351) (lf 17114587351)) (node (lf 69826975031351) (lf 972886381565771846) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 107763146588293) (lf 114852565098911132447113276) (lf 140749836845064) (lf 107763146588293)) (node (lf 1581225) (lf 13087522846) (lf 1581225) (lf 1581225)) (node (lf 99135754527523827993837576) (lf 105564659515436) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 9150548940839411433544) (lf 15638257863) (lf 15638257863))) (node (node (lf 12147990677) (lf 3449251) (lf 828752496758816804) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 1008892084880695324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443400341) (lf 139652339056726) (lf 16443400341) (lf 16443400341)) (node (lf 110016382146554406048989228) (lf 17181925388) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29140078338053) (lf 3424565) (lf 9003074065242245660740) (lf 29140078338053)) (node (lf 1564843) (lf 1144009973803499566) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 8264961087021922041886) (lf 761883) (lf 761883)) (node (lf 17248952553) (lf 1130522264866586662) (lf 17248952553) (lf 17248952553))) (node (node (lf 15637881001) (lf 3490145) (lf 15637881001) (lf 15637881001)) (node (lf 17248559293) (lf 1135024762163740739) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 7896026214343152943150) (lf 17248821469) (lf 17248821469)) (node (lf 140204310323383) (lf 138004682096720) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1188972292462395396) (lf 115457101795695841518534718) (lf 140753058463752) (lf 1188972292462395396)) (node (lf 16308920467) (lf 12885426211) (lf 16308920467) (lf 16308920467)) (node (lf 1925323) (lf 131953073193006) (lf 1925323) (lf 1925323)) (node (lf 66528037642313) (lf 9372081019704308629600) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118209782210711) (lf 3211535) (lf 8560262117887677497380) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 878307491057238046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254355) (lf 7084324429206577840156) (lf 65426915254355) (lf 65426915254355)) (node (lf 130307497500845) (lf 1130512368053829652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8412526037914533249156) (lf 3408193) (lf 140753998102608) (lf 8412526037914533249156)) (node (lf 4094074909) (lf 963870381587324982) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 7379517376979811090472) (lf 2056403) (lf 2056403)) (node (lf 13724936103172250681444) (lf 1130531062167699512) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 24741897609229) (lf 3195245) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926681079912863791333380) (lf 1144050653250650179) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 8264961099116549947444) (lf 1990885) (lf 1990885)) (node (lf 66528306077785) (lf 1130533264412213352) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1106053) (lf 141303956283609) (lf 140754334629998) (lf 1106053)) (node (lf 61026049777679) (lf 3252619) (lf 61026049777679) (lf 61026049777679)) (node (lf 127008023060679) (lf 95668115193886) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 9150485880549023481910) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887797121271134789642) (lf 141304224751857) (lf 140749836845070) (lf 9887797121271134789642)) (node (lf 103916265447573) (lf 16107044899) (lf 103916265447573) (lf 103916265447573)) (node (lf 129757137707210) (lf 136351656640566) (lf 129757137707210) (lf 129757137707210)) (node (lf 136904835670185) (lf 138001863180296) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1302559) (lf 3359007) (lf 1153049059096592422) (lf 1302559)) (node (lf 136902151184567) (lf 963862690173468712) (lf 136902151184567) (lf 136902151184567)) (node (lf 8191327264458147414166) (lf 9298059818845317169180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194343) (lf 1130537656955863062) (lf 16175194343) (lf 16175194343))) (node (node (lf 6715398561535624495238) (lf 3539273) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309023) (lf 963880277192015939) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 9371864816135868874792) (lf 16980353181) (lf 16980353181)) (node (lf 16980549813) (lf 1062957274601717828) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 2483101701) (lf 1024123) (lf 1062939679260966920) (lf 2483101701)) (node (lf 12953444521) (lf 3359103) (lf 12953444521) (lf 12953444521)) (node (lf 57729259986953) (lf 105564391079976) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 7896125303430559924288) (lf 7986815079) (lf 7986815079))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 1153012774138593302) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 878288799225069596) (lf 31339772698647) (lf 31339772698647)) (node (lf 1513262256791060552) (lf 138551887888456) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1941613) (lf 17181138952) (lf 1941613) (lf 1941613))) (node (node (lf 1335331) (lf 3326247) (lf 1153055657374416952) (lf 1335331)) (node (lf 516147) (lf 1080958479508570156) (lf 516147) (lf 516147)) (node (lf 16711885015) (lf 9150666010240467468316) (lf 16711885015) (lf 16711885015)) (node (lf 1657386792662171728) (lf 1130533259848810532) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10920940896786378440740) (lf 3277145) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1581121) (lf 1135019267223158860) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 8265060173910305767468) (lf 17114587295) (lf 17114587295)) (node (lf 136905775538391) (lf 1130533262130511942) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 2617319431) (lf 141304224522429) (lf 1044942872669356040) (lf 2617319431)) (node (lf 1080969475363537064) (lf 11543085091) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 128107668906181) (lf 123156845821996) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 9372062992111659581512) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238650327059) (lf 3383707) (lf 1153022670682914852) (lf 30238650327059)) (node (lf 135802505339063) (lf 1135014318951071772) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443449493) (lf 139653010145376) (lf 16443449493) (lf 16443449493)) (node (lf 132507057873069) (lf 138001997414414) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88255274414894044026257412) (lf 3506487) (lf 972886377069412422) (lf 88255274414894044026257412)) (node (lf 1466523) (lf 864790088998453300) (lf 1466523) (lf 1466523)) (node (lf 1007699) (lf 8265105202209998159902) (lf 1007699) (lf 1007699)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020251147) (lf 3195235) (lf 3020251147) (lf 3020251147)) (node (lf 2105537) (lf 1080987066810892384) (lf 2105537) (lf 2105537)) (node (lf 942181) (lf 9371810776238875213870) (lf 942181) (lf 942181)) (node (lf 9372063017957968363702) (lf 17180876880) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1188989886728839174) (lf 141304358756543) (lf 140753863868424) (lf 1188989886728839174)) (node (lf 31339638579221) (lf 13422362659) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388921869) (lf 100067638165556) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205487820872) (lf 10401972232) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 963870386419851410) (lf 3178773) (lf 1153051257985663012) (lf 963870386419851410)) (node (lf 31339772813353) (lf 963859941058854942) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426915254295) (lf 9150359765465805717532) (lf 65426915254295) (lf 65426915254295)) (node (lf 8855504637150434525356) (lf 1130533258775068692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 56628003282983) (lf 3522881) (lf 1153055659521900632) (lf 56628003282983)) (node (lf 8389107741) (lf 1080963973643788342) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 8855256902879259574312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13724936101522781798452) (lf 1130534360702631992) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11068532865973856059428) (lf 3244399) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 112713432342661) (lf 92369446043676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 7896107282434980642868) (lf 1990887) (lf 1990887)) (node (lf 13872496543863466164312) (lf 140753058881640) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1597573) (lf 136905641107641) (lf 129749619933192) (lf 1597573)) (node (lf 11142328850567594819598) (lf 3424633) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15503777927) (lf 109961766567966) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 8855401025763917086774) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879698046982) (lf 141304224686273) (lf 140751984590862) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 16643981379) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040845511) (lf 112163071557696) (lf 16040845511) (lf 16040845511)) (node (lf 9150634525732254580904) (lf 118757658394632) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12819095703) (lf 3522847) (lf 1153055656166457382) (lf 12819095703)) (node (lf 136902151184553) (lf 1134999476013858856) (lf 136902151184553) (lf 136902151184553)) (node (lf 9076798001593970114710) (lf 9150503880653881835548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114718443) (lf 1130494776941264932) (lf 17114718443) (lf 17114718443))) (node (node (lf 8486322024707295297670) (lf 3391821) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 1135017068199903304) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 9150666016837537234984) (lf 6510338079) (lf 6510338079)) (node (lf 66528440377431) (lf 1130537660042870852) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 4630618117) (lf 2072827) (lf 91264834125832) (lf 4630618117)) (node (lf 16174817455) (lf 3473791) (lf 16174817455) (lf 16174817455)) (node (lf 57730333745221) (lf 123156577386536) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 9371909865326282195008) (lf 7449927751) (lf 7449927751))) (node (node (lf 1243008891726479364) (lf 3260675) (lf 1153040261929697302) (lf 1243008891726479364)) (node (lf 65424633258023) (lf 783715955829489692) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761491) (lf 131955086458956) (lf 1761491) (lf 1761491)) (node (lf 68727060930661) (lf 101165472088076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 417827) (lf 3375405) (lf 1153030369411907652) (lf 417827)) (node (lf 417835) (lf 1135001672419401772) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 8264916051025648255006) (lf 15101272265) (lf 15101272265)) (node (lf 141303419363565) (lf 1130538757407031332) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101716168335525) (lf 3440987) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028284) (lf 1144026463994478659) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 9150593961442522431532) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204444672183) (lf 140750777180230) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 4764852231) (lf 9445872513900345000124) (lf 972886377069330440) (lf 4764852231)) (node (lf 7717953587) (lf 11678277678) (lf 7717953587) (lf 7717953587)) (node (lf 127557845983430) (lf 139649520484396) (lf 127557845983430) (lf 127557845983430)) (node (lf 9076870068535266164902) (lf 8855446073854818779212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 47832447049751) (lf 3260681) (lf 1153030367264423972) (lf 47832447049751)) (node (lf 135801968418983) (lf 774708756708950046) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443285653) (lf 138555109113976) (lf 16443285653) (lf 16443285653)) (node (lf 139104396091621) (lf 17181925390) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 125906229469349) (lf 3277113) (lf 9076861042636729712710) (lf 125906229469349)) (node (lf 2056347) (lf 1080962874132160564) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 7084324435803647606824) (lf 1810635) (lf 1810635)) (node (lf 16577880243) (lf 1130538757541249062) (lf 16577880243) (lf 16577880243))) (node (node (lf 90068884478223274941366282) (lf 3424615) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 1144037459110920259) (lf 680003) (lf 680003)) (node (lf 843843) (lf 9371864819434403758126) (lf 843843) (lf 843843)) (node (lf 9372058511608756486326) (lf 1130533263338471512) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 5033287691) (lf 9445881521099197104318) (lf 140748494503948) (lf 5033287691)) (node (lf 64324987412501) (lf 13690830883) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132727140365) (lf 117659824472116) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205487591464) (lf 85222083428360) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 253979) (lf 3326229) (lf 7305739406784581795878) (lf 253979)) (node (lf 66524279136297) (lf 1116979577060089886) (lf 66524279136297) (lf 66524279136297)) (node (lf 103366625961301253300994070) (lf 7084369465202851627036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1957999) (lf 140754333892628) (lf 1957999) (lf 1957999))) (node (node (lf 88858040197222780681601030) (lf 3227973) (lf 9076897092324469669996) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 900825489529700416) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 8265006128515753967656) (lf 6510321693) (lf 6510321693)) (node (lf 136905641320629) (lf 1130538758749208632) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11611234469) (lf 3408241) (lf 11611234469) (lf 11611234469)) (node (lf 13758931077) (lf 100066027552796) (lf 13758931077) (lf 13758931077)) (node (lf 1925315) (lf 8265060178308352278580) (lf 1925315) (lf 1925315)) (node (lf 13872496542763149099064) (lf 1099008061853302892) (lf 13872496542763149099064) (lf 13872496542763149099064)))))))
set_option maxRecDepth 524288 in
private def p42998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc83d531789ea32ba98ac64309f6103a989d2e300b24c464f4807505df271447042ed85da0d34177530f8c42206c34f530d8c42207434f530b80b601ec00a526b827249aa984c13b25f94c1e09d82b90356060c94a867ea60b027c498c9312607285c47853018a12108297fc13b0352060494c8074a5fb18ec0308182a5f71d5c40387daa5f304ec05482b70306039497bc933056327e448342ad85620d1415652f581fe20e42ce839f10d6462c08d52f38b5a104428a51db80d6476a8f5c5b30e3221e26d2c3b123d503ee1b5836506ce369207bc5610ab60eb443e402381f6008c07b52f18f7e23f2977c30125d54bb61c8859f24a14bae642830718f11bf623484a2816702cc06946f98dfa17b437c52e986960d0c443887ea5cf07ec972ca311287280c4a152e38c7219f2970c63102e14b7e2668576a5bb1d5c3cd52db8eae18b43cd52d987520b9a96bc0b301e94b562f585ed0e514b3e4b589ea92834b3c4a051c98c5247220a9c139007a07cc0a952d3819e0aaa968c841107e22b23eed1b906c21d7c13847d98fb217dc3ee528586824a1451452cf945a28ea966c1432597196c0cf52c9948625a61a0897912d14b1e16592c5947a25565108954a587194c43887d6a58321048dc52bf8fae1f541728516a57b13043b052bb93124ae65138a08a56f05140f1802ea56b21c439452b390ea4ac69488076a55f3abc3f28e9ea55b016494952ab8572060a954c0250c0d4a9e323887587b61032114c22910ea1ca2952c04b09c94a8e1ed8065081d4a864938a0d93f2283294fc26506c14a760a186570c0d4a6e0c19299a3362362491c923252f289c46d5295a3362782949c3db081a01cc948c987144a2362947c449085e3a6a946cf7b05023bea4ffc83713fd1d7630388430eba15da945c3db027624b44c381830f4e103a944c64b0d354a1e1a0896d250b28e44b141578272473c0ab52838a7e22ca515c38f0775233651588cd1392170233ac67519654a061b483bc943f28bc3fd88cf919e287a93fc36b109149f61ec83eea4f7248493cca25130d49de2b18575092549d615c8d6ea4e704e40a94849906e2122938c83706e221223acc8430eb149be1ec860f08760fba492c8e9124949b610083608eb31d642bb526b850218440208154a4d3183c21f867ca4cf0c2c4968a2512b549963cb885ea4c716dc1d9887ea4a349442e052618b1a0fd4249525f908216bc3e8887ca4bb0e9c42087b5111e21f2910c38f2441496e3c987810c0d496641c87a310cd495e1ba86cd109949562cd92538b8649461df924f939e27444ba524d907e163c3c48862a497160436289fea4930e9c43f52478a02474448d48618b262182922c46f108a16cc38f887f069e1ad2921c83f10be21843ab86270c0d490646d88bb802a22ec45c523f90821ed443e85650ec148f62e1886d2477244c4e352398762220291bc62503821a7291ac14305b2071c0ce52338c22054a918c14303860b640ce48fd875a21ea462c8c511f948be2838420a45b132c26c8576a457050c32881c5033548a63d985d70cf9489e2c68496a44b1e44417522384ca0ba2910c36b077d487e903895c918323044db852ca43b02cc07c4881908222024afc9f912bd486e1f08141009a00ba90cc4bf0aed485e2c68576a42b289c47c49f3944a27ca909c8c5141d484690389e2a41f18c40268404a41b27144c1520b917648264be83f0a40f289c491492b84e60c92464c8c9125548160e2819ca40700bc040c10701010896112822106c1474e4fc89b6922f474c48b52018b1247fe2348492a3eb47d448b48d7922e235c4e385c2a3fb18ac37b51fb9082067c32b865b110147e632d819ca3ef02cc07951f59472271a8f9c0cd018e00ba8f8c5fd0f3547be2c684e2a3db47542e151eb908216cc393887ea3d3050c32e819ea3cf1adc0fb51e5897e13a28f1c97f11d3285c47448fb93f223ea4f8ca1713e147862c48492a3bf20fc43051dd944e25f28edc65d033926a64e38a391351476648789c8a3af28b44a051d5a32227228e9ca39145126be4e889aea3a3233c4d64957935e27444ab51cf93062714494487b908221ea8e6c97d144e278a8e5c76906e2212a8e4c6ab0de9471e4fe8736a38b233c4aa82caa38718843cd85f70d311a8e26785768d431a842f586a2946f0f045194a018ca61f5a4feca37147227f2468c8d1140146a61b991a8a383244c51451b386de46ca8dfc76918f546f617891bb86aa08b28dcc145028e0d828dbc83f070a1bc443151b58ce21ce28cec837233946ce41b85850ed2212a8d8c38d233d24f64b7890f945a243a45bd1a10775077e45b893d03bd2536516894ca35f0f941f38576a35b02e43b184e4a3571b1c0fd51a98b0a1b1c42641e184ca07828d3c36b06d2345a0f0c1e106fa0d828d2c0fd0b0a04328d1c83706061da41dd8849234346444b7519f84b60b2a8cec5851095466e512892ca3330f0c1965197948646561dd88d591aa25da4eac8b713aa17a24a5ca031295251e51c8946a32712fc27249ff8e6e21344ff9191945a28aa8c7c96d231b28e448b518b948224764e8891c922728e451b48d3877e0f0e51b8a3912d90f064698912865b0f0c19683c0a31303f42bf83690219171e07f859f0722046a2e2c5c70a9217128c3c6b506b615da8c2c46f0941) (q (ReplayFast.packedGroup 6 0x1a8422b90d926d604ec875864300b20f6c30f8f2d1e560acc100820d075206144978937144e25ac4be899107de4c5423990b10dee0b4c104926c8403080487653d1944e275c2f453cf938a286a100cf2d1e560f4c12b832b041208041328361075a1744458528390a24a0a9e6c61f03424e129e5c61f034219349e4c74b0d354ef60a1819ca42700e4997876f1307484c4c14a13944a284a9d3d3a7277a4f0e0d0909100a64f1c86c84530c464f0a9e3c03900e2236c513897d265e4e8a9e1c64f27621a729ded3a70c9e43940d093bd21c24f1486c8039278643ac9bf90c500ae06a486793c727621a6c31090e90fca1d4c9978983138a283c3ba8273064d4f1e875864502760f6487082b327621a6c2f6862121d21f943a9932f130627144ed8935143617a40c287b10d4e0834432872921cd4f0e0d093c521b200e49e190c500ae4efe9df936ea787193c0d08143278606729e2c64f08a6188c34f537fa122014c9bf53c385ca42c402a937fa6fe188c31090d921d24f0601c932f277f4a5c038537fa6fe43b29ded3a7034211549ddd3b10d414e9e86e93a72776194486281a9276d4eee9d793b7a716433a9d7c05907b606840d490c50286066c9a9820d21ce424431f840d130e262c5128a1711b223c4038800301454eb641090eca74f437487281a1274e433c9d690c5275e192c32690e70d4e43ac323813b00b20f6c9db90e126b226244c38a27144a275c46c85e900e21d4c01c8035277343a486c84df21494ede02c935da6d64d729d7c1a1275a431432393af21c24d1c9dac2b300b24eac85882dd21d64d644c38a2511b201c401c90d90c464eca9d5c05907b613d49d5840ea7671a6c9d8c74f21d94ebe9b593ad218a01649aed35d00e14eb602c83db0286194491a819d21620acc16d90eb262a13ec9d5c987131a28944fc88d9120e4ea6038800501c94e9e86e805907b606840d490c5028619440cd9353041a439c848863f081a262c50b88f1274b028c03d907aa74743a49d0c81521d94e7e1ec83f0a73b433c9c9c74b0c9e187c9c953918c3e4e429cdc13b00ae4aae32292aa80f31aac37b400180ee000403c539988a61a629cbc2db03394e564b59388a727073c34d5391838e4e1634d93778e9243b2902c7db05ca42c2205d0e308164e148628057240a433c03b938b2722236c513897d26ee073c6c4539191b6289c4be939126ef114c9bb53918c9e1f849b790d90c464e0e0e7869ea40b015c32783e300ee236c4708a27138a25f449a920527220adc15c90b121d6144c9c153918276060c9adc64526ae43aa902d20521c2015c03b88db144e25f447089c5126a4d6c02b87e10fda1fcc87690eb21d21d5c310938d05660adc9c3938f8a2642c29c6c13b0c9e060c32090e70e8621c434c84110fa94e2e41190eca71326e429653878c9e0f8c21087db08a61d5c86c938121d14e169c290d908a6071461c538580724dbc03c9297a52e25f29c1c803084243a422990d9270300e4997535ba6b64dde86c936f87b24d529adc45319694d5601c83f0a40b193c1f184550842142428390b121d6015403b88db11c2236451389c5144a25f449a8901240a431409d8645058a060a902c64f07c61154210850721d614248588143240a0acc15d91db038e433a902c64f07c61154210850921620154276936b01ca004c05493732149102e87190dd26aa438c02c936b00e623844e28935240a0acc9be90c50ca24dbc3f088e312d626441ed935b21624c5487593710c7e439c87688710e864ddc0c3869b0bde102a9bbc3db0e5217f4205c40b09da1f529adc05926d601cc47089c5126a4814159937d218a4d6c9bb537f8ca207143a7869aa6fb04ec3238182a40b01649b5807311c625ac4c89205254e43129bdc65124694de699590e6a6df4dac9b79377a1d64dd632192aca6e713541f890d8a6df4dbc862805926d601cc47089c512c2203c90282b305b6433c18683b726e218fc87390ed0ba221c43a188b0a6e34dac95652058ca2050c902535b8ca2050c9ad536f80b24dac9b6d35d00e54dae01c8035214a4da626a90d8a6cf04ec15b929ba53601da9b2c03525594d8e1ed813b0c8e060c20782b309da1f6a958d0dd21c2016487592b126b14d864c7934503014d5686e9355218a01649afc07726bb238c4b58991254d4d5686e805921c201dc471896b13224d64875865102864d54858935b85ca48129acc3db0c8613cc2075357901243b29aad0dd00b2438403b88e312d626441ed84f508154d4e113922aa6a309cc185534f815203829a6c5d10a8d25de870934312ed4c7e98f893692ef438486783d1194e43b419685d112ee334c4bc89d30b894d2e15b87f1050a499c984534983a230e299fc1ad0c761f8403a90ed11c623844b589c513d624d433d872b0e5a4cfc873520b80ea0f6490588daa68f0f441945345938a24d29a1c82521d94d062b38490a67f04ec0c1932103020acc875820d267b194c43892c3267717f439453398c1619f299bd3310cf94cd633e933390ea4cc693c89e0a65f0f6430c83f0a65b0a14060532b90e243b228ec3db0815146e28d85650a394ca625f8518a64f1d5c3168606a64b0154072800500e94c8e01c8074a6430b14984531f92d627ac33c531d8846114433e860f21b14c6e3fa87ef219e0a7c8745319806e) (ReplayFast.packedGroup 6 0x25ac50e87b280ef135426990a521d202a49964005a1c601dc028800500d601a486290b1206208ac4db87e1104e204440e90e121d643a4162864509ee1d4c3d98a19143a27e44b588df12164ea24dbc22b206201a4858864f039e4f049d942d78a0e1f6c3ea85b305ae21fa115c06b218a40c403490b100a2433c4db935b045528263478606936f431486781a921620adc11586450c8243ac8738745136a436401c807511b6238451389c512fa24d499790e921da18843ab938c936b193c9a3422b83524d9a002d0e300ee00149c590e3045601da4c6c5f50d3524061be82ae845708ac8629031000a014448081cf131a261c51288d920624c64038498da1c243749ac820121d6439c3268745273924069ae90dc8c8716a42e942918eae1f52115d031000a4e2c03390b1120243848488005038e194486e8051004a13d47968f2b0c86038c00190a5131a0c9c194819905220a5c1d1820d06c208ac87393dd0401263615982db275643aa480c005104e4dac03390b1038e194486e8051004a190e1ed8f2d1e5601c4471896b13224c5410090eb21ce0b6c193832903320de41d1822b06c20a4413490a50fb613b4071c0350c85001686e8005219e40c486281a900a24d7a002d0cf20624374071805100ce42c400289008a5b25ac48540058fc2437487090310a5a43ac401800521d1240686e903101c6438403390b109ea194486781c5273a4f6c3a28ccb0b5a12a2321c18900e1038e867805101c6019c862936b03524db2071d36b219e0f6c02890b1131a431407187e1101e206c87590e90c8613ec15d93150ea64f22071d0b100a2038c9b583db00e2236c513897d120126ce30f86ab0e7a1bda480d20526e5038e9b5805100e20f6c02888db11c62364513896b144a25f445c899112024c5487580e308ae43641f885d510e90626471896b13221472071d0a501524244328805114ee4f8400a930f0eae062c0c487db18ce13b404d80e2931b06a403a929927cd14b615d93aa800b13d41ed852d136a26dc4d98a2713f22894504898d11be2404207800100e217542ee80050eea0bdc07253c18c46188486c93c121d14f9e15b937c80ef01dc81853d58286476a275d2ab0ea61ecc9ea893689cf139c2ae84eaa76b01949da53e581524f8e072852d121625ac4dc53e1a14a433c87482ad050a31ea9efc87527bb028c981898aa7b71fcc3f690ed21d243ac3a7862127b3193434d53d78ada159c28a53d3944a24029e7d0d9039e4f129c8c64f038e4f1486c8615272243929e6ca25136614b29e1c64f0c12071495993c527854f2e15b8182a793263c9e787b2a40b135426b920521b14f0e9e190e4a78f0b7419453c38c2a43629dbc29705220d829dad359268a4aaa9d7c469094d4aae09d92aaa71f0ae415b938f21d54e8e4be8a27136a14c29cec69b0d42188c22d53998c461a6a9c9c0a901c94e160e793baa6ff193c1f1845526014dde2fc85fb005d4dc61ed82c5262a4df49a2d345131d4d1e3119398a51716b42bb528380ae4db2936c07511b6289c4be9354a45f0f8c3268455245d102e87382018c7e21d203bd0e3040201dc205926d270a4392936c40b00ee184c874881d219e06a4862865127864ebc86e440b80ee0684304926d0c9e4f14205869aa4db4a2c875807726fe43140d490cf00ae06842ea90dd24da4f3432590e727a606840d490cf24da1d2c350845721b2186487490ed07a64a0a936d0eb00ae18242ed85d521ca184c30a90e921b24ecc32590e709a643849ac898f138a24d493682b3268d4a6e14f8326a51701dc9bf90c50352433c0d086090baa3cb432693cb0d361a7c872874f0e8a184c30a90e921b21d5c22b845321c243749da92fb0fae16bc92483288817436430a937721c901de2ed85d500ee4dc4875840b218a4edc02b82b92535102e94590e500ee102c86e93770ca218240e2869d08a643b486c8815240b1864874440ba6e243ac90290e108164e1e9488000a6e34d5c03b53638f6a181a945c0770c264e8a205c05926b101de2ed85d508164a2c9b890eb26c6431402b807711c2271449a818305724e729b8c5d508164a2c2ed9363218a015c03b88db11c2289c4e2897d126a060c1599393270e433c289936721614d8e945864f08161824959c1c527910b7e16f82e306c14ac6428879b25060c2613983b706114a2e86e80590baa4aca902c5d526e1102e2ed85d521ca184c30a90e921b2102c9e2845309a6438494590eb240a015c95890c4a40b01dc47089c5126a4ac4862818305724812958c1c7219e1fb465a528b8c9e0f842298421278a144c8588055038a43149b39205839e433a205d0e50c2a43642ea90dd00b2102c328864d218a43ac958936b08ae01cc46c8a25251632d2205c05921ca185486c861321d2134c870800111c625ac4c8935921d61d5c2ec85d511c623844b589c5132224d4207936309da13d490290c48403438c100840aa74f114c34e4201a74e08049c2d385276d4f0602a93c0a757190c9d553858c3e06840d490c50ca21d2c34e909100a64ebc86e8453278e4362100d3a70c3e0684100864f27094f564b58a1c84034e9c9e590eb0342437402c8643279a17d4328864b218a439c0d490cf04024f4e8709359131e271449a934702760acc936c18505a7085c8484201834206a486793470e96))) (q (ReplayFast.packedGroup 6 0x19644fa939d263a18d431d90e7272e43129cec005273a4ea415982e521ce431431a92b18276060a171c8e1138a24d4471896b13d60b5c1f1800521624ac497c90c500d61974171842121d618dc98e52f9827618ec9e542e385ae196485890312562238c4b589eb11b6289c1f180051e5601ac2108451263a43642ef85e10c6a00e48738227093e47a484882e302424be445c8c711852332c06c809b00294ac647089c512c224d4471896b13d60f8c00287e10fe21fac87490eb21da19643ab939d27520acc87393090c6a4314035842108a24364307867b0e561cb4872862725614eee30693baa70f001431c83db206201649c3840ea787289446c8000a783089c25253bba1d2183c9dcc4d321b110361ed82b3081a4df29d9c067276348c432b84a4a75b134c8745397844e4e5a9b0c13b0402085c9b042d785ae43729d5c2db0cb61f6c0cc875f044a0f2c194440d926e25ac20653a9800a1f843f890e921da1d5c9d0c8710fa94dae9b58074a6334c64039440d932210329cbc06702860b9496542d7a06201649cb8075006a0b5c852440b844e102a9cec0050fc21fc43ed875721d14d461599350a72f40c402c939191c625ac4c88005245318e443a4a1d93d62874914538d800a112c0a191db261e0acc9c690b1121725ac471890b26494e3650e89eb000a0acc16d90eb0c6e1fa4914422b80aa4d5c1159392a71718343f792e2a70b49a433e90d9270718349bfc4df21d14c3e0a1930ea6bf050c8ed82db21d613dc61e5357806a01d29a3c4f5081d4cb6002806b09a643149a590e8937f015c9968143218926b627e8559135a28844df532d80ae015486290b1261f0b648ed52f9901643b2967c63926654a9632d9396a4db1ab42bb50e390a21bca4fbc8e3259e19ea4dbd2cf11c512a6393923885af001421b83db09aa481486c803924d9004694b8074800b438c4db938b2062438c0028423002206849dd4011936e438c2548005002242c4034937f2549004616b8011136e438c2548005058a43ac4fb92a5a1c211049e749f785ae0acc4db90e30952193c00284230a0e1f6c2f7938285af004402b89b721c612a43278005084627dc98693c50d421a7c87490d90c1217bc30f83d9088243948708011027626dc87184a90c9e3cb43a2874f21ce0b5c32086a721d6060c3a989370bd225ac4ee523580d24dfa4fbd0e3039e26da4fac3e300d2144c210401180224312386c6a70e1a17a44fa8a2713ad004681889b721c64e2c254806b21c6193c4db9235216201540028423038e4c348748143033a0b6c87587530566066c10683e3084213b49e286a10d3e4e4486c872b0e3a187c1ec90e721ca18f4353870d13ea27dc5138a1713ae24140084a1580c24be24fdc58d09c926de50a90c5219e12a400290e32062015c0d489fb136e01a485882b7254a43ac32293ad21c213dc22084eb25f24ee2952d0e326ae27ea4dbc9fb2062285486290cf21c612a432783e3000a108c7968f2b084213b49c785ad254a43a427590eb245e14343e290e10882436431189b7214a0ab41428c76936f012c20284db136d4a9687193a113f7285486290cf206212a487192a500d242c415b930f0c4243a44fd90eb05da1f9c64b49fb800a438c31190d90882438430f90e50bde433c8588a15218a0adc84881a900ae12a432785070faa21949bc813b0c82085c353818313f61c3a987d0cf206212a495280692162285486282b7212206a402b813b21c6193c00284230d321cac3a2874b21ce439432082170d4e4cb40c152a5942a4314867903121c612a432783e3000a108c21084ed271e4a9487484eb21d648bc870844121b24ec44da44eb8352015c32287e709d54a9625480050846438c327862127621a6250ac4a921c601ac9a98a14a47b167491e4a15a61e40c450a90e3000a12a4035864f08460f8c21084bf0952438c327800508460f8c035842121c2110486c86230b5a4a9250ad0e327422852987d35f142b40c450a90e10952438c002844121b207149e252a5894e157c23492a50809285687184a900d6433c327800508460f8c21084ed245e4dfc87590b1057601549e181c526a64f14350930f21ce43643a590e907b243943a987e711ff18f447f44a9a0622854254805121ba001487184350856438486c8827101e206c26a90cf21d643a485282ad0a6e0a149b98c7f218a13ec03390b0942b40c4254805121ba001487184350856438486c84d309aa43a48528a150ca2193486290eb26e64d1c8675373850a1f9c9334a15a1ba001421590d921c6188c2118a150d3127be51389ee942b4ec487144a9a1ba00142548a14936f11a42bb44a9a6be26da252c4a50ace12a29afd3ad21c54d7630c8774a4cf06a415c9267255526de9a389b6a6b7028c476ca2511d94d1e871800508464e124dbd0dd000a26dc50ad0e1086a40c24dbd03121ba285486290cf000a108c871842b0352436431184d521224d1c4db8698a68f191c032813b0e561d143a590e721ca085c3538181265b1c344fdc93712d627ea4dbc64d21d6134c85289b7219d284649b877512d6284250ad0e3000a108c0e2922b04821a824b1ca3912c60d024dbc2ad21d20a143f38c8491ff1a9c3d98a15143a289c4b589d7121600462f4801101c908ae48389f911bd01de15d84d300ee43a447f87530fce) (q (ReplayFast.packedGroup 6 0x4eb203bd0cf2062429401a819f000a110c86c843721ba112c87090b1045613b428390eb0c6e01da115c19f08460014818843721ba433c852844321b2112c87090b1265a0f8433084210cb2197487582ed03a20aec61a419fa062067c862805705be4294818829921c20b4c265819f218a08ac002863b13710b7e818829921c20b4c265819f218a08ac9ab88e312d613b49c4422b89da00143f087e90fde43ac87490ed0a261d5c858822b214a4c6c26f90d90c1e00e499f90e50c4e21443cd419f8996067c16984ed0532438481881c3271908ae3ab8005006a4d5c11580a911b6238c1598a2712d64b0c4be88f913d6439c31a82d721b20b7c872860b0e5a19ea16fc85125b609cc06042d787b2183c1f8419fa0624c7486784cb0532438481880050fea0b4c27685db033e144c875863709b2436416b88c113cd067e86784cb000a0a6487087f505a640c433090b107de43ac0cf841900d643140e8938f1b121f146b7419f85a6001414c90e1219e1fd4265903121620fbc87588e10cb2143428885db1e5a3cac4b08b1d0baa18d431d868121ce43143958227033e1f143e887290d661ac416f857721da0f3442b88aa963b001426c82d721b125864b0903091c3433c0028661028643140e8938f163a1f1458645dba19e0a648709031000a1fd416984ed214a4d5c9ca88e2899740c400282d309da43741ed863900b2103c4c38a2511b24c62169c29921c240c400282d30996481496590eb0c6e176c47080692656487486282b30276015c0c1893712d627ac9c248e18bb6001496590eb0c6e132c14c90e12062437402c9359131e27144f4926927164dfc86c45dba59643ac90282d30532438481890a525f6437499590c500ae132c00290310532438485292cb21d618dc9ab88e312d627ac33e907b0bb623844e2893505a6481497d90dd265643140c182b30bb2236c51388b900d200d407c80a7002a01ec848532b83864c3a97dc05926b24a449ab52cba40a0b4c81882dd2596429490e805100d243749c89318a5970b4c90282dd099640c400292cb21ba196403492fb246243a4862860d0c76015c33e89b726ad4b2e02c939126ad481685882d32596431426590310532438402a920526314c5e49e83b8a5bf117c98b5205800a18ec47188e112d627144f589350cfa4c8430690eb240a43a2965c29921c20b4c002866103864d7c86e845f09ea361a265c2d30532438481880050fc21fa43f790eb21d243b43ab84cb218a18ec02b92cb21620b7497d92c30cb2439c86e936121214b2e00287e921d61fbc87484cb218a015c902935700ea429401c84df21b1481600284cb218a18ec47188e112d627144c8893526120acc97d865921ba28761ed93468997196c16d92fa85a70a648709031000a433c3fa84cb218a18ec02b8a1d05a5438e9e1892c943b001487089b989b2436416b896193d214c64e288e10001136601c931124d10b4e81884cb218a015c002863b05a60a6487090cf0fea42949ab88e1138a24d495590eb0cb22872265d031263a40c498c800512c2198414c82d321c601a41f1865d0842118487090cf0fea238c4b5800521d618dc4f5867d0c1a43a433f872b2672439430489b91e5a3cac87683d710a2136426583f50a621bcc2dc86ad115e16cc2bb50e38532438481890cf000a42c402a83ef21d62584862863b26cd0fbe27b83ee92c340c400080050cc20a64169806b07c6197421084610286438486787f51e5a3cac47188e112d627144f58961143a175431a868121ce1cac113849f093a4b2c159932b0616275c876880121d20a1448590a4943b23844e2896111c625ac4f580050cfa4ce4304860d21ca43a43ab90ed100221443ed93510f35275e99d87d49217136c96f42d7800a4e0c33e42d38532438481890cf000a198486e845f05a642c448590eb05ae4d22485c059000a1fd4171d35909e64f344c342d7a72e1292169d0dd0532438427a9386853340c400282d705a613b4283850921d642c41f790cf05320b8c352c2b3058a43140e193d48533001481882d309da0b5c28390eb0a1242c41f790cf1e5a3cac3f087e321da43a414c90c526420b144968933144a27e446c890726490a661e9814300d619740e191db03360b44112829906550fbe3f582bb05c7242c31b8a1c85a70b5c81882e305a6015c4df81c321890b4e17182d72062001416990b107de438c4eb90eb0c6e1a940348005243a0acc16c90c50276060c49b896b13d6481433e50e387de40c400289d721d61f8c87484d70d49275e1f782d705a642c403482e320620b7490e86a5a6ae42921f7c2d705a642c403482e32062001446d88e311c24e74513896b138a43144eb897d13d624d409d863b03060acc90e90a5006a4ea4875936b000a1e843f190ed21d24ee400283d90c1e0fbc2f4867b08e61a9439586bb21ca189c87153a9800a19644fa92fb08a243a486c860d273d4dae9dd867c85a74dac171800511c2271449a939d218a04ec31d932103024c2487582b310261f6499582d321cd4e7646d8a2712fa0b5c1f19031000a01ac32e842108a243649aac3d90c1e4d52171c2e3263a40c2171d0cf05c64dae9b5903085c740c4171931d80a64242171c2d707c6001447188e112d627144f5893505c601a49ce90eb0c6e1fac955931d218a1974210539d800a) (ReplayFast.packedGroup 6 0x15c9334a25828647ea510c845230d28661ba91aa942f10cc9c544eb857213aa501c05726e527e630f92b293db0f8499349df80ca4dc24eec3db2629276e03293e693b30edc97742298e8e08a24e8c1392465273e41b9256938b20fc93249c38b424962086c0fd0219046607f8118823b03fc08e484f906e213a0aac13902a9043e07e810e822303f408843eb87b20faa1f6c3d907d90fce1ec83f293830bd48d8411b81fe046a0c2c13b030905fe09d817e881f0f6c207418182760602434c83910d121be41c886e90d720e443548679072219a4dec837235125e641b91ca909720dc425484d906e2132436c83910d925664bc8958923f25e448f491592f224524b3c9d112cd268e4e889ce92d727444d148c792d6231a47ac96b11e923ae4b588ea91c725ac47148c3938a230a4c7c9c5131d24264e289089343280c4d049959406265249dca03127519265108648932728844c9494f9442253a49cca21127125965168964917f28b445f499f945a267a354ca390d51266651c899892a328e44a849bb93f22862465ca171195269650b89a491cf289c47348b5944a22d2354c9ed0d5119264ef86488bd327742f449a793b617a24cdc9d90bd115664e18558933326ec2ac4967938215624b2c9bd0ab112f64d384bc88cf266c23348cb9332119a1a0c967068122fe4b28340808f232c0234015917e005245ec8bd002922d645a80149187230c00a48c7918e00522fec5fd0de9080602f8200963b01949be4a7782824b824fac8432579054e30b815293d721048f549bf80ca4a9a4dcc5ab25d1218641f8860931706c49354987908249224bec067246125de3289236816f041405b476190861d820f5c14503d521e6420887890fb210443e487f908221fa0cdc143033506660a18198822b040408a4171828205c20b7c14102dd05ae0a0816a82db05040b641978286065a35ac8450d69217e41f885e90bb20fc42e485b907e216a210c3e3084109c60a3827082d305040b4412182060482431c83f10c525861bb919c880b0f8420240e380ce038a254c5b3095124de32c89f4925b019c9bd4907875a497a47cc84124c523c603591e891c30f8490748c18b2646da204c63907b64cdc20448b990aa22ba0c1c63b0276044c0c146a58abe129a332d3a3265d176e39686768a37018409d939325ee4bf2288c43f05ad143603d80a289b318dc089932083c30ea40f044cb92d624da20cc1ab25f1102e234849687e3194c9d043efa52a19ea1e5c5af24710b7e32986ab0c0d0a5e0d5934a845706ac3f592ab02274a5433e40e382860b948fc40a5a66219ea03bc56d0a3d0016002903100ee06840da90cf014a01644df90dc814b00148188077035a43140da90cf03420294987806b033e038c08984bf0b5a1462089c22b214a01dc0d09031000a06d486781ad218a0294035819f21d6038c87087e9261e42c427b844b028619748ed82b31e563cb40ce83e30cc21084230804b052e044c06980a727c508ae03b81a1206200140da90cf035a4314052806b033e43ac07190e10fd24c3c85884f70896050c8ed82b327c9038e002903100ee06b486281a1014a01ac32e81b5219e3cac796819d0796038c14b93430655038e002903100ee06b486281a102860294035865d0336424410681b5219e476c159930f21620f8c85280a901c6108c21084ed01ca241c4fc88f32749038e818800500ee06d486781a1035a4314052930f216202a401a90910456289c45c80e321b2114453d8a77261641ea115c03511b601c2071c0050c1e0f64818803524110296071800521ba18e41ed9031086e0294276840f1316285c4788987144a236403b81ad218a06d486781a10456019c28d909100e20b7c00182d3841a028a115c005206201dc0d690c5036a433c0d0819f2762146a071c0e3214a001486e863907b640c421b80a509da103c4c38a2511b201c401c936881c740c40028077035a43140da90cf01c64ecc85840a5800a40c486e843700ee06b48628143036a433c0d0822b05b2019c0cb840b1316285c4788005206201dc0d690c50342019c0a181b5219e0b640cb9091041a008c08b80a48457001481890dd086e198485882d32162038c85284d504550b7e0a182db0cb60662115d031000a42c486e84370cc21174657822b09f643aa169d2df21c1089623484a0833b050c0ce819b05a20892071c0052062437403b81ad218a050c0da90cf0342038c87582db0cb64f040cc40e3800a40c421b84fb01c508ae002903100ee06b48628143036a433c0d08f2d1e56204c9d5419f82864a9203bd031000a067c2118443086e112c86c90dd21c20f8403b805100ae015486290b10cba4c0203bd031000a067c22190d90896438426a8077206200140cf844b21c210dc86e8423045614248768825269908ae81890a5006a01dc002819f0896438421b90dd216202a411584ed0a0e43ac35280e5120e27e446f806e845740c40cf807704560bcc0029031089625da115c0050886436422590e1086e43742118665045643ac3f193ac84570f8432c842100d64244862822b053324b451288d900dd08ae09d87e103060604159821726f21f6203bd031000a067c22190d90896438426a819f084640c4002844321b210dc86e844b21c2433c1f090a500ee142403484210cb2197487590c526e6)))) (q (q (ReplayFast.packedGroup 6 0x42348be806d20e2014c9d5467f8066014c03941bf85ae45420ced17d014e45ec9e0819d22e64efc17789e927610676838917d00da06fc88c8057275242340ce90a0837f029c8bd917d27824efc17789e9275245f4053917b0c6a01b48ce867b0cfe4544304860d0fea01348bf912f053a06fc0b753c18e6245a29dfd3a900da000483853bb89a645ca9dcc04d2767072414e816ea7634ea48be80a722f618d4036867b233a18349b59150a75b21d48af53aba2d200cc31a873113ef27dc03953a9814e45ec9d2d0710a0b11248b445038a0a140c2bb53a387a644ba9d0c2172639029631a80a4a727188c9c2538f839a189414d816ea6c30a0c9b0537b8c42205434c40a780da45f49c7908d014e071488c864127254dae269917e898f131c2bb52938c3a49f20cec64100664dea053c06d211a41c48b480a7033a45cc22392930c4645f49b8915f0c9e4dac34e53618c3605520cec0a703394a4e8b4908d20e2454424a843d26c1029e05390f522d2108c838908d00664e3c036917d00e6236c8ee81e1274245420f0c61d236d029e838908d006601b405381e10c66193c8af938f252641c20f0d1692746454405381e10c4a41c48468033271e01b423e807311b609348ee869b24fa18648c1881522fd4e8e05381e10c4a4234036917d20e24e8c9d293a188a6457c31fc63f27414e96126869ca747029c846806d20e218cc327915f274300cc95640a78846029c0ce9172a73b11ac35a53958c9e1a720f0c62520e24234019816d002e01348a8939522324e2c0f0539784ca0baa9cad17d0c8242349c7806d27274e4c46c919b0302085c850538ba71641c29c9d071272300cc037521fa43e0c2a9c7d07100a64282925d24b11b14e3615b8d6ea61b193c229930ca713188c8a853878c82015c9bdc21700e6480e94c8180833b484c8c1406da2fa01b40ce917b26f6480c846537b802e006c00c9071271a0684838921b11e643d40d7912ea6b711048b95203833a45ec018801703c244648388057240601c2915c64f104e115434f520391b223b4850907100ae0b4e03d821701450786838922b21420834029807b00e24d6c46c419d806241c40d990f5009a454430790710886428402993be80db06848be90712012401484682d300da43d40ce917b035a06d421b9119225e4e1c8af419d80da43d40d0907120124014901912f035244640f0806b0339480e0d088f3a0e2029c8b98827271e06769bd915e814f41c4223916880db41c40368423211a06848049005036606940d7917b223244bc0a18651125a4284860807b2712457c1f1806b27aa06740cd90c505660d1c10684ed0b5a028c479938f0562209c0728519014e15b4901538fa0e24f149c6d151271710f48b45389a0e24dee218916885a741c401981a1201240149bd915f2142014c03888db11b2239c47682d322f606b40da81b3223244bc87a938780d619740ce8205840a0a540b442d3a0e201ec029938721ea069488c806b05a648aa9c3d07100660684312816d03da0254239938522a211f48b4538588a610129c1c82323054dfe9979150a6fb19740cd537ba6e241c29bcc16f02da0a549b9c1ff06c14dc631f805900664da443a536b8e9e460a9b4d29100e14d9e45a88e501294d8623e8d84a6bf018415b92b0a6a309941d482eaa69b18940b6528b897e4a2a9a5c58d081523264c288c902a94d1e9258920a68b487c18753438c3a49cc8e7939e83c3194431293bd033605bc0f0816ca67f18c40b753358c6205b2996d39f22a14cae2d693aea64f01149cf51e3a3c6025298ec63b035a06024a9c9530595126e02b81ad26ad125624a855f09354c6e8ff84690ab6128298cc3ab05d528760318a1ca62b1dec3035313822e04d2987c753265e1ecc4dd8980a617250c1a053078b8225944e45301880e129297fc265054d4bf626f82a8a5f709b44fa52f983d2181a351c5650ada129a26ec4dd0d454bde2b5857509454bbe31c860f26694ba62da8120a57b4af44f152e199b2149466452df822e4b2e2dc8134a587192c30f873d0d354afe31084e0a57b47741f551f988f649ba1f6d1f90971010e02183eca5671d1494452a788d21242952c3ad06c149ae30587330ced10660308418a4cf0a7c27052659332243226cc60f09b1498e92b8680a4bf036445d40a590ea1cc405252598eae20041f8525793c2492e93c89bea493182c399867aa473183c3fa8182a46f16348ff523388d24982918c60d0fe219f2874c03f21d148762da83ab024122f645e80a2a42720848ed520fa33605fa904c2b721d90a463268803052122f698188bca40b16348fdc4e30ada124a8fcc9a512fd1a0634085d50cfd47ae03d88baa3d318a420550318fd640c28edc74f0d41472e2db812088db11b40404f279e4e3ca42bb51bd875246f28dbc47d24f946c640d84e8a357149465751a9a31a046a8cec60f0cf5461e32a8420a1db26fc875d345163943a623e926ea1cf18a420250e58d1e203c40d87610c0d43862b2856d094524c60518931030143761138657033542962ad90a4a1b316a437e48fb91f60052867c65d084143163278420a163026c45d50a58abe128a848c65b257d06760e1819ca0f7110490950318c764c1a796c05725fd3cae21b9312947320dc925422b8c7608aa4ebc65313ad28b631f9360944f) (q (ReplayFast.packedGroup 6 0x1d8c15550a181720ab2846c70720e1420e37391dea0fb28cc4d185bca0e3471c436503d8d8e26f497281f68683096c0ba83412053252c10c50258a4a171280fc39f10d640268c5811ca00f12fc2705003a382212a264c4c90aed26de3d7886a935f0e644b5c7a510d5255e3288198925726bc52048f392d628ca3adc62f02d51ace1f484848a57012c873451d81aa1e7417544dba03e41f40d79082861f18940b542d585aa0c3c032806320490c3e16a903d00c240a216ac05500ae016485a42b580ae10d432380752522103a10ac623274d06fe9b08283243d042e3108623229d029e0229361239e4cba048c63b00ae4c74958825b072a08744a5834080db00e4008932e808741c40539119008601b40d28091009243d2036c043021641c4850805300da454401c807311b64774997917f037e1aca0e6c63b0fea49a20dfc06d22a2010c30e860f21ea45ec0e582d0821701b49c591508187258c49f81fa8123010c053911920e206940d481ad21ea44bc9c7917a80db423402180a722324284838806d22f606b431d84df22fe1834048917308961fbc33f89b70cf9024626a804280db428483880330086029c88c805309aa45cc036915f0c8e10d4048936905a9024602186230096101426d84970c46010c0258469080901b6311804300964e1423480430c46012c26d84972709010e053911920e24284029806d215a00d40df912f035201bc46d88d911be14ac8ee88ed12be430402185d50c66191c31d915f22f648d48b9809122a2188c229908d00f61d1405189b50d3a05ec3f081cb06160a0487a4091806a11049cf4043a14241c402980a7223242b401a81bf225e06a403788db23ba02448a89169087a010c23e908c812342b4053911920e200d485081bf225e06a4029806f11b202448bd80c321ea236c903806d0e8a4d848bf864b24f21472061c62300da1d143259071006a014c03788d924f2072c16a869c8123029c88c81bf225e41c48508053215a00d40d4806f11b2466c95882b50302085410782ef13d2237c4af88db240e262c87a875b22a2013431891690892030c0e6830f0cfa09cc2ec809102e1030e85090ad037e44bc053911920e206a4029803500de23648cd92b111b60bd415a8181042a083c90a9003200e4234061810b12c614423add169037e44bc83890ad006a029c88c81a92142014c03788db23ba43a4846452b91b24f4c8cd88db02764d7c15b80a90bbe05fc858934e839b1fc43fa81cc812341c48568035014e44640df912f03524284029806f11be474c46c88ed24f2236c473813b2006401c0f6908d00f6025404888bb08e611f423b847f021602b48a8896911c2156421189bf0142457c2d1859f08a214ac8b9451192da0efa0e6d3bb22fd06fe85681cd22f6029c88c81bf22e641c4225849b006a236c8ee851122a223cc8c183d3039a45ec0539119214241c402981bf22e6112c24d803511b64774288915105de27a431d81ad0cfa1f843f7917f0c5a1d6c9dc90f48eb718ec46c919b25620acc46d920705af24ac0aa41bf839a45ec05391190c7641c40d680352142014c9d2807311b6236417791dd242a466c4f492b1056606fc05482d722a21d6c479c6090c22183487a93b922fd1d6e33e87e123060f4c9b5875b04e60a1c19181c921e91d6e8388035018106fe85081cd22f641c401a8053014e44640d693a500e618ec9b2915f00da236c8ee90c100d214248c38451037d14064ab8500839b029c88c9071039a43d40d280352142014c03781cf11e601b43a288d924f2236c8ee80a722321d6c4df915e8eb741c401a875b0c12188c996475b80da192c944869d103a114c9bf917e839b01b431281cd0e8a1d6a4fbc049271d25de30e93268eb74e0c94446b3a0e200e426b935b273d17861b0875b04e1147616a937b23050b56838805305a914164af830a85ab114c21193ac85a3012431782a502dd08164b783bc83ff18444fb40a780da195c85090712012401411380a70342066c0cc8021002e14143a2917b036a06cc89790f505aa0b44102836103fe1acc0f5450580da089c32b81a1033601ac8af819920e214742f687290b660eb443e85e122f61414312862321ea45440d78037225e0f4c12b81ed22d2423423e807b23c607822f0c06d044e195c0d0819b002e06648389009200a06d40d9912f21ea0b441e9820526e6095a28ec06d044e195c0d0819b00ce01ac00b819920e24024802851d22f606d40d9912f21ea0b5416893788a3b457c1ed90c1034241c40298505211a00cc03d84dd80e2236c46c927911da21d428e80a10bc2497a053c06d0cae4284053917b26a607143a2806b00ce457c860850509ba236c46c91dd240e49e44bb915f20e2428402988750a3a175427a917308ae4dbc8a8497780da195c11381c503321d1483889770d3a43d430485ed0c4200dc93981550e5245fc0f685b3075a0a0c12b93a310f91416838842308564e2434e40a7a14241c4053850509bb41c433f908c833b00dc03a40a780da089c32b90712142014c46c9279014e43d40de819c814f01b483890a100a600dc46d920722fa44bc9b0917f131642b4053915f2012401424f849d09b9029e46c9279014e41c28bed07111b249e403682270cae070c0cec19b00d6457c053c437245101b685080a722f6067487a86112752) (ReplayFast.packedGroup 6 0x6d40d48f509ee306c40da8e869eab3a8c0d78f309e6b1d2c328944c96e304140838b6d16e200ba788c81127b13bd63a5861f0ded3b6e3a5861f27293b261a485630df21bdc313885e9d4f081c9df409f813e3f2a6b8c1c501c524c62b8856309c50b8e3f682e291d3024c47488dc8bab0414083814300d600ba26ec101020650ba14dd0dd094d027e764809f1db505fe0d28072813f027c753410b80d6128a04fc5750ad6129c0bf8f71013e00cc03d810b053606840de81c50cfe3cd47f688db23ba481c0f0936113163e5c7ff84df1de90a6e113805321ba4df40338fb51e220f6c26e417f813e15d42b584a7038615d42b5822726fa128a04fc03300a601ec2ba8563092e3d5409d85d51e22027c0d4945d034a3dc479a89f70c4a3bd40bf80a9117a0f6c1ec8fb505363e5a04fcf5500a601ec4988ffb021619fc94c809e821715d42b18497084610c4224843d088e3ed47f68f971fba188c9c28017230e1d1429b89b4813f01ec0298f5512623fec2ea8f11027600cc2ba8563092e0d441ab867f11b6236417791dd240e49e404f89e9137e3ed432a900b25624c242ef86451fda22ec02187450152401477a8f7105ce042c79a81cb042a35c423e8f96821715d42b1849703c24d847cb810b00964e12805c20d006615d42b1849705660adc0bd82c51ee2010c8028fed21d23e5c14d8f3528c21844395867d20161f8499e429b8ac615c40e488e1009a18c4228816fa76605bc14d84e4a00b19543a281cf1022085434d8f970c1246da2eacf550066014c98194650cfe236c46c91dd24f226fc7da85d523364ac415994628bab175431d86451fda401449b8453236e3e5aa32c4310892111c7da8fed246a3f72a31c8d924f2041408189bf1f6a01a40794931842e190449853039eaa00cc029807b0aea15ac0d081a928ba06947b88f350c4a05fc051930311ba129c32587450d3a108c038417f8342085c7fd87452512208c805409f827623b48cd818102fe027c2ef80d7116951860d284490c7607faa2fc5a5023951767aa81ad1fd9516e30581ad0cf551662c283771099515e8c783bca6fb01ac9be5455928625caa29c74128a315d42b584a68c7f10c431f544f804a009c325943a91f723ec060543f8d56195c1a883570c3e50fc961929d0f720baaa26c61f0d39512e27a82b4a8930f8c25054478e921a6aa22c88310bd510e7cd8f75265e507480754418ef61d82a1fc143038e50ea80fc5a5203d50f61408c7aa877187c1ab85710d564b0c303881d10221d828f8d1f10de924964928094a8730c5415553e980924fa2a1bc8091d6d4f7e2ba856b0941017e02f93dea86b012c059543380b2103a933c1050202158c2b8926701a550c631b87e90cf950be2e883d5026950b602c942b835e01d29bbc1a900e941ee082810726ed186630c907a9acf0ae46b3542989e60ad2a11d42302a5509e0ab927ca84b120c221927ca84714c44944011802249f29fec59f27f950861c883bc938b163c1c089c4a83f033c190541d853a05aa370c08f021d1b5636a86e10c0d506e314862709c150662be88b710994e2644b9388a82f16c43e280ef0a31505644b83870b2e4fbc8ef877b2811504e1c682c712ab0ef44aa89708d6321143588576a82303443c884e6a81f03a4076802ea81b167441c80fd0afe2592a05c4bf0a6a138a9f4c2a527d1502636f86d30c0d501e3c187950c0d50162ce896b24761702a01c59b0b3a38fa4b5c39912d550068ec85c0882f1a1420b8458a7ff15b42b38518a7fb04740fed1f50b8107e60fe833103f14fee48993c30dfe12aa03bc5ad00ee12aa9fcc4bf0b5a104429a92f30a2e4bd63ce80d525e935562ce859f1aa94fde1d283b311614fd68a19067085645629f9c59111321e249f753f1883a1292914c83724514fbe1c3885ea7db165c9c453eb86ce4e2a9f4c62f02e14f9e1d893e58f7a16bc43e53e391161ef44f5507d8f7a12a24e7c57b20fa273a9f0c6e50921253e38d894ea45348a4426494f876221fa145c76906ea1b1c4248a2f1462253c4a1828aa7bb0eec9edc3c310d54f4e32d8198a79f15f44bc53cd86f6477a9e5d3d509494f2649b90cf05d14f1638393c3873e169443653c18ce21ffa9dfc62b02d94eee2c286c7274a213299dc5a9275d42b605c90ac8bef17dc99d53b98b022132061c1d501854ec64b1893f03ed4eb62d98986a75718ac0b553a98f7e21f2145c14b03ee0cfc14553a78e0e21a29d2c1d5145228c44a3894311a208640fb81a70e694e8e49b84a4a71f18bc315886292d716744b5538b83aa07ea9c4c38723bd4e0e2c089cea6ff222c38d92f0a6f3107c252537391324dae3c5885e80f3189c03c53698dfe21b29b2c47101011b8e46189a68daf1b8c36b8606a29f16848a7535b872621aa8b9c58b070a16ac44383ad23be21f443f86db22e545461c29150a69f0c041dd532d8e0e21b2962c46313314a4613282aaa4bf159c24b522992ce28ca90fc79d01aa0bb28f1d1a11099471e272856d092d460e1c2889922ff162c42f48f391e612128bec955123545462c59150a2f7195c0cc51738ca6490a8b4c91310d909ae13584c3016d457e46a8a22a2a32274841514f8f4621aa897c6710e75446635b884ca1eb056415450c1897e145a85ac7a504b605d443592c5059142c620d8606a15b))) (q (ReplayFast.packedGroup 6 0x491e1b986e0a017169480549b7873226da91cc5a91ee93ace1c08eb29d570ddc7554ea38b663a8a90ec5890815486e02292929e6b071479a51ed8b2e4e2210ac64f042927e6220938093bb19444fc406380c627728d1c36b234547a645b92709fbb16d47ee45d587c617528e5c04d266946de2cb93eea19f01ac8674a77809a29da16fc3a7130e0b7c43e50ad873e463448985a52016046c3ce80d50a3142362bd84b10b851b862c186e0a0f7160c1de893d0dc103360668114a02709940679438a01f28d446a9220a0170e7c435500586ee16144879191021a42b44b04fff830e4b624dbc5a1136d3fee2d583ad10f93fb61b383b89fc316948c6891302360aec4354fdd875e04827e1c59d0b813ebe8f484929f5316cc1d98881274612327cdd07d1f2f22cc6d24f918b3615fc2e04f8781de48727bac5890ba53dc6923811a9ec3244c43688690aaa0afc4b14f5985f60cb27aac4a70abe174a47dc07b007623ea7a8c5c11e7348ec4354f118726423276dc5b7076621f2764d24f0b853ace3c5885c9d5f1c6447c4eab8b0a043a751c7230f7621e274fc10f122a28d44264e998e3e181a46bc8d70239123e3dd9362891b0ecc8e54337891a123c2bb42cf8072183c90542cd859e0cdc1664e93806e18447954e8b80ae4c72743d1dd12ed176e30585da9d07188c229938500d6431473fc58d08d24a2a73dc1ab247139de31b87e30cf9383614381549a9b01940524d0183920aaa1f7c3d7116506061f781808227044c0c04b71856e060a5b7c78910bd28b60e78f109427284c7d78fa908723e1a509ca131f2210b47c54a13884e10947e149318c3a011449849f780ca28b24c6c0450c3a49ca4c1c027255124c693e91cf24e515c60e3922a89bb4ccc918435b8ad60d441ab85710ec2214443e410ba3da213204fc61f1046511a030c09f00c2042a187c85102d70f4c4554061930615ac030864f09ba1bfc2ba84a080c30184498816b1e821d2c30f81a10d36208c764416b86a2260c26e86ff12621d2c30f81a106b63a9c10380491d1e05ac4c6830f13ee1a6c18d822d04ad27de3a5861f13ed263630f82071d1e1d2c4c689f78bea49dc37b498d8c3e081c0b58e8f0e961a6c3c592770df1260e498874b0c3e06843268f110d363d044018ea700920c3a26ec9310e96187c0d08575069215ac2b184dd0d56192c961944d13063d0440e882310be1bcc251845323fd260e32586ab0e96187c1a4835702823a9c1038049003e05ac37a943b280e0aaa26ec93100c2187c26e81a11eb23ce47f0901303523a9c1038e8f1eea00c40b58f9b283a09cc220900f28861d4c3f28982926306842ba856b094e194486e8227004e019ca1f819880c31d2c30f81a100c2194434d8edb00c224c4741806726a65142498c1a100c219442ba856b12624f540cc8227095524c60d080d50c3e1d2c03086510d360d441ab943705d5018626e874b0c3e06842b18571126226340308f411d1e138a030ce831cfe02a474f8e8b00c204ec33081a1020215ac1a883570ae2040c1798f110a320bc475982c509ee34040728b6f1a9a240c1e88e0d06d20e441dc8973127606ec73d8e77008247aa4c6c9311d063a2c26e8e9f0e96187c0d0835b0ad60d441ab857114263d04788851905e23acc32282c509ee387c4c68b71289e3aac4408e250e0e08b46e7498d83421d2c30f8f111d661374018804b1d26263474c8e2125364aba498ce8b034224c44fb8f411427012475349f789ba1d2c30f81a1020a15ac2b881031e2227dc7598e870c8a3d441598a131d26499c4c68045002e03d427685150c9e1a6c74cc7e1103a4c3c7574a138566068430f8f111d6619144fb8e871d3e0414080804b1d46034c75792af04e6186c3a98775140e284c18a87b3136a13cc74c4f518ad615c408191f7004601a428a493189ba06842b1857112623a3c7a08ea309c93b6e4118eb69d4706842ba856b103a4c3496184a09d1f0134753493189ba24c2187c1a106920d5c7a082ab040e0c3a4c6c4dd1d3e068421184271db63a62085c09f021618ac0d08207131a507426e8ea7009a0a6e02484e6821706842ba856b1e62042c14d498d931a3a3c7a88f549d1f3a3c7b88ea2931b06847538f970342005c7f644dd834215d41a4856306ae13747b0862b1d4e081c024804d02d6124c155898d1fba3e5a4c6c74b1dea206c4c64f979f2e3a8c74581ab1d1d3f762ba8f6103423a9c00b856b05353d8626e81a10aea15ac7a08fdd1d1e3dc47b08ea29fbb068426e8f410aea15ac7ee8f611ea93f760d084dd1e8215d42b58f511ec33cd422a84a29e833f747438e8b03463a3a26ec1a109ba3d0430f922b289e4f7a7a0c1a109ba005c753810b8aea15ac0858f309e733d640d28f389d933d040d28f6089bb068408283490ac6041c7648ffb040e486ca0e927728a61be426e885e9ff73b240d083490ac63fec3a588270d421a6c22b85f520f649dc379804f09ba135c42f4ffb9e6206847f6d0dd28a13ed62ba84a69d9306842f585ed0c52187c31592771e62066c12084dd04663b22798cf311f6a3a8a7e5c7d105e1260e4c1935c9f2f3e5c7e54fdd9fba06bc0d48f1c9fbb3d140d28f209eab3db40d98f209ea306d47aa4f319fba3d440d28f309fbb06b40d98f1c9f973db40d68f449f6b3a2c0d38e869f2f) (q (ReplayFast.packedGroup 6 0x12fcac2c3f523dd560e31386f4ab03059c156557fa32e21b2abec1e726c955ee4688734aaf311bc9455577a5ca2122abac5af110140269e1839f0b4a4022aabc2a72aae05b2ab9c62b0de955c63d7886eaadf1c843928606aadb12fc29a858d07ea1382ab5c61f0d3617d437a40e781d6039c01755698b1a551a160c3990b4a402c160811aaacf1b8c426543b908650eaa22c3810f16511290cc58d243155961d985b71102558e2468513094955862cb810127da549c35588f8aabf0994969555d925613f2aadc3c32ab30d9c1df52d38f2e4b4a9a1c173268542c625384a508de42c2809c37f20252eb65d58bad005d519e3c8859128cd14762d2839f231a244c28e53a9875a4ea2aabc2a70c5e0aaaaaac79d0a3d554e1d582e8aaa301a407c553188d2129c3899530a70309949c05467819e551a8e2c2a90c56519a197c32f2389553e2c986e510c55536489900aaa9752040fd4f61873a251c7b046e38d6e4d2a0bdc393077d05e60bd81790dc50b261ca891312a20b244b1554983aa07d2aa3c537232555162d88120aa871efc1755541a3422582a6fc26529bd54fe23d921aaa7b1634248553b8cde1ceaa9cc5b5275d54de32c87d6aa6b1f449cb5533872a0e747135241a48201d2a96d48103e9410e1cd839d1ab940ee1d3952ca05b40ec81681b1208554c625387170c0e1b543168490aa5f15bc2b084e2aa5b224ca4655058c9654127b8c5a31ee1547638f951caa57015c95855298822145aa7ec14929f9549e41f8edb11f216dc32994aca8eb51d465153a7872a4e9aa92c29f0229548e44489c4a9e753cc64955218cae1ca2a8fc5b310fe21f438f93b8aa3b1c8ca03551b8ca21a6aa51c79d01aa528aa8cc3772349545e20984a4aa2b13143db877f28d1517636b945d0c0d544e07193beaa231c9c116550f91f24efc40688b2a3170e7c2d2918b27855436214905caa170994173544d86ee513274fc3770b0a3a7aa84c7430949541e944869b2a0b19344405503882216b425054cda99a411aa80c6ff094953fe34d92890c9a21eaa7ec0b9054d53ee32687d6a9f319bc39c4e998b663a8c74c887ea9ef168c1cf89b701be462aa7ac39d229d0a4e1498360a9e70bfc66954f1a20e411c0d790cca9df09943df82e8a9db20540e854eb8ca617dc3eb54e98f3a21baa73d17b27a621eaa72c7bf1db5538e9c28a34a9c316847d754df81de0baa9b1c59126c5537638c948aa9b716b41d687d1298153661d6948ca9af45eca6754d58b02120442654d380ce01daa68c5950815533e47884a4a99b40e40d3906ea9970ecc445948ca89b46944b080b92899471e2c691c6a9930cfc16354c799260bec61f4a258b6e0ecc51254c586d6212aa61c7d11101530638c8880a8eb51d466954bf8f1652f644b91b6a9770da41b38cf4a9731bfc9d753a78f4a4e9a164c2c910d152de2d690cea6330df498c82a6a96b4fac1b391d729394de63929379005d52ce0f4945ca96311bc38f86b4a95f104422d54ada35e490aa46c719291952ae2d993aea9531b9443054a78f3a4efaa52c4110949528e805918ba316046a28ed00b0a3a046aa50c5b5293f1c749d7549d92de0efaa2dc14728b5526e38d88f8a9330bec5b954938726524aa4bc84503ca0d82a4ac37d02c61e3c1544f619ec20862a49ca29146a3f848ca54918f7e51baa47c6c703aa07daa46c5b310fd522e44592f0a91309644b142c9867e084416453a3a7463e5aa42c58506ee52140865487a22242f415b9128a90b28dc4b05483a7d652064a18910a8ff019c0cd547d818a032c017547b99a60bf46495479927a0efa9efc58d27bd51de8c783bea5a70dfc9695475860e30faa39c38f07223522512ca2500ce0482a38c1d306c151be2d9887ca8db331c06f8c24a8d70d541a382a8a8d309a43b0546785520aac024816ca8cb23444b94b3596662cd43034db78d8e36daa31c2690efe48faa30c5810b0a34721e5c7bd0795517623786b4a8b7099c01754538f1e20aaa28c58d07ea4dc69b884e0a89f165408a544d8ec60aba9dcc7cf2771512632c87daa5f346e497c8360a88f09641aa82c902e608b2a21c391071a353aa1fc38f071a3742a1dc26906c150e61f083e308b150de2c08baaa85f17bc2f587daa85b4c64157541d86c246e40f28606a8330f94a2453ef80ce2892014c02901f14f7e1fa8490851f0a3c1b053bf8b6e0ecc44053b98f92181a9d9c88b1b494cd62a19334a7471efc25453a1871a22da9cac96101721d8c27353898b4604729c2c8d5077d4e061d58360a6ef037c2d1811aa6e315b42485363819e04529a9c6c527714d0e37f8218a66b0fd42735333882a1292996c607261a064c174531d84ca43d298cc35504154c3e149820aa61b1ee43e18606a6131c4c38b8606a607099498c52ef8b5a129a81ec377207948f641c923c859f10a41674d4d885e3532187c74d061d4b6631d945aa55f0daca0c52a980ae4dda94dc4352859029621780a49cf710fc73d529388524bba809c79120253ebe1ce932c9d0711a47d745db8c6a176a2eac5d51d0539de3068e769c1b186c706428b860a0a2a0e6c1ab039943d61be90f48937112c24d527188624dc2933c0572741078601e81e0a35701149a1483d8a5246aa354c83d0d5112f61ef84bc83bf04f40ef48cb87ba232a233c3dd08cd) (ReplayFast.packedGroup 6 0x2104011946d216a0dec0b447dd849e09dc6d285b3130e1c7c09483a7109e539c43e884127ca0f34011946d0f3a56a44a2816987a23c1485990270fba06940b490ae928b34ec6ba963f1b31213e1248cd1049e09dc2d993a9187e4eec1bd90b4822336fc6f28d311c062f6c5ec8e6d03aa0e6ca478607106e1b1c2c2894512864ec41e08a31109e09fc088808f1cc20ff491b53bb849e09dc2d989870e3e1c8c66893a9074e21f461f8841216a347668e91b90b1e52b2145cda11bce0a2c6f250b599a633541458c5684e3040c13881209acb55ec51f4079a36e01e49f643418c4e1bda13bc12d190209dc094824f049208f41a08cd087330bdc85a4341aa66335c1a08ce71a0633d41cc8cfa8683359463688392c7a1c1c62b836f03aa0d046494d659a7635846b283991ae909de13b8c80a5131c1c1b993ba84ef09dc12795b319a2092411e9631187e59446044d1d8ac6577c030493f8b1e496c42f427799ae08f41248129049e33449448ce719f633d467685a503aa052c1b696351a660dec68e81f704ee24fab1acced19ea052c1459635062e34c2944ccd1047a0924127965306f61d6c61f8c5718da052c38390d7062e334c33890f9251243cab29ccd1047a09241278c3f2ca3315c6368cd5029640f60ea903cac6b1b1cb1a564f9812324c62b81d506de03fc1ca825b106e1614363896327622434514884f050e4692b14cfaf23824d4a437cc93073231b208cd18d12a2258c08c820f058d0e6638385a501fe096c1cc88392c3e075451d891910dd25268e0884c90df2524437962904311f7600c801b03d61f72701ce03029636faad4d5a9187d5936a3690b8ac970404b2555b3ab6630faa36d46d1925592e2cb94acaac318bc3cd4def8c0e007c0b8427184e20d826b5cdef1aea35ac17a8d7ea1db0ecc0808841070e46e4ab042e1886e43b2138c2e104e125561c68954a9ff1894a7f56498b5e21fab23c147005a009407a82f0ac8b1bb43c3885cac870d0c42f4271816a1d7c13856418f3a58fe12d917d872e45f2b1ec0fd01fe339ab1dd197136d57168d08a2aa58f037c96341f581fa57140fa8110ac730e0ca2752c38b220e0c0665289a5864a24310885caae30e64ab856378b624ca2b1ad1312756435aadfc36d03de0a0c13a95be8eb71d6c9d5885cac671f1407a563186f62dbab0ec6c72c3958be1b2828ca3471b1c8d146418c76190439a562d92da5562b15c5ad215958a6162811aac4f040473f562586d62132724c47b1c91588e3db84c50a2958862c8928a8ebb19643ae4e27872e0e7c713561f83aa0db445f561d8ed22122427c371109d528e1c38b6e9fff0ea40c3839f0b4a3ffca5182e8ac3746444249619a3ae22fc13e81f6ac2f1b1c1ba91911cd258562a7884c9cd307541ba883723ae22fc13a948e9cbf36dc7318dc10d9239a26dbce5f0d8a36da72fce5f1b79584e1c2877b10bd58468c795aeac1f0e141b0560d86320ba2ad8d5b12349255617a8954ac170eb42d996050e3e2202331c7050cc61ce2b04c6db0dda4ee2a93c3b31082040c8dc952723bd57be3de95eeac0f1efc44055278db6549ab02c5b30c0e4ee43918880ac070bd4ad7560184da0ba2352c55b0d4955fe1c9957ea827096ca0955ffabe621b2a09c2f5282509be421826f06c157f61ab89f4abf70d94af555f986d20efaab8c5a12ae157de208845eab9746944b080b92b9557d62d895eeabe70ddc51d8a43232b56ac8ca4b6f8b1e2dbaa38d47112c557c631d92b0abdf14dc99455ed859228a2adcd5b912d957ae1c995e986060ef2af3c2c5201557964b68913229d578e1c683931c4d578648995e12785577624785932bb939962d18e64abc31bfc11655df8d6e4f32aeec6eb2bb71e1c42d54c3875a530a98ac59310c2217c36c86eb26291dae51d900a8ecb1d943b585e8abb3193c30355d78b261b9420555d58f12216aa72c8851d5d4c2e44194e484ef244c7d741f5850209dc98581f4ab8b0db4ae255d3a71652043704d1d8d6e1b244308d1caba34e9c6495533aa6637441cc8de8ab9f4ddc69255cd911e21f2ae5c7632a8d52461d69490ab930eb43df888f28dd56ae1bb95aaab8b2434488896312865712ae3c1730431571619f827503e9570e4478da4a58f0e643d792c7136d570605d80bd118d56fe4b48a35109147c631391f0ab7b09b4addc77d13e956e68c6945e843f1da433891372a8244b210dc21f0672086aadbc72f109956d6ac2856d24c14f2607593c8ab6732041828cd292ab25544e055b1850e25823c6c78d106556be1c683bca6ef0e5c9bb55ad921e043299fc04d267d56ae4879191234a0a144b0517d81be168c165917d023556a664982f719015506310879a9c1f0dac6f9d541077137be6f98def0602383a6f9c2f705f637caaa6c78d0c0d1de6aa6896c8ee71de42eb8772ab4f0d9c0fb4d019a020abaad2c61102a9568e1b381faab430e048e28862ab3f0f5c4e2559d855601241544fe187323f84486559b8b4a0e7c08d559987021e5c2c78862ab2f0e7c7f0545f873e517a8f7c3ff01a247baacac58d093215b4274547ba8f6328a16ed3bf05ba1232ac9c1ab208d397e3668e5eab2316dc236c4690e4e129a0f3c1e708d9531ea638ca2a1431d8c850558f8b5a331aac6c6250c420ab2ac5c4112b1316b486055878a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e418a90ee851f1d1c1298241019235f41948825101a206444b874f0e9a0a8c35184a507c65a0c352832905e616e420581352226040c2da84a708c611bc23881eb051e59bc05c93b70716047c9ff86e108c210544398cf9065a25bc487810d148e3432439ca711a191b86889887319f20cb4b33896f121e464408686e117f212b49c18d1690e7444c6548d052806300441b80fd13da4694486890f122626644e4886b09de170c71784ad1c6d1b8668d85231a1d0a3e2dc81350b6a129c238846f03d6444cb4194cf05e60a3c81986e12bee2f6cb3085c08dc3444c3708cf910e60cb492889750b3a268c68c8d97095a1712147c5b9026a040c88982f3051e047c9ff8bdb0b8216742cd94031b7638925edc9c913a6464446a832d17b536061b493169afb0f54064426f820a09ba064c24d0e8e03226bdc59d2cca17026afc5092cf9032612082530e9e1d3412a82a32b3235d406449cf9972148c66740c98b7222b4352840b026a03244e786a50d4612941f185b5094e11c420a846126fa472c8168cef1a1b1e441fd8da709c933be55c8b15160e2c3caab8b20939f16e42a188ac90e70e4c1c7838d1ba503262dc81350b6a129c45684a526fa1a8c3528e4701911b866c18d811abe35ec6be859d139d032643980b901921b844178e112cd51b8688985210a6e4f24aa892e9069a0d0c1c586e119f249442ce859b1c4a36ec17d8d9a8dc3444ca0185c1138e2724489890f19de343437089b71c79391e2dc8791115938fe82a843b20d5382e1b9810e9a0b38d42918e3e99df46448028d05270633ba686cd0d1c8e36c48d246e18dc2382a6d8c3731b614c5e98b810ead0f15a4251568589a60aaa51bca3727054b5e03392d6ad0715a42b984a6ad0327242e1567f8b5a145ab3ec069084159ee14a85c2acf319743035677a5de1082a2ec60703ca51729e4c26507564f24a85567586d2494a3c2c785055121ce2b6855f10e559ce3a6959890e721cc27456718e8e129ab37c56d0abe1392b36c45109d159aeb2f893725d159a61c08862a32f465c5204f399e72170ab33ccf9077e494c4b7859d0b36243c8c48d2caccb45a44e349a98b8226a427f56638b3a4d6ab30c59d0b36366a68cce351b6a386c68c94491c95597e1a68343055159762ce839306ce494ab2dc59d0726494ab2cd24f0659595e2cb8862acab150c22f5653872648f2b28c5690ae612826d8c3771b61555e1c987dc84cf006c13380c92aad43beacc88ac84d309a4877564f888645029c0c103270158d63739598ac030da408755df86d605ea05bc37f28fa516c05b55d58b3a4942ae9c6210c4a0aa20aec15d00960ab267bc36906ce33daad9c39324a139761c98e6c9b770cb41c68975134617042cd8e5d1b761f74696507b86e641eaad4c381280e218a813c55b204d3d462ce8f50aaf70ae43f58d78aa9b0dfca2d82ab05520504a3e44918b2a1242a9dc39f072e326a151c253054552b606a81fca1930e6c0fe50c38282050c0e849ed86e60ddc62e487391c20ab22bac405003a181a151cd75110a224c44587190b6616e49d791130e9e090412689ed21921c642d984a708e211bc2ba855f0ada1294a0c95170a6a105422881eb26fa16cc38c88851126222c09a93bf091a21cc9e382a301a20324150802f1b3340b452942a38e3216cc6cc84e921861d8c3cc82a30c0e40b4a5649ed8e3216cc9d78241049a432488992cb094a1054a8b85b3094e157c2b690d108de11c49be9419277e12349e38461205a0fec4f684e50192294c01749ed8ec627b4a56cb09163e52b4587541d87220efa708c8e11c214a961b492eca46f1e6415451138afa15fc2bd8d20a1df1e144fa50d1a396384627182a509c1369e064802e89a3188c27044c989a2132267fc37d28391b866d38cff1c220dd437050c99f524b2a69cc36906d634ac2928d38a18f243c92350c3875a1f24b00504b890636ca67cc36906ce0dac67c4873a06a21cc2839236852b47d408d41fd8b3e07f408d428f852a0a3a81ac84104ca4a92817c59b0b8140b681a9041205e069c0d9902ca08340d40da81ab205940be81781ad218540d681a9041034606bc8165041a20606948255035a1a243240d49034a06743bc81981a703664102819d033035a431a877d0ef20d606948895533987214a462154e386520aa2a56c38f1cd951261c687dca7770d9c1b58b3c939f12b44e753638afa531271dc57d0af638ea91bc881287651228cbc9a30b8542d68d0832ca1671ba4a6850af82ea4402813c55f094139b61b594e32989372e1cd83971b9539862cf839111ad380e1cd93fc816f0454017855d016d379662d852518a936662a39517094e12943ed856d08a21e14274483d907a332c2918cb49aeb0dfc9b14d1d93461712014c59b09f90086010802897b7313c6549383193d2f662ae876082330e6c07f81188efb1df4aa64945895e54ea427c4a70aee1304ab747dda48e24f4aac43278726465c8a7428b8b1e16cc922885b23be496c1a1872310fd09de2c795d4843f0e4c1c88d5c82d3023c36495d28223320409682490fba093c13b8da50b66261c38f8723025258f44278cd1074e21f4ad48327187e05a43e3828b06c60dec61289450222087c6f3428b987e30945ec894505152f661d3887d108234724a2d64f19a905a6ad483a729ce) (q (ReplayFast.packedGroup 6 0x204440188090fc20fcc332870320ee40e4827804505061dcc9b047039012200c40886090d1a1894311868f1a2a05341bf861f07e6416c332c4350882436c8aa91230fc200dc1418155037e248449382b3233628343b885dd227e24dc9ea910926be42ea2f1d2a102a90fce1f990730882454a1f9c7e107e610d42209123227e455486d8937006e42ec0df82b3056e4f5488443f38d8e1b1481c905b131a01148e7437f829a1a3c31186250d1a2044326880f10120dfc1f994610882109c86990390f8a068ca78906300d64ef21bfc14d0c46055e408880f101244aca779122829b055c30f868d10120dfc0a682771c6505361bf868f0c3e1a34404814d04ee362a0a6c80910221a34312861f06fe1c0c18090d70fc2202440788031022182434686250c3e188c68a837f0e06178c180912b029a188c408880310121f8489b86652245178e1809137224644c486b804502964e7c4bf898113e228343b785e30da212c4adc47038e0609dc6fd47039d6632da1bfcd1502ae1a3c311861f0c4a1a343048811100620241bf8c9d0e062e5c6b4918105f637aa5cbc7031012204434686250c3e188c34781571a2a32745cb8d6f05ea448c89890d70d8a1b1c4984b978e06345440488110d1a189430f86230d1e055c64e8301224644c486b86c5243625ec93c8b97172a441a5cbd3d527a6425c8928227040244ca5cac1a5209d1c0e68a8809101e200c408868d0c4a187c311868f02ae0dfc64e879d0f8a1efc6fb87031b1a0c0489886c52682392a381c79d1012200c40886090d1a189430f86230d1e34540ab837f193a1f143df8df706d60e4c6fe8d87172a2e5c180934f224644dc89890d712da1d9c36286b91226486c434897b0e0627526fec68d02ae32743ce8e489bef37f47248df686ff327413986090f3a46049a28c8d0f8a1efc1328caf1972525415483930b4231441bf886b0d8e300c51d919128b14d1617d8c38a303448c89890d70d8a1b1c02294269c9b51e48c44e49872616849ed95de9a2b1a2c3468cb310122044312868b0c461a3c68a83f31881358e8ae893727aa42fc15b91149a2b1a3c3458d630872109c620868b02ae345465282fb192a202440188110d1a189472487c504ca0aa4a01915a9ac72024407880310221894345861f0d1e055c13b91811c92345465286091c623254132949528c2358c8ba86cd268938c617d8c409a2b202440788110c4644ac89194ef0d1a1a2c0ab8e31101e188c72488031022189415680cf1012187c346868b04ee4604895912306d60ab405c94ef1a2a3934ad7893d2a3139369ee8e150f8a3932a77c441209d4f769ee8cdd0f7e32529eec79d072616849ee4e498d16392464154b3921e54628cbc59d232e4d6a724c68b02ae3294404880f1006204430f868d0c4a1a2c31194b3060244ac865912322623924adc54b38d1e1a2c620540386860d1449b90cf05cd46063458cda89b7161c27041579012200c345861f0c46055c26d503f834640fa882c59f0b8648ec80544db89b60924a018c5d280604b46078373047a125463981691985136ea018cda82af136c0ab91810c46187c34586250d1a2044401880f10120924a019341220a04cc72f510589ce02e48659461220a0fcca598e49aa7a10e472443f387e6416aa59c57d0b862724487951926e304b460551058b3e04a461350d3a1a640e40d1904ea1a753c482d90cf084e418a865c56d0abe138226dc1572302188c30f868b0c4a204426d504d8b0e1384822c5650ba5136e24a8249025a136c81bccbf18b2023c6055007a00e40dc82681a32089401e80381af0352432a803d0d3034a44120abc8091022189430f918129de2024407815710061a3430f8623200e52ca79cc59d1e714d062c69370a00f1b1c124934118a2315c291900718a936de2c684e087e7436c0d7912282af188c34586250d1a182440888031012549409986c70d8a055c1f94db38492314a1f9c2491b6d055e0ab84b3049236ca0abc005228e56e4022815707e556e6002916d050644a2a92d1810c3e1894408880929df41cc87b81af2261533e86787c527a952ce8c086251022203c4049461a25643c40d7906ca303202440188110c4a1a2c30f86230d1e518424a9180a68b43c48bb912b008a4d848e7d1cf07e546066208c3b0d8a0edc3f09181226243dc8a98283008a4d149b04773a5421dcaa30c68f1006187c404940318894d062c493410ba5401e2c69006a8070dec42e51e986ca1b1c8f451938b0e14cc8c9526da8361bcc422926ca79356e419653b786d63f0c7a889c913a6464446a939da98a1f9c1de5317943e5312964c36b0d8e478caac529b8f1659a2914c73711a227328d2c3031c2143be44182771db61b64aee50e58a52171244fc37b113e52a2835cd1d12e93a4e44d96309c8f225c13b4e3d8a861a1c22c4e378db24e72708d65920493836375879310c5374e1cf914e9b770d94af44db1907207549648fae9b4f166c29285c09b370dbc0864d83acee12926bec39d1ea103266ba80c89a3723541964d1986fe165ca9296689a2f0c54a7742cf80b20b3a687c1b31d250c3e40c830e9a1b00dc94d4d0586d236c25edc3852c8927b62be94608083010470648738e4252ca048c1ad01211b861b59228851f1a24872410b8afa042a064c24d1afa0324151874d051e) (ReplayFast.packedGroup 6 0xd641a982e70342210c42085171a2a0b5486990bf137e41dc3ef8a0d09da26044edc43708863e224c0cdfb1d350b5616a8843108226044ed8ea51d1a3ad474b82b70fae183c3f0818293b726044ed8a149303210c4208f0f1e323c2c7848a0d0fbe1f5c27687e1081e4cc44c049db856e28744ed84191f6528764218841126624d415882ef264a01d427680390fbe3e8250ac84310823d4c7a58f5f1e921f5c30780390fc23caa28bc2d503960d641a982e70342210431985171ea63a347818f4b1ebe10dc50a88d905de49e44f4840f143a48c42768f4f1eba20143ec4a15886e000228bc1cb0342145c3298ff51d6a3c647de843721c6106228bc63305aa072c1ac835305ce0684420865f142a0adc7428f0f1e1610dc28b87d9259e373a28bcf0b086e18cc2b4856f09da145c2078989131e47744f492311e2e134c9aa8f08942b18cc0e581a10ad215bc9588933126a0ac4177898f1b9a13b428b8e151f663c2c74d8a151dde4c9422184d51f1138560d0840f1bf610dc78789bf142a13547794dfb83423a947428429142a3a5c26a8e809b9b068431992b123362784499895f0bd6072c422883f10821f643f08dfb1b9a0834117823b0dea38548998ea51d5a3aa4712c60b0e5a19e270ac6330342385475293391d5138562f586331e5a38541854dfb8c6606847d98dfb24623f044008fba9bf73a6c2258dfb1f61373642087d90fc2068431992b12336278449a82ef1266257c15885eb0396373c6e6872b048e38948998ea5085e3a72899c1a1086e0c2c4df827314ed38960d086811d4a0c2c03a8e1584e600c40b84dcf9d0a3c3c21b92311e36200478b4dcd9b9a108c9044dcd90821f643f0883f1b9a373c7568ff1086e4c941868e191c92386a6e7c8410fb2373c71291331c35373e42087d90e0e38548998e1e9b9b21043ec8dcd1b9e44ce27a913310163f6c21b8ea0a2673fe421b8eb8a24b3e9c2158eb8a1a73ad47de842b1f4142fe7468f4b08563d2285ec83f1082174445450bb9e8e3c1c7b389df1efd41de77d8ea11f6210ac7c94efb9df63a5c21a8f889df7109c2208e9a9c473bf414b90189bdb28347118f031e963ba47ae82bb09f60a146f64e238fd60ae47118f171dc63c2c30682850ea6284458e4e238fd6106449989bb1c4613ec7dd82971ddd388e15c883f142a388c6f687b30ece3bea725cf850fd640726fec7e90fea3dfa6fdc80b1f8137de32c85130fbd362e7b380651e8d35c67a680651f59358e3f587e91ed53456422884302820f843188606972f184c23d83ea941b18e431d8f4a937f3ecc7ca842b1d492646307860d1f3d263625886c502152606307842925c5257631d867c92b7192c3a1869c830318ec0c0411987220d9412d83b9023225b2493c3930afa4eda3b9c70724791dc61c8859f24a517561c0858b26e5133617e95ae893f0e9cae6437f88d2485a0e0c0390c2a4e7a0aec809101e133424f869502ae2044401880f10121dc41bf815d038a44520aec95b088e0fcc493815d0382411a0aec4470846411c81c90cf0baa0a0c0ae804b23261dca4adc1c522210dfe407880907e620244078803124e0dfc24f895b039643c24adc809101e200c493837f093e256c22381cb0009256e404880f1006249c1bf849f039640e2493d17722da111c83b437f82ae20244078423126e249c15b849f03421f84141861b061625744ad92b923360dfa493d0bd217e111c8154773990612cc6404771901e2024332cfeb1fb2111c75c449f8846203c404849f299e0fca24fc809101e055c24f86650096200c408804d002e193438182ad08460fcc20384210f8a30cc61a95b91ac6111c83b828320710fce3b8877307e645723b9c435088e456a3b8d06d20d210b48314703a9e206a40d190388ccb203c40484cc866f0cdc8ad913f0872457224fc809101e127c266c4cd20b641b421c9068899b13342238441228d13368a5843d22c9127e211814d080a1634326869d0e96102a1f9c43122c90cde19b914b084a459219bc407085a0fca169cb1929322e220c4cb0d161e0bd4585415782ae2044404880f2256413c223912882af2044404904f1012204433290b900aa42140198071101e2024408912b0cca42e40ab912509ea01540c44157901220447c281571006114c38185d5220e055c0a684531012203c40188110cca42e438193930ee213342c680551f063e14842840b00660cdc03888d911da127c84b82d322651dc62c683e11f0627ecb378a790aca1d7435186ab26951c0e89b804b009a0ab485490d7050e31ea332c15710222024332912508a624da332c809102235c48838157102220249258665132226fa332c8eb212e44a4332908482ff00dc0bf4665806619fc03d81a1034a435c8e58e8f03da44c4240809482af20244089123101e44ac4019137209e27e44c288e30072055c33290b900aa01c2332c8091022448c407912b100644dc82789f9130a238c4bd92790072055c332869701c6441c02b80708ccb24dc8928703038a19923b7c64725451c0e0718665937e441a2eec439085a44fa1f9d147084e456a1bfc7750bba4d7a0a6c623101e20241f9914b1012203c1f9906d1012203c408868d029a0fcc895837f0d1e1894401803908561f848789177037e0acc6b143f386fe053468a868f0c46187c312868d0c12))) (q (ReplayFast.packedGroup 6 0x5043ae830b141a081c26c8a770e9a09cc7258f63144e4072506cf5700863f7c02b844b20610c2e2b4863102820f842b088450ae60d7c3ae834b06b213542698d0114ee081c7ab830b008514c60d082cf0cc2175c318804d07c221142b9835f069615a41a98561107e21041ac81410d6e28343ae82e90a621354228840509a6340453b8247048648744578e4b1056381472282f51c5114c668a86550ad218c40a083e10ac221142b9835f0eba182c3198d630fd6280c33c8f4f13d2112c2984d638c163d7c80a8fe700ae112c0c082171db9283630581a1059e175c68a86331e96280c7de86531f7228344f0919b24ce3b5a506cd150c66182c5018fbd0ca63ee496c8e2508961fc47d884d31f75280e3f5931f2735175e68a83e90e56136420c8f4b1f6e015c305872d1f72194c7de822b0896175c26a84d31dde280c7dd44199a2a18c41f088450ae60d7c2b4856102821d7432a8419202a1cb402144199a2a19541f484191ffa3d6c30580570456112c2eb84d509a63be4501901088331cb43988fcc86173bdc5019000859f3a447a382cf1eca34541858f670c9e19547b78f77141a345432a8f770c9e3dbc20c89e12336499c76a4a1d8fc6358c2698f7a883334543278f6f083211247b4430b8616072c7b7430b9d223d1c02b843706164b3c20c49bb806601ca20cd2d91ee613643a68f8486171cac26c8f730e663da2167c30b1ece072c7b78e9103420b3a185c845108605041f1830b1ede1894aec430b9e8e05040318e9100ae0c2c7bf864507c6068422184190caa3ddc4dd919d141b1cac39684d91ee526ee221803900ae4c4220cc6451d2200e40d0884510860504303862b02be3dcc4dd89e323ba47e47b4430b87c60684422857310860d7c2b48561108224dc28986590eba108c3ef87d50c121a3c15987e103063dba031c1a106a60d6417381cb00c63a447a38f6f1e0e015c31d830b1efe283450e8f651b9a183c4218841233a19f439587e109b2280420c8f729b9b27a41778a14943b3a440e58f6f141a015c422857306be15a42b0814107c218c43ae8f67259e34543298f770ad205041f08561108a15cc1af86310eba3d9c74881cb1ede283431d81a1108620fc6e68f7b143a056410395611ee61f8499c4dcd8c1a35347b44a1d8ad205041f08561108a15cc1af86310eba3d9c9f48eed006a512c2698f6a941b110c21b8f651ece196468a430b80c63a447a380571e0e072c7b781a106960d64990893523360bbc4f0830b141a112c2218f6b1eca1354b428a76941b39dc7bd93e926ae3bb2185c1cb00c63dbc7a381a11e0e4c848cd89e10c763a44103830b1ee6112492449bb908620fc30784430cfa39dc3f095611ef50c2e0e580631ede3d1c0d08f072642466c4f0892f23ba18ec74882071ee63b041858f65141a112c21b8f6b1ece134c4dd8f7b1eee1f8c7124a0d8c163d1c7839321233627843ce863b217619ec4dd84198e5a3dda185c0330c16509216ac48324f9018e16a841900c606840e58f53273624d417781cb1ea60a5e02b81a127223b1a031c2d506b20d4c1738063052e13641858f031eae0aec3968c9486170a5c3f586370832068402b939b126a466c17789e11c4a13640d093911d950a5e3f5841903421cac12382970d0211242218f4d1f1e283453b42978fd627844f389e92336257c177939b1e06015415d830b142a09cc53b8f4880c70b5420c835906a60b9c0d08297048e018c3d9cf5b0e8e3d8a031c0630fd618dc02b939b2062466c2258443086e27842eb86790c121ecc506c273144d1ece422884302821ecc53b8def0caa3e7214bc06309b228343058f13052e3d5a506c7eb0c6e19e44f0919b141a11249cd8dcd1eb5283650680570455283678182bb1929018e3f586370e5613645068f571e063d6c305873300aa373433e89e113d249e41778063142a28726e6c443086e28764dd8f4a941b1cac26c87eb0c6e015c955919b13c20a5c78a8f1326721ccc221843713763c2a26cc845107e136214bc057255624d417780010fd6289c1398057255624d41778a150892112c21b85d70f6626ec7ce84d509a63be414b90109377195468a8f8e8f671e742b4856f0a3e3e2426a84d31bd9175e7d88f931fc6195468a4419839606847528e8d1d0a18ec3f584190bae260475686551d36277c27d8dfb08663a822ebc1a12642466c4f0893313760ae43f5863b0cf2175c307860d0f663a5c75884f709a63a824c0c845107e1cac3968ea909b3081cab944198342345474b84d908763a7216ac1cb06b20d4c17381a11086210416a89811d4a3a347428eb50c76106432c919b1a2a1f7c3eb89e11d2e141c3f092691d4126061f188450ae6210c1af85690ac221040a089811ea63c0c7af80550cb21d7468a87df0c5e3d242838f5d142a3d3c50688da9303015c4c086591fea3c6420c893505de28547d0800108963f9c26a84d31c45285622193229303015c1f18845108621040a08d150c0e18243178981142a37343ef85071439373678c90190fe22dc250ec63b00ae210c2b488410ade14643eb87e116e219f47848f171e1a28344f14a159302210c4208ff51f2a3fcc3ef803900ea141c46d8fdb141b47744fc4981908621044c08ff51f2a1f7c22085071fb5260642188410896110c7d08f930a2f141c3ef42d58396) (q (ReplayFast.packedGroup 6 0x3e4c36782971f411b3e3f087eb0fc63d940ad8f9e8cdb3e3c68a86551f9e345431980350cda3894335466d91c211cc01a91cb03da278c4f7866d0d4e1cb4367466d806a19ae7478fcc845726041f188450ae60d7c2b4856102821824336866b0c8e1d747a68f8f006a0d4c1ac933f04560a743c884d305d23dac7f389e7857235e2334c9811266108c01a8ea51d2e472c99f88e113ce19b4305860d0cd219ac7548eb10dd21e446cf49e793023a5c68a86551d5a15a41f181410ac221142b9835f0c621d7475a842311c211cc01a933f04e6472c0f689331d4a281c2f285e71d3a11143988ea109a63ac43f18775141627c436789e6940f05044c08e970c62191c7468d150caa3ab42b483e30ac221142b9835f0eba3ad44998ea51d3a04ec68a8633006a4cfc13984451d42134c75887e30ea61dd450389d50d4e279e7478ea89303260421d84431d3926464548eb8930324cc28b8ea49267050431280a48a2f10f47e441bd9086210432c8516806b06f401a481f80aa285233cc03923f1191e422884307c659e226cc50b09b114c626a968489b3210c420865b05ca1f7a0e4c8431082196c3ea4035839200d2184c8431082204c14b42cf90862104a9b415b908620fc0ad42b59d3a111475042978cb2141c3ea422b8c1a3f420e5c843107e0a7440f9560838347344ae415b853a5582031c3d525a100d60e580350456018c1678f5302b607047fa81a1273624d41778296838315a415a81410ac221142b9835f03823e541f0875d1f660c2421a8530861307047ca8d150ca63fc42b482b502821584422857306be0f843ae8fb3034213620e0c3e906120ad442285730ac220fc0e08fef040e124c37d4309884624dc4df41c180720c240e045319fb6202c7fc4309930a238c95442b580ae068442188410bd618ac3188fef1f2a00e42988fb3137e191c18492b105661f7c276850b056a3f6a298c9370a861182184c679125d056e0e5822b006a0b3c03181a1108a210c42081410a6234547ca83d906120f8c30386090c5618bc0ad8fef1fe624cc28987d492673d4c09d8353107e0d641748ff50c8a0ae49cd87e70ea6132c7168dab0d7a17a2184c1cb006a14c468a8f5303423ecc4df85d7061119e68ee81c08baf210c42087d50fae13b4159830a8a6308ac01a81cb03420c2432c86531f663fc4763863f1f9113664fb8ed8861300d40e58f5304560b3c0d0835306b20ba47fa82b9273624cc4af82530342210c41f884109b23fbc29887e71ff23fcc45583092ac114c641f88411c5238b43638dab1ff2090c45545058f46407226ed1251f810c2e875876e845700d40e58ea4839b142c3ea40a5908a210c1f195d8806b0b3c031830b006a3a3474b80a500ba39f2052c0a51d3618ec0d08843108207344f0919b25564ac475a82b31bed07360528e9b00d2183c31d81a1039a3a8428484dd1d6a1fac1158679084626048c38eac89bb210c4208659126e1f5421187e10cf90296307863b03420194214822b1d6a02940e6919d24623a844c08eb11d72142c92c8eac814b10a403292ce806b0c2c0d08035014a016494984370c72103426e8680881b10dc02c92ce814b00d418582cf00c606840a080a51e92015c206939b2336278428284491f1d141631d903109bb4ce439584d91f3110367c4884310823e8426e85130cb224dc30487df08460acc0c140a5806a06843078443014a47744f1868112ba1cac26c8f570e663d32052c44326a900d618582cf00c60684421883f108205043f087f50fd61fc4052862f2ac20a94a97840d006a1374221936f12f626148cd88e30a0a142c3ec87d5056618cc32c952b1e9514167af805714291376422857306be15a42b08fa11f120f8c3ae440d8c1e182c7d38f990e9a136201ac43700b20684031830b0fc20b3c3fa87eb0fe20294421883f2ac20a942068ee91e9200d4905440d886e0164a9787e10342103426e82510ba24b42206c6390fc22104725850b081a1f6226ed52f0fc242f2052c843108226447f2901920363d7428583f100ae1f5480886591f7602947e8430b859e0c2c28284dd14ee14c43fa87f11fc914c6167830b0a0a137453b8531086e06842eb8a1100663404305860d2002279c9544d0180663caa53bc4df0a612846508860d1d9928460d082cf0616141426e85310bae10dc92b895c8baf175c0198ebc8baf175c79582070c1a4fa47ae4531886e01640d085311e9e3ba43fa803526ae175c4f3c2ef09b227a439586808a6310dc02c81a10a624db22ebcf570c163caa26ec30b0a0a10dc02c82cf0342175c26e84d31eb9137668a863309b9175e282830b034213542988437250514c601980351d75141618582cf00c63a3428284d300ca34540d0834b06b23ac430687f109aa3a04680828514ee091c12185311d6a4aac3a98a108a6320fc420879d0ca6142c75689811c0e37d47048e491c01141668a81a11d4210cc3fa93b51d6a194c756898124c50c2e68a86330c620f8416781a1108a15cc1af856906a61584420835902820c2c7468e9b02761d7432a82e91d6a3ab43f582b913023ae428284d91c562ddc754860b0d4e38944f193d10f52106c70f45059a2a18cc0d082470e9a29dc75482731c4a14144f3430b8a620c2c7db84d90e9a3f02185c531059e175c31883e1108a15cc1af85690ac2) (ReplayFast.packedGroup 6 0x13cc709422b806a001c99f834b06b214c4031803f1fb105be1bb88b728b1010e3a9935925761dd201fc035000e010c01f816f1d1e3eda0b7c16f000e19b4228804c8383042409a416f808600fc003863107c200d4422857306be15a42b081410cda3a3c7db8ea91ee624cc323875d08a23fbc20c8a0c808700fc0038d15006a101c3368e8f1d523b2c0b78f7300863ff431f8a1103523fbc3288f5680873dcc754835306b2192c32b86531fde59547ab82e9008606d4abd416f807e001c01a8e8f1d9600cc3368d150c66056c02684571fde05bc7fe86571eae06b4956416f806a001c747803f24e23b2a031c5d100c500fe0038d150c1e001c336803f02de12e411581c108bd08ae29f845e838320fc4208543132105be003822b006a19b401f933f0c620f84422857306be15a42b081410c8e1d742288e8d1d42013473c8ea51d2248942408dfd0356365201fc0071a2a070401f866d0d0a05ba01fc1c1006a001c99f82731a2a19b4026803f0e5e136422f8655052d1366325864d0ca240547f18f771eb61fb4513403f8382001c02680350cda00fc68a863107c2050426c860f9266373a26cc8450ae60d7c2b4856108be191c3ae8a771fe900fe0e080071a2a198401f816f8826117a026c0070c62013401a85610ade05ba0e0c0071a2a00d441f8841007e115c22881c10cae12e411596550a7e22a430784d9142a3fe2307c7331ff113666c984811d9d12e60038035049a472a14bc7330e5e3fc20e0c007007e1144b28403f8cda001e01a8def000e01ac5014007807e37bc4998681000e056c0e08f951ea600e430a847b00ae49f44bf8985134a238c03981a91ede20fc42084b7097216e43958d011ff1070601f8681000e056c39981c11e9218ec0d6805725b227848cd92b11b9a0acc6f789330fd6056c01a88411b0a365c2308521037a0a5c7d08d950f5e14f46c741c1800e00fc3998def0d02056c33c91dd13c64b6426c81b51e8e07047ae860f24d6207c3f18f4f06123d7a307c6371ebe0c244ed44d982b61a0401f80070e6619e48ee89e325b211ec3f580351b26467431a87b2807f001c01f8df51f3211f4765403f8fd636ac6f789330fd62e5c34080391bde24cc0038ded08c21fac01a88410c1e49bc4bd898523ba466c47189e30cee365c6fa860f0cee37bc340815b007e3d5c31d805712ba4ac415987a5037a010a01fc60f0cee37bc340815b0282191c31790011cee010c26c803e8cef37bc34080070fd6056c01a81b5035a35e47b98f5703820c2403590dd2002010c7fe86370fc61cc433b4ded9bde24cc34087eb02b600d42b98d851af23fbc0d68f570cba01ac86e8d828d031a046cf89331d351a066cf8e9b0fd61a046bc8ea89b5735e47cc4b979af23fba501d0dd2d05207e5cb87ef23ba278c93546818d020f8c003815b006a211442181411d4a3ab474b860b0caa11ec303862f1d62207c50192bd24d5280e752863b1d1a01ac86e481f8fc61fbc3f88eb51d420c247484681800e056c7528e971cf243a44bf89a50e5e37b20e5c8230d35070601a82d1039500fe40f8f12800f1fac0038d791f99001e7c78d9f1f5a24cc7e4860f02b6280c7e88e051c0e001c7b48d9f1f5a24cc7e48a031fa238147c7860f02b6211442086551bf61a043958729044e3b147a681c1007d1a066cf8fad12663f240038f691bf6280c7e88e051f1e183c0ad8dab0d01001e6cf8fad12663f245018fd11c0a3e3c0ad80351c023d349ea806b05b63f4c00390dd1f9d001e31b87530c1e0f6435385db13c647749e88007273d38066cf8fad12663f245018fd11c0a38047c74e079f9e36ac2ed4e0192663f24307815b1c0236ae4f191dd1b553806700895c9407367c7d689331f920f8c7c78035108a15cc421835f0ad215840a0862f05a2191c3ae86070c6619547e7872d1406072e0e5952e94073f4c7a6860f1ed206ac5018e9c9c0b1f8c3f887ef1fa63da41848fc49c0306b474e4dfb836a3a726fbc825115537d63f58d789bdf15ccb434ded890212e26bcc845107e18ac6bc4dcf8c9659426e6c4811d8536ae01f8ec49b3f15a42b98407094535e610386fa85ab0f5c455403f807e0b526bbc6932871018e41280629ac7210c420865b05b61f5a680c3d3115d29de7a9879d06a60d647b782e903520ae46bb4a1d908a21041139520942b06b47b14a119ee606d47544a0b87ae22ba4f8cff90fc6406a4edc56f0ac2138226ec1a92735056e21184dd11c2056c4ed843108563e3a4edce9d084a3a5a0adc42309ba23840ad8e9b1f1210f47d647eb8ae6158424944dd82b627c483b87eb006a108c4ed86a1104213724f8c9f102b61354503ca071d363eb42238fb093e31fac211803513e2276c3504a07940e3a742168ea0940f10c421a8fc493b700d42b9856113b6472c24949f18fd6056c01a85610ade27c499f91b120ed27c61a5856106b215bc3c884e5104e0aaa4edc5730ac21ba424b47eb8fd6056c4c0cea51f6610c47e447eb82b619a2367c9db1d3610a474b4669a51e3a7421b8fac82b719a44c089330846056c7ca866d91c208ae01a85730ac23a3c24b415b9302108c224844b0456056c33681ad1f1e050431886471e99056e3f082970d9e1fac3f18a1d02b63f42367c56907c605042b088450ae60d7c318875d1fa50a5e3f088431082)))) (q (q (ReplayFast.packedGroup 6 0x244c4338b9317e62e5c58245f98bfe17e43948603047a22ba301c5ff0bf218bc2d48a950b5a16642ad87290cf20b8c29086ff0c0604b450685c1138e244c33c8d8e8c072a5430185ff0be222c440b880510c608cc37b4805870e04d2301c5210bfe17c45e0860316de0e141c386f7141a216c40285f4978317fc2f893cd04621bda301c5f90c061f542fa8aef8af62a122fac3e30b82271c8c689130bea2fac5e08aef0962456a2facd7b278617d2577cbeb17262f045828bd50b8e12c427d916e937f0e049b546cf8d9e26fa2fac39315dd05a61b98168885b10b45f942e385c617d453e4d8f949e4f0c5584d798b261bd26b8c3912bf1345e1b593529a2b0dac9284d0185ea0d94b08937696270f8c1f285b3094510a6816842916252f8e2bf83690ee12f1e2be836b0ee12eee4419490976b166c4c64b978afa2b361b592ec901723e440593be88530f8c1f08acd27ea10a459dc43720a52b361f183e1227218c48ac4ab7876e04d2554c9a113992a8692783bc951b0a8ca464a77a18e272251bc88529b128561d993e4866f0cdc55b4a13a31a4dda508c57d0af62eea19bc337160112861f183e50b661282506c57f0af62b32501c0f505d927fe2d987290949264637391ec930b1b948f6497b870a1b9c42e4933870a420a22dc59308b522de2ca8492903f222408847f5a34250823d9c3930f651fbe1c3811485570de415547eb8b2651123f1c265075a550a3d9c3652bca57aa3bac25b05f21e9c8be4743927a0432241d14709064222155c26506220aaa342c26506220e841734681873a35ea335c337155118fe1c98f508bc70eb468b45cfa47616f22e6c39120f5116e1f283e127c110b619b8ada885716a431743f18b1616ac44385d287df16bc2bb42e385c60f8c1f083ef20aa417c212906487df0f8c1f083ef086210f489d43ef87c60f848a0842b22ad0f9e2cf83972cf50cde1f78427085a0f8c1f283e7066e0fc42e885c90b9a10947df8fc10aed0cde1f183e108b6284c19b445b87c60f8483b433787c60f843358336885b0f8c1f283e107ce10b419b85cf0b9641dc5098576885b0f842e885c90b9a3e9c7d191ae884f10b41f782e385c60f8c1f08426885b0fbc21185f90be20f8c216845b087a109421d863f20c6178c830463f885a0fbc22d8425087a0f8c82f445b885a116c54a46318886543222dc3e10b8a27248c8845b0c7d10b61f0842d228e0f8c89c914107de108c2fc85f120a610dc2f19142885b0fbc1f183e1085a18c489e867788924142318c3e307c210b489d913f0c620fba216c3ef07c210c482d83ef085e10c41f0905707de10b4318c4230bf217c42f1c8210e9e1a62216c43107c24152213c42720a210b482944278872109c82e42e388820b8a298ca37248d136e4e485c489b304f409f88be890f1614479945887e317442e485cd1faa3f648d743ef94fa0fbc29f84da87df2a5426c83ef07e2272422dc90f23223aac241945887e319dc53e83e307c20fc21f7c3ef0cee1a1453e83e307c20f9c8a3913908b61a048a084591012451427992f3178d116e33b83e107de29f42c286310b8627242a185e287df19dc342858507ca0f8454a83ef1d56244448789151342272451a85c328b2154435b84872a7a2a121f7c3e30cee0f848a383770b0a0fbc22d8bb5092a4c6c35b86ff0e7e27fc5f1445b87de19dc3428a95011e1dd459d824d17c50fbe33b83e10d0a2a5453e83e307de258451989a307e30fc42e243ef8cee1a1454a858507c60fbca0c90270b3214c4b4043ef87c229f41f183ef07e3148422d43ef8cee0f848a3868514fa180c8a0853507de0fc43a191450fc6450a1f7c84707dd1dd61bb8585131a4d4c362855111e51a161f091471f1e3e2c33546778cee29f2340c545152919de2fa86770a7e2a5233cc3e307ca16d425146778bea14842c284d90c1e272433b44d987c60f9454284d90ab6128a33bc6310b8119b61c983bc8cd7172c2e791ae8c7f516435b8495150918c62cc862f87c60f94251461595421494546460f86ee243c8c894d51d5517d61f183e108b5178e4879191272a5462250c7190941136e1f083e70b0e136c27185db8ec602e4a4244db87c20f9c26d453187c20f9c48791912a32258405c876309d113661f283e1092512e61f283e10b1a124a171c3e307c2111c21a913885a317ac2fa86f68457108c30f864d02ba1a620cfc61b008a178c9ae407380a61124039404380aa010a0adc1c3033d0136308867a808700dca15403f86ea1b1c2be884c806b1fc40df400ba3be4fb42c58134800f00fc0268f6904563f140038d1502b6002c7e489330c9a194401a400b807e01347b4822b1f8a001c68a815b00163f3c32a86570ca600d67d68d7105c63f4a005c03f006a010c1688ef10972001c99f827302b63a3c7628fcd0076176c4f189e9242a0bbc060800b00e23a72021c03f097208ac7e280071a2a00d499f827302b63f4430680431f9e13642ed866a89b300fc0038d15006a4cfc139822b09723f44306866113c64ae43ba87531fa6196422f866c809b08ac02640438caa195c3298fad1ae2010c7e944b9845600fc7e280071a2a00d499f84d91ed20a747e887ef0fca12e226cc7ed0fea12e67e9864d1f91115e3e0851488333e143fa8ff8852f15a42b785151d1a3ad474d8ea10572) (q (ReplayFast.packedGroup 6 0x481c7d3898b032b137c77f418f806a4f5411c88f0831705747fc803501e23ae40038f430316343c7e081950286063c32393d511e23fac31382270476112c80690170e5a39420cac0f11f0a001c7a18eb9035e3d8c0e889e6831f050c0c5815d1ff200d40788eb91f0a19743238d5f0c5a3c6c7d382bb0886385a0c5c15d1ff200d40788f85000e3d0c75c81af06960d6480d82a9050637e46f88d6d086e112c15d81d11f823fac5008f1a82bb00d40788f85000e3d0c75c81af06960d640c58feb02ba40740c7901b055220b414187531bf22d84513819f086a3d8c7d38fc10c46191a0c7c01f02ba407475c8f8503163fac0038f43035e00dc42288430c42063c30380a50ca23f04a148f62831f057480e8eb91f0a062c7f5803501e2001c7a181431ec60ae45138b670502110477f84df1f4d057600f80351f0a001c7a1884510860d2c1ac864d152a0534401815d0c0e406c154828316b1062e01a818b203a203c54a418b803e00d40288f85000e3d0c75c81af006e21141ac856f0316206c80d93611242466c26e8f630286194414793bc8317007c7c28abd006a03c4003884510860d2c1ac845b055237e46f88b6105720aec7b18f1b0ca2357c3038fc10c464492078cf850fc203c454a901d0fce1fb480d845b1fd503c63f08f85000e210c1a5883f10820d647fc84190fe2392c7f5901b0fae17ac542403581e2062c7e090cf031e3fe401a84191c96141c7f540359d72063c7fc80f10286062c7e08647000e3d0c7c28037035e0acc01a901b0c5a3e9c22190cf09da19741a9883f10820d640ca8f1b05d6010c28387c511be3fac72b8e5512be474c18686150a5d065649b8d5f106232d20c7c0f10286062c7e086470cba01447c280071e863ae40d7803706a60d64310862320363e9c9b08929241a27e47f5922f1abe0baa0c5c01f01e2050c422884303163fe43288607038a0a620c5c40701e23e140038f431d7206bc01b88430ad20d4c42083590ade10dc308818b1e360bac0218d0f11b61f84903909109ae05520c5c0071e863ae407882e51c96343a078c2b31f0a001c7a18eb9035e00dc1a9884106b23d8c17482e7126e3f0458e892f126a481c17793611a1a406c7f584d70a16055414886111ff101467c280071e863ae40d7803706a621041ac80510566063c0c58f6305ce03c40348fc1163a24bc49a920705de4d84686901b1fd60a4426b95a51ff1062e0288f85000e3d0c75c81af006e2114421818b00d606547e0898305323fe421b863925590a667c280071e863ae40d7834b06b2188431195d3203644941418d68831f0d4c1ac82e900ce0baa028cf85000e3d0c75c81af108a210c2b4856f00a201ac0338fc11e360a6480e851f057613ec6b98e13031e449421b89830c463fe214cc06b1f823ae40038f43108a210c420865b13061f5c0a687e11a1e3fe2028c01f00a200947c288450ae60d7c2b485611ec60a6480e8d9f1f8201a40de82cf0eba3c6c7f5814d106618b415b8ff91cf63e9a14ccf85000e3d0c75c81af006e3d8c028829925552b06177806e839b210c1a9884106b20ba4173864d0399116e0038843069620fc1ac845a957b001c7a18843107e09cc141901b1036550222dc45b2a812ac63f382b91be12a56421884129f52a1622d92dc89af001c7a182830502406c26b8efe940319746af440f8ca6210c4208a010fbe13b4207843302ba3fe253ec64d0bad29d61a983590f3a0ba493a4a4f803e001c7a1884510863ae40d981a51ff23d8c0a186511e6a181c3118fa71fb210f4508cfa7201a001c7a1835d0ae60d2c2b08ecf041612640f9904a941b51e40874949897e14cc27048cd874e55d245bc41b00ed219e350864d029a1a7240bc6f90c52124a402c83f108220844554773907e21046fb41f9829607e2374cc3718860c0c619467986020cb233bc307065919b61b2934e8cd70da4266462f8f464d6a30ac57d1cb9180e1c9859d0afa34522fcc57f1f86493c2e745f18b5621e22e7c3690cd910a61d0842889430c4491144918b3a3eba217c39d0ee510b62e7896a885722244c3442986224e5a213c7a322090f96a6681a50366445a1f1c39d1b610f8683481a52221007e1f1801f09490b8e466884c847f10bc33b416da3824e0a00fc01f08562a5200fc01f047d009e1c3889716dd007e171824b07ca0b8c2f88027003e1d1412883e121ba0f440b68428847f29d41f2842d047e1bfc2138a8487cb19e411f8a8507ca12b453e43e5949e10b411f82e30dfe0f8c1f2839f094616b42488aef1af512462908d770c290f8617183e307c21d1422e445b89ae0a9a216c2e309422ac2213c57b2ca508fe17183e507c208fc3a08490847f0b8c22d866b05c6128421684270dfe2b5c2be923d07260e74562823f1581109e1f283e1084e54f22eec9492785109e1f083e505c6116c35b86e9084e22dc17184a10dfe2b6c56b8abd0b3a15f41ba871d109a2b04514839d22d1109e33c857f05c61cf439f845b09421bfc1f183e1084e2fcc580839f1af614842ee94391745109e2dc84268beb0e44aac42e396260b8a25cd2290b890b8e25c82e2866f3a4c09a42e387c60f9417185a909450b8e3018a95142219e417185210dfe0f8c1f284a30b3216b42fc85f5025a0cdc21685ff873e35ea2faca95142217042fa89c70f3a) (ReplayFast.packedGroup 6 0x3c7a0a9c1130166018c01a804b00ca0104003883f1082054c79d8f5b07a6184431d805703064ac43f0919b11562784395804c82a7044c0598063006a001c41f88410c6a054c02b818b256206048cd80051e7e27841e98731101a4b64455874d1e6d054e05986350226018c0328035000e21142b98561107e3c7c7a680370e6201344f1920713a207b475e815302b63d5a0c7c0071e3e00dc31a873103fd062e31a80071082015c958919b13c239dc0c080051e7a1cc418792d91e6d060631a92b12336278441f88410c2201340c1816b8e561f840b541138166018c01a804b00ca01040038e9d1d1a3ab474487310c22069c0898e7c82bb2034167415b8e9a205c37a4113842e01740c040b380963a94025803500c601947a980411fe2001c79981a5006e4e1c76c4063806a012c03180b2808320fc42083d30e8e22ac3b987e11032203402040f1800e18443068f3c808315cc2b484a3000e211442086550e520834059804101e23ad47448e7d1d1a18dc308805d034e044a078c0f10c2200dc0d9815d13c2056c8cd8e8b1e9905764ae867d0c6e3d7a0adc9e113d2466c1778e8b00e63b42078c0071e3e3cf479f81ad1d164a5473b4041800e3ccc7a98ff51db2191402e8ea5034a0102059c06b1f923f6c2238ea480d70ad4224844b1f89019601a96830e8e2872028c6691301012e01a8823039e476a020d20302fd00d6527803500823f0475c84311fb100d60258ff900823f0401a884100a213b403580651ec6071c0e48d8d0a0a3622032c03500963fe40e7806480d72044413901d09e63faa032c01f00963fe403290170c96014427680411f82001c7a18845108621045888d8d0c0e18243118fa7016624bc58e82b30f5e1f7c80e406580821bfcb2840518082594400f805100963fe40208fc1006a001c7a18845108615a42b7864b039e2c4430386090c463e9c05989890ede3d8c496851f029a358a028c04b1ff200d40e78d86809701047e080071e8618440358feb0866012c80e84f30fd20144204404b800e3d0c0258065202e01047e0806b1fd600d40788d631ec601047e08065202e01ac7f5843313ee3b7a078c4330c72001c7a186110fc219f44f0927904023b7a032c0411f8201ac7f584330c7200d40038f43108615a4420856f00ca3d8c32b80f121220b6c40387df1d72406c27681b328664cc450b40f1803e21140208fc100d63fac0328f630cae050c21986610ad215bc80e851509e61fa4727877d1051019621980071e8618440d3806501e24074a18933126b103c603280071e86069c21986390c22194c2eb87e112ba060c4f082b324f2103a035ceb9006a01ac4098d631ec601440208fc1000e3d0c30884370bae194c80b8d4d1fb101ae02880411f8200d42b4856f203a3ae421b806b1e36147c27d89df1b0e070c7b1406b80823f0475c8437000e3d0c01b901d00a218e4308866107b604e441f884100d63d8c20692e3009a27c40ad872b056603c458e830b201a24bc26587a30f3e481c2f48e590d7a27420adc0411f8210dc0038f43006e18e4308884102b6062c3d3815d286649ec939418b86161e8c70d415d83da19844f887e1086e001c7a180370c7218441ed8139107e1e9c3d094331312263c90393d113d2055435e804d04e6403439591f082b720fc4208e590f4a3862078c0071e86211441f958303da134c8d58fa680d7001c7a1861100823f0401a884105b2070c21b86391b1a35bc3d787a5266e50ca028c0071e86012e0d98eb88083293c00f8051203a00d4422884306a60d640258feb00d601047fc864f246a188c78d85710c0e3d8c17882c514d501060208fd908923ae2020c04b1fd601ac028901d000e3d0c26984d520363bfc73b9211008102ce8ee932680d701ac7678fd91f4e001c7a188450ae6158441f847d1422124c4988d8503da094c40b86fa80d73e9c75c843d1fb1012e0258fa700d6110475c406b803e014480e804b00d63fe432788451086056c29085610ade4afa035c0071e863e9c31b87e9087e49a474389e2809701ac3278ff901e20144035865d0c9e02cc0348f6300963ae2059d01d1ff21fa47b185210ad20d4c1ac856f1e36146417884f7058a388428d8195105101ae2908051203a001c7a185690ade01ac7fc861102ba50c44f0919b01663c6c28c9321219e3d8a059c05100d6057401a80691d72012c4be8f628097001c7a1901d1ff21844a1889e3240e00dc0aa827313d20bbc4f0919b0c6e148401a805709364ac477f82b309be012c05991f710520494192415d80d63fe4078c44b1d7101ae00f8035108a210c3118607039e294a028c03505e601447fc8157152a01ac52780f082b729e430340f1806a210c41f8c390626550480d8cb7237e32d2035c03506121992028ceb9126e3c6c01a83091fd6001c7a1803703660154225807511b2466c02887e11ac60b3c7b182b32be1014601a83091fd624dc78d80071e8600dc22581b300aa01d417789e90c2225747b1806b02b500d60038f431f0a3ae40d78051006a03c40ae8ff90c22062c0c78fc1037a24dc7f58f1b089601540218b7105de3d8c4f492cd0cfa18d41139016831f001c6878f428317001c7a1815d1ff200d40788eb90316063c6878fc08317057480e818b10563fe47c280071e863ae40d78f6303a2137453a892f0886))) (q (ReplayFast.packedGroup 6 0x7c14541c5803e1df20e1c01f2c11039e00f80e6837f007cb0241bd803e582a0d8c01f262906ae00f956e834f007ca8e419f803e54c20cec01f2161065600f9308831f007c74c418b803e547a0c1c01f26f1060600f92f882ff007c9dc416b803e123a0aec01f0dad056e00f932c82ab007c9864153803e0b7a09cc01f281d044e00f941481e3007ca0440b3803e1b52053c01f280d029600f91f280eb007c8b9406d803e4ada035c01f2539019600f925a80c7007c9214043803e181a017c01f005d00de2d787bd10f100d601b80350ae615a441f88412ce2010a02ac57d0b3a0b8a021c5d11415010602a8f7e806f010401b803500861cac50e9682808732cc3a39682806f01ac01b4041806e01ac02080370086198400393488087001c03180431e45018e00381b103563c7a02cc8430ac220fc2b7879b0c5a138a028c80125b6138a021c1b1034e3d1a01bc043006a1d3c0208007069615841ac856f006e3a44744805100b21a84433881505523ac414180630ca2134434e40639d6a001c7448e9106a60d6474682e90346359a02cc0511d423a443a7800710860d2c1a9883f06b2071402c8eb101664dec153864d0c9e137c1748efb052d016600f8e8d1d42001c7448e91108a210c1a5835306b21d8c3f982830552016475a88090c9a029c6fc8b610c0e188c83b4059803e1e7415c82e916a2018c6f84051800e3a24748834b06b22084909845b038a0aa47588e8d039a0a0c0288ab11d6900de02180350e9e00dc1eb8804806f010c01a804101e207140d08007006e3cbc032813900b23cf2032c007088e001202cc0071e3e015c79185730ad215842b7806d1e4a188c02c8f27276a054c79f4059800e3c7c791835306b2029c05282e91e7e0ae45b34037808600d402080f1038a068401b811302720164053815b00ca3dfc0aa8f5e80cb00dc02c80a702b60d641a982e9000e0d2c15480651ed63d3c14182b91bd50196327800706b20d2c15480650fda01d41418a2682b73dec7ae901925524a6426e40a786a60d6449b82e700a101d67ae8283014e2d647a486230149019601b874f1ef63d1c02b806511b601d2032c01f0c362114421883f23ba481c99792731eca07b431180650c0e3dcc5cd86c7173d016601b815b00b23d9c7a38d8b26d9056e01b8f6b1fca3ec47a7934726c1016601b80591f763d2c0aad36112464aa202cc03700b2343446d88d9240e49e49b093591eba40640a9c80914f904e602180350e9e20fc420881505a9044e5038043006a01043a7883f10820b543a7864f26f603c40e28845108620243478983218a13b409c81131ed504e6052864f000e0d641a5874f26f60aa42238f691fa20a0c53241139fca3f9c2758f4e81e31d3c0788623042a256cb2840f18e9e1a8440a921313b502ce40a954080e7001c0398f231e7a0a147724073a51a0a0c1438eec80cb187c3a486f480c71a245044055800e3cfc1408efc80a3202454a4043800e3ccc0208f6f006a3a940d7803700863d4c02b805500a2018c7fa92ab125e481c9b08ff31f92111c21e8fdb09a63e52031cf53000e3ccc01b8f6f035e210c1a9884106b224dc32c8f0f05ce0adc3eb87e1100206fc7f940558082010c7a9800703a23dbc7998ea5035e0d4c1ac8a751fea37bc49b8f0f05ce4e32021c01f000e3ccc75280371ede06bc42288430286018c787805500ca010c46d88d923ba481c93c93611f923fcc03986470c0e3ecc319887480e7001c799862d0c4e3e54a9f8fee80cb3a94031805100ca145c7ca40658286191c7b78f0f00aa001c7998037035e18b47f99361158224a2031c1431d4a018c49b90cf0c8e14247ed8065088e3f22032cff51ede3f6c3f680071e660d2c1ac80651f2a18b41548ff3105e0a0c6fc4065800e3ccc0d780a71fe6189c7f794231d8d018e7b7805100c6001c7998f6f06960d6403284df05523fcc1418c7a80cb001c7998f6f06960d64153943d1de5018e7528fb300b23e543678ec7000e3ccc0d78fc9009b078494b89ba8097015c0bf4041806a001c42080b30082184430580f1061e3cda020c113006a0194025804100c602cc0ad8153009a015c159800700e604e44f189e113d2481c93c82ef07aa05540ce8f3e82ab001c420880d02ba1f64276876f1e5200dc16b41398c7620fc420813880e702cc01a806500960104031811302b6054c026863b107e210403989e3027319ec0b5895c80e7055409c80b3006a0194025804100c6044c0ad8153009a18ec09d920700e64f420aac06314f504e601a80650096010403180b30226056c0a9804d057e0b0c31d82f3106a20fc42087530f421eac33e8e571cb236344f08819063e466c73990111c6a3a2c108836b01234a1c1dd4073806a0194025804100c602cc089815b02a6013415f82c305e620d441f884100e639646c683d31c6a0dac1dd896d12de46440488db5045e091c6ed8e5303ba1c0473889628123076435e961512c501ce31d8007106a1e9433e89e113d2466c1778e8b0e1207747e78f3b1ce200dc0aa89d100e60db4048404d8566056c003883f10823c7c7a68f5b0272184401b8731031e18d41e9804d001a01644f189e51e96481c4d2815d13a23d7c0f6818127a21a9c7ab874d0df222bc23985b90969060642087530f421eac7ae88191cad056e00381ad0366) (q (ReplayFast.packedGroup 6 0x546475591b30d6e1d8c05c8b5d055e48741be8ba7011e2cba427ca9d05fa2dec5b688358f46392240dcbcb136e2de2400c5ab1001205e3ce92f290270edc98948118e9e413a407c8a31ee9201e17a880586d64e8442548038afa1fd61b583030fea25e2400c8911ee91fc68ea8da68fdf12cc83547e98286051c1d6960c8d9f040c36747d795e64f0c5de47bb85ae25b23b7c76f0756192c3eb87bb0fd215fc52347e99b4e2a223ebc9d311aa0ef41c78a5e8f770eac0a1814701de3f2a3d5c38f20f51e862d385330ba51e7e2be85c08efb54643b9c0b923251dbe1b2836716491d762ce886c8e930074012802d00562b44af1907b17591d0e41c81d50e0e3d82396c9b714d51bee3fd915f06591b5e2be8e6c8dab00d473f46cf90820ecc8dc46bd908239fa35ac3c32bd51a5e2cb87ee8d130ef48af87fc8cfb1de42e7460797122e2c5758607170119ee5948adf167a2ccc59b8b2d06d6181a085c3750d8e12cc085466983aa4a12332c53f0c85196e32d8b3d166e1b14596465d90da1cbc2e1465b8cb62f943648bb68cb71b343638bae8ca3050c012802d028e03d4aa980f88c672cdc9c18bae858f16a416345cb85ea0cb2020c04114d50f26aef83a592de0e8e8c882ce85ef0e341c78b4285930e441c98b02858f228c2e942c586321a5c417425184a2161c15cc5410c8509460958133025e094444688a314ca2a945238a7114962ab454c85850722169496495f314b23ebc1198a5e8503161c2a085d284a315049f9801d005a034c44c858b0f12411427242438256292a108c6010be62dbc13b83850ded047e2c58f750dca497a079c2f706022d8a039c7892a8d01063278a65008200b400e864f01a618cc0a08a4700e629c41c680f3237220fc7768f23154a0a1c70740f380e629c41c68a4706de03f412d8041005a007432780d3023e090c556883901e60ebc52f825101aa56bc4b6895112c60b1c30085fb041e0844114909484a3297c41c836f01fa096c128879d059225b4515425190720dbc07e825b0282094485382c921aa28a41438961226a1e2455242518f5e57d454440f394e2291c1b7825b004a00b40798a4b28424b1c4b68a891226402c3ce8537097e04d42e5851884870ecc4468134823f01cc5388041005a009408f8aad07660ec40798a4b14be2dbc5528837046e2a2406f8118846f16bcaf7411f80e629c452380410286047c52f83af1496090c2d2838d06de57cc2ba95e7220d047e4328073041a0ed408f8a47008200b400e864f01a608dc121cb6f154901ce5238041005a007432780d3004a01cc1d283a3074e03cc52f8aad079208dc7498aa4846f20e41b780fd04b6050c0a090a9220e435c85c8287058a57b44b04073805a007432780d30c6646e42b7883f0ac215a455280351f0a150cac288a524da2a0454c86c51ee50106016801d0c9e034c3198025028208dc0798251074a46e43288a65050201cc12182b9008220047a14651805a00740698a6502863ba415c8efd00e6200477f425194ca0bd45384237805a007432780d30c66050c0a28147046e09441b08a6505ea0f1453842519dd20adc7714243828605140a3814105ea0a045388f1f074a0d8211bc65105ee0bd41408a53148e29c411b8e930486094452f8aa514b240f454c46518c9e2992319c01d005a040432780d30ca229940168025020618cc07981430282196c7a28f211e0a3bac16282871efa3de44008f828cb7050c0a0865b05023c0415b8f1c8cb73b9c15b8ee08ca329ac319c3510206050c012802d028e18ca327c14702821e44154464b820220fc1c391b88c8f17ec0a18605028e0b9c17683ad0fa918ee4b68549235118e645891de8c6f2a745328769154918d63e884a88c670b9cb1982e88c5b0ea411646238f761ed40788e468c2b0bd4b1f455f8da6157c43f855b0ace477c1a386b48abf0d0c1a791df0abe1ad2306c17f11f9182e3e684188c131c6c4404187830e488a303c59f1319175e2d684110df916fe06f82f90f4e0e5c8cf4575a8ae046a2b9c38f0fb915c60f48e368a5f20fc73f451b8af60e4428bc6cd09a11416af590ad12d913eeac484a501aa1bfc8c54199833240b2275c2ef10f913763e687c70085135e8a783c30b9d13461b591e3077d03361c385970199132e208967e896b1ef43bd83590831126e2d58895074e21f2247c3690e86173a22dc90f2322572a221c0b9296510de272943509c110ce5548484883316bc43c43418b2e4fb48db83090681103e48791912a3246b4425440d910e0e0442f44098b56162c43e82ef10fd101e3b48303262d0d66391871f0085013621e804c86a72c5c597814b16b90d2e2d9925c863f217c2ad856310fa46e40b54039a1c24bca008c039087a015c008430d80f623a433f4309870a584c5ed91df0db6010a177c65323be1aac03142eb8f7e3fea172c6ab0caa010a171cb6f1c8e0d141a1923f10f61c5407842df86d6507216dc11d05b3546447d8eaa85af169415f42d594520b3ea2c82c38d6e487215fc39f122621b415ac6ff26750a6689591790572445214ac59f052a16fa14bc5b308de1c7c25342918fb640d43ea401f803e43ba147c01f0ae90a2e00f954c850b007c67f4283803e5172100c01f2b5107fe00f945a816f007c05b41e1803e24fa0e6c01f28f9072600f884e838f) (ReplayFast.packedGroup 6 0x161c1634a658b220294aa34a5f8b26218a527d17b27a621e2522c0a900b622d245ec05b00f622f21f6c47b2a7e1cbc1f64a27875646e24fac58f0f12225c72386df0da6217c41483450d0627d4021478d89820dfa0a6c14d0f19287e2be8769143e25e250ec3872cad1a7e2d585870d3e1a6c29f88910ba5006e00d801701f1285e05482bb01c928461ba90b5109918ee1c895590c764b22505c3930b3a57fa504c0e71fb9281e1b49250940b16bc3de8883076221f2501c3031269188e1b5947685c7220c311878905c5280629084e493f31bfc99548fb8b8a493caac46318dca1252317c39d2511159e2b388fa823f227408f443b8b3a18ba0c4c43b0c6103ce07981888c8f0e1432347e98f7e1fa24fbc5870cc9157e442855e80e7163c039460987621822250c3a1094125262c389488fc70c543f149f18b263832175c88d05d527a61b6961893cf07ccadf41f586e607d24f2c3772b9505e609d817893c720fcb2549e190723d824efc34d288d056e1d4815a93b70dbcad8419d8b5a06724e8c38f29690e661ca83988507065414149bb86da58724aac36512a9263e1b29412837f0eb40df41838bf6060a4c5c375291d2626179904083170e14a934107875a062a082ce7f25ee041c082841d005e0ffc93b49838b5e26061bd83a7085513ae1368760899712fc29a84ca88572224275842a92fb20fcb13495f8b5a527a4aec88316dd256e44294a8927f0e9c44793e4926b2a842e04409910e1022492c83f2c1d00f601e892524e524c61b38369157524be30e8010925b160c6c041cb8bf617cc0e54929a3324f12491c2f504b658ba323c1450282191a490cb7326ee2f0a480c2f520f523f61b48e4c91f715b424e85148efb1df419648e9897e54a2079c0f316aa0bec5a84039882200e235ac3650d69237e194902c853f0a7c19248a589a6216a44ac32b06520e049c0477d8efa2de417a8b6090ef0e4c1c78b4e90eb0c0c532486787520bc2407c66f0d111f7e5c58b450e0e2e423eac5d504a118b60a181450c59191e378820a861f0d0c0a281410082082a169cb0f16362b7455c8b1905a62c5204fcabf15a61c1c56c40418c0217ec1148041046609141e385f30286050432383ad14e20c3c04f869b116222ac816812f26762144179832b065a21d4540896d12de02e4489890f15321e6c5598ad9278a2afa3cdc3690b060432187c38b02822c6c5848add164216947d78a4311aa0efcaef832d06ca2c7c1798b0b10a2597a04fc3c7048a08cc02086010bf608a4252864714e21a8c35285f302860094016830f013e1a7440484111405193e383918a861f0eb41e386010bf617cc0a18605028240b4179830f104a0c54196825112da22bc48986f109c20a3c2088a9914be193ca708aac8c9f2f442488bc28c8f18042f983b510ee129c23486f3110617ec2f9869b028605041948d9885a712c45f140418d6e08cc12286010bf608a41e3838b06860eac1d985b5024604ac25393f7115e11a442882d3157e2d140208b4a85a7050c1698b0f17162d8c5c88b89170212c40ba8707221d0b4e3238ad315b22b2456884b105a5191e548804186d2393405c887506420102169c7071e221cdc2ce8a0515a20b4c46a92808c6f35949e145e9826e2f7216dc2db0fbe0de459444438eda1d9c2f442e98afe25bc4ba890f2322268c7558a890b363e442e185210a46535453c95b51501090e2788998826f04dc2998137148e191c1218aa50c9e1e6c0a18147028218dc3ea87df08860d0c17487d11559110e0a087d508862c9c5be853110f62da44008b7488870da41c695af088637ca31bc637153a0bf453546378286051c0a087df0686542c17487d1114a18da3cdc2431129193e12181370be6007401686050f362a9432382db148d090e12886470c9e0df409b8a47154a161452c85a70a622a0440788670722090a323ca47026e0bcc1b4812b154a292c1c88647284122961c68393059203bc5be46479be625bc3b1864691471d8c3b94895826e17cc00e802d0c0a1e6e3cd80d323251e862c387a08efb0c0c17e8b508c8f243c3be46378b0a0da41df84431cd9135e1c792c885b70df43ef4137954a135c523812b005a009407a8369026e29145448a4b0722168c3238637284215d4139896d12de036406e918d121e0b6a323ca9d05e60bf43238a6a8c6f16141b48895146a18dc425489586d22354a108a4a90f742d44de4875828e050448044d789ae0a062d5888d0501219e52c92c91531206e363872d871a13420c3c313030d135e5528aad09ae094439682f3148e05042c28e5d2bbe110e3b1896f08860ab23efc14702820aa42edc5db054d1cb626b82510bf6050c012802d0c0a051c39687df062a193c1a182e7025603d23eac39306d2161440d472d89ae09443ea8a4706d22a2409582c9155a0ef44b689130e59206e6f990a1091d07be07e896d12de258c48781ef1c151f560a1831510cd135e523881b153a18142fd87d50286135c17988678ca20bb226bcaad0726219c26b8bcc90cf2ab41c986050bf61f541b48143028e05042c288671be6123c3b1876901722d7415783430256591a433c39309ad213e46a85ce9037291c40d8bd116fa2fb4335896d231a4ddc0958b0290370da40a381410726213c2e7896d12de244c48791911036453c5e6816f1be6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc56f93c516810b6e2d486010bf60324394801d005a174425380d32cdd0a2e2d48fb484a3072c0a28141070a082a0e5c6010be605140a386f30dee20fc124830f046609144928ac116122c6c5878ab902060e3c1b482d315ba221c1df8b2112da244c9e240f38c0217ec25286fd045215a42d985a9117246e202fcb0f026e0b4a020cb8b171212c45c0402b8192017c0d081cb00560f4c30085fb05b604bc457864b0d2e08a4079862d283d00ae0d086010bf617cc0a1801d004a0504015902d0d361a7440a828b04a20f5c16d88af143a192c02092330ded0b6e4208ad701e62b0412b40f3878e03ca0e5c0c900be068430085fb07ae0b6c12b81cb075e08a41d4813526760ba444c865b026e2e3456185631d3d0ba60d085fb0be6050c0a0869b11bd072e0d080c900be0f5c16d825715ae072c1748fdd025622bc458883f06a646e4179885710aa102c538832d12de243c5408a47248e2962174c1a10bf617cc0a18141026a29c409b883f0faa46e434d8381065640b216dc05f01920c3c0a28147039624941eb82db115e0ba409a86cf04124d2a16dc2330192017c18783d7039618042fd85a905b64ebc90e872904124b020e5c1a1028605047a081cb1e610ba60d085fb0be600740a2802d0c0a051c09a810325d2249445788b310821b3c142836301a60d4c17983211f0e29c4523832d12de46441748bd70bd24d4c5d542e985d22a921a9c1a10bf617cc0a18141205a1a7441088090072194216dc1ed034217ec2f98143028a051c0a083531e8240b4492869b026e09445c682db15850d4e0d086010be6050c0a281470282072c79889250de6082c1be8251065503ce187825680bf017c0a0814307ca17ec06481a10be611a4930869c80bf032430085f300be1bcc0d080c90bf617cc07982110d35055e3819107172a435a079c14302820f9202fc05f028a0504105834301e6017c11981a1019218042fd814302820f940ab8215094a51bc39440f38192017c5448141028a082c1a1837d02ae17ec0d085f302860f9434d82510d3a08cc1248601003a00b407981351db6034c39486a3094a115427141578bf606842f9814102860f9434d8a2d0e06055a079c5fb0be61a6c300855b0d4a1ca4a4880f310f9068e2f986010dee20fc32d900c80bf068406486010bf617cc0a1814107ca1a6c34e87e108461d2c423874f1dea164c0d18353219a06a486b8157103a209c87e90fb10be2c4c3a98645079a186412b90db20fe424c106821500f6017c86f435383461d2c2fd80c9034217cc0a0814307ca1a6c300874f1dea164c4df88470fc21a740d281af220e055c40e88272242447c58987530c3244242eb821506a613cc88541a38e9617ec06481a10be605040a183e50d3618043a78ef50b2626fc34e90472072068c8278157104e41e458991ff0bae08541a984f320c51d3e3a585f3019206842fd814102860f9413b869a8e9717cc06481a10282050c1f286010dea1d2c32d849508160854852474b8286050488d90f7034a41ca064c89501922c0c12682410e961d3c5918aef169122b60a18b0081e703cc0ab489581922c0c0a181410e960f9420587450d491d3e0648b0304a609042f98143003a05043a583e5157a1d142528af727262c7458c81a5035e2c4c91591068e932c8c3ee8b488e8f0e3c1c88ae08ac72ca4561808f17010fb65a28b29171a2e040ea83750d9a4b9c9c140c98e8e1a943a68255049a102c064889d025e04dc5948b8d158614c45c043e1865a25b448983e10fba2c8c5a08b2f29ea2ce21f0caf3174e2ef46e98bb285bb18042fd85f30c0a2e2459a8bab169615cc56840c98e9a1d1c352840b0e9e05045818143205a032412a824d04a604d416e874d112e2c1216eca91149629c452c8aa50a362a02064cb0304aa093412981430282040c2da8895024604ac1f087470e9e5a0c9d78989205a0b740648389144e0c82064c88b0c0217ec2f9860501920c545c4874916690b7645682dd06510f86581874b0b6a094c12085f3028600740a083e50e8a12949d78af727262c741f08b19162648ac80387032246158c21e83ec963b050c0a09093219a2b9c10b8b48963305040a183e50e8a2bdc3a5824d04820f8458c8abd15d62c8a58cc1a5088e446c1f691089627050c0a0911521e2069483648959606050c00e802d0282048c3a595d7112a0f943a286a50d4612948ef939306860e0497480d3246a138a44ac83f04aa094c0a1814502821d3c44b889520592c463668b0b8b021342582cd1906552c0e1298a529603446c888908103e612045964af78286050488e90f9034a41d2577c14302822b9c57581a5223607cc8404aeba04207cc8394ae7800a41fc24090f68e97050c0a0874d0e960f961f294cd219a06b48794adb88d24cec31692ef15f62b9c57b87af2cc52b5e0a1814507625442564c841075a46e2562c841158304041c191b8957b050c0a094cd208e408c3a2821720e920462be94368ac7050c0a08811205915862b0856323712aee4b68ab18dfe45a22f4c5e9024e2f72556c719295529d6489918d0b4a29d408d4aa986fa40d2550d0031ba52a5606a9554951305140a0838304152a162be84d094fb25ac1e1866a94f34634489959b14eb487c8054519897e14cc28c4a65838a299222bc4bf0a6e16b420d845694d7) (q (ReplayFast.packedGroup 6 0x6f20aec0110361056e00881aa82ab00440d341538022067a0a3c011033905160088194828700440c741078022041a0a0c01102fd04e6008816a826f00440ae41138022056a079c01102a903c6008815281a7004409c40c98022044a059c01101e1029e00880b2814b0044053409f8022029203ac01100e90196008806480c7004403140438022010a017c011005d017e4bb861d11910136308814680970d94b2d40418f7a4efa016c2a31d5d00ae8db8134804b0c0483d401d811e520c92340118c0217cc064802b005a034c12782450472007400881ef0ded00460a18141092a04dc0208baf17022cb45a48367071e0efc4b689470022446c01290f680230754361872f0432012c0f990390022436a025d07f204224bc8434041892a050457388ad004a120423d9086804b428c839908f22a60174026401d828a034c122824f005a00ac06486010be600740a080250dee10144fb804b15ce22b402f865b22d641cc847804108fe027c85180530cfe134446c838d071e483a04fcbe509622f7202fc04b003a17cc0128405005a27dc06480d3048a068c30086f70472093c10893ed0b1e27140e882dd23be216c04f83430692134c2da82c9245a21fc24e845f039e017c43a8a9c80bf421489484812261012e5408025a6960324069846908e60514122824f005a00ac30085f30286050437a883f004a44448448fd5000a4274834804b00ae00cc079807b061a236447680a124c22dfc5f18b98804b034c12285f30c02032437a883f047208a401685fb004a48cc02f84211d6e39fa114c6010bf627fc37e405f81a609142f9860101921bd441f86b708d211cc0a28239049e00b401585fb004a2d1c5958b7f1b0607544e8838f06ce0efc4e286ff0e5200cc4b6896f16b216cc4a391d70dfa087410c95a708420c3402f8e751cfd05160698239005a032430085fb0be600943028423006a051414784690b1a360c20587290b661bf42108e7f06a23f5475b887d089208ac7fb414581a60914016802b019218042f98145092a07be6bc91fe828b18042f981410dee04dc0a291532132436c843861703e612040a3c07b007905160a0843d20724084575847d165904de8448005213a451c8b5807b0c3a07cc241803c81e7164c23485a9098e48e2069c02b14a500b61eb802c80bf0efc02588dd134a12dc726857f04f607ba016c02d00be164c234802b0192102c0698b0f047204dc069802b161e017c0168593081647fc06485fb0c0208a41a8823908d2009407940d3805a017c2c991ff081611a406486010bf600940698239028a0d4411480f3894e03cc99d8d830b6616d422988b1076a0c64861414581a608e402f802d0b26102c23480c9026f20fc42a91b90ad6040c32586010bf6129c39488870269034e02f802d0b26102c42a8647107e00ac06485fb0be6050c0a28605028e095c5838ad706ce2c841c983bf12da034c0c095e102062b72069c02b15ae2c841c9802d00be191c5838367077e25b448986010bf608a41d783a915b64cac58694f7162d017e016802b0192017c069830f046609145878b09071e4d2c35b8251158a04da128cb1f161e2ae40e5c58509a1034e01685f30c02032437a934a80bf00b406486010be609241e783c70dea1584205402d87ae0324016805f026e2104069830f1581034e064802d00be04dc56b812301a62e345948375025e181a09bc12f115d034e01693bb0192017c0918747025e19ec1df896f12ea46444d18a4b01a604dc5db8bdd0b3e423209bc8112591034e3198be480bf00b401580c90282017c06981cb026e33e452388af11662b5c367825707121fa414582dd063a0bdc15680b91c99034e015824514a5017e016802b0192034c122805e81a700b401580c901a6072c09b88af15ae0b720e5cb0f0ac608e41f640d3805a00ac06485b9222622bc45982d30cf62b5c3f4809f16d22ebc5c0881b176d027e2bd81d112621d1c04f84b10ee22b7c3ee8ab2813f2b4c3ee8b36805b027c4438ad703960324015825105ba095c4418135091a1b3c1c08853005a430c179832501a607443b78b4d167215cc56a41d197160ba456140d38d9e0e045c0876f176500b606485fb0be6073c34c802d094a21c43288535007100b600e802d01a626d491a84e6839703240158251013e2b5c12b8883110e072c30085fb028605040808a1d0c960e1c0918ac90452129434b829f03a235d416d877d14e10b6e4b68975231a268c2fd937b08222a6416d8a81211a167c52542db92422bea04fc0c90056072c04f8a1d14a60a2c09788b08517050c0a0881929d9027e064802b04a2027c145812b05930b7416482db17162b0c5a28b8102d22ca216dc93110ee0efa164c96d12260b6c1648baf177a12445a442db966e2d042488b22859325bc487896d1226491c5698abf15b212440958ad0851700ac11c8cee813f03240158251013e08e45878b15160e2ae416487dc813f032401581cb04a204d42c5828b0716226430085fb0e52095c2f9801d005a181404f82db0ba21294351959901a6138c9c9828f218610441798a4707c22e2c174cb2902d22d1204fc7df1262027a16dcaf317022cb43eb83c30be90a2e30085fb01921ca441f828b23720e0442982da813f1f7c04f82c9077e1d244b6896f1226243c1749247175e2bcc9e28bbc85d3) (ReplayFast.packedGroup 6 0x2a0a215c45509ba0d445418a9f149a162491c842b11322abc2048aa688ab0d4454183df07ba162422a84dd2472049c5248a9f151603f42158899155e2a9c41c85a105aa16144cc4455826200d40818e7e88a7161425a435186a22a6c2298455112216ac38c8f5488a711541a8858708a6122c25b8be88917114c22a835108e604c41c9812b0a4e2e7457e849b11322f842458bc9097e14acacc8b5f0b4e0d94282452b90a2252429591928937149c229858708aa0d4423981310ba61e844e2856517922d7c3d98be10f12126c13b452788a6161c22a84b7913a190a24dd04d0a561392245c527098d114e0958aaf154e114c2d28a4c88a71604526883907be0f7407f845288ab126c55783d3096e11548a885d10916296a27ec38f07222b8a245c58307b20f74047924712222684245819d8d6e067222ac5d1025e14cc29083df07b62a2c5538a49106e160407e812b149a168c22a83091ff626ac3ce84fc88ab0e4453685a301be115226ec541153d12de1a88a9a893714842a084dc86a3158407f83510b4a126c55384b70b0616642b58a488b3311cc2b08117025e120a2b5c52127e6137629984c189ba2a7a25bc3d906a220e41ee83df0ac2169407f8999133a130424286c90d6e0c2451d93c512da126c553858b07220efc1b191df113212dc54f44c186a215842d280ff10720f741ef899912da0e4409884af077e0da40978ac689370f7c1ee849a88ff0f641ee84c086a304bc0988a7b095e2abc5248561022e11cc241856b0b4621041ed847f154e2a2c2c58351110e456c2838503093a17c22b5c561022e11cc24185d1149215841b48583072203fc1ef83dd1fae15aa23fc3d907ba11fa241c48315060f4c3958131154e0fc42cc88990be617a441c8ba517de12bc33783d907b63eac7c689b51f8d17ce2d28aae8b33161c2f985e90b32174a1a8c351069206fa2f9c839155d17a62c18369072203fc1ef83dd0ad7259c4ba83be8ac70ec40df44838262158c241836b02620f641ee856b158e2b2c9a986c5095e23ca2b5c3910ad21b1407f836b106e0f7c1ee8d711cda25b44b787631332243c2d1810d0ee62ea22b4c39109a1158e1ec83dd15e22bd455a84af08fd04c6098856182562932260c36b0b02130227dd1b3060642d2279c3fb281513861ec83db082211c41c5913b07f6034a26ec3931516131e1ef83db0b421e8caae914e89831b14479935285df0fd417787632196498225ac39306d6123c4518df2890f1d8c42686b728a104c6098853f07e22abc09884b5114229cc2438a8305ae25b41cf95f907a512de196830714b629841178a54896b04c42c58664890f14fc098858b0c8614fc2108131113216941cf883901fe0f7c1ee83d30b06259451d8a9f229e2a2a22ac0ff07be0f742ac891f02350f869eb9502879b0daca1042cf8d8a134215fc7bd25e504c625a83b70262168c54582cf13ed04c65538131096a0e441b582bf28ee12d41c8811b079a2a7c1f08486857f2a9c55784b501fe1154aef858112da0afc54143cd85d60f3453680df151512d60998a728937160436286e0890f0dac41b80ff07be0f744cc896d145250843f994c4890716142c08aca88f71b14a2c4131826214fc1ed8a8b08f610448ae447f8d8a121a23dc131151604cc167ca73154e169c29f84bf08f62abc4488a9b072204bc52485852592296c167823314c10b3e2c28391244225bc26891910d8a0b3c541447b954e29cc856896d2bbd115641b83df07ba114e2ac88d52bbd108620884fa879b14fc44687bd25e6157432141318a7e0f3455384210af216142c08a49150604c45398409155e10ae2d5888d0ba5108641b85a301fe0f7c1ee855912ce247c46a8a4126ee29b41758aaf0a7e4f0c37f85a91eaa229c16f8a7288131eecaef43cd879a2a7a202c0df09fe26c448f937687db1e9c1cb80df1ee10f3655383cd07c316141e9c12f14910f3e17b892b1ba50f3607f85a3106e0f7c1ed83dd12ca259c4b789ab146613f43ce87a3155e126c53983c786d60e449ce43b5875a06fa1c5c5b121810e262d994c081230e4c41c81d506ce02421acd12d20de06a488b43538b22027c274434193b21ba2112c469070e27c406681010b1e20fc2bb878d02b615c4261804303ce089420f802e861f1b9c44293ec8023115c2c8810108220042186c4570b5a16440808537097e14549798011883a00d4945846f08e20042184c3dd07be259217bc54b0a921e8c27e42ef8b1a521405c91fa85d316343c490cb09c254f426082e58db2010a171c73913fa4f0a16ec2fd05f231e216dcc8505ea329a02fc58b10c50116022805e85a70e4c1b589270afa0ef43f687f32006598a0f8c33903e22832108c3a706f6164c10842c9869a46ea147c975134625b448983930b3a15f432e8a84851722342f842838d8a2c2a128c6ad008500460088a64845700444fa422980220b8a108c01108550806008898083e700444c141ef80222822082c01102090786008860c83a3004417241cf80220d620e6c01109b9072600882ee838f004418441c580220d020e1c011096906fe0088408803f004400f41bd80220a0a0d8c011040102de00880b6835700440f041a7802207320d1c01113c5067e00881c8833b00440e34195802207120c7c0110385039e00880e682ff00440df416b8022))) (q (ReplayFast.packedGroup 6 0x12fc2ce88390a4203fc1cf852f150615ec1848a3b002513fe54f84fd8a4a2a2a1c5c5910a422a9c5578a9f0a52149453d8a8b0b5e07cc6ba8a7314ce13fc1b2838b149a167c1c8857501aa23a21c5caaf0b2220fc08085af097e15dc290847109fa10441c544fd8b2203b4069809f09e50aee3638a1081c30aec07043338ed2201215dc57d106e0f7c1ee80ff0b3e26644b682df025a29ca014c6b71509004e40b886a801b292400984db001a15f41ef83dd107216749838333096e2934092802914e500360068a8b154e004c26d8a4912fa0aec54144b582024a2c9f8841788e2027a15dc59d107215ec15d43359cfe11a4421803527be029c29a83f5082d004e00480131525061e3e883352985004e25a8a9f030e15ec0098a82898f1c543054013898e29240c384b5001a004c4be857b02022fc435e8bb8830f003452484b500262a9c2638a490b2e061c0f98aae830f061c5394335893a147a0c3c4c71492149c5578187066a167c070418785e60bf41838a5514da1f441d68519030e4e5c52684fd2959149e26384ff155e0cd42cf8a490a560d942b0856b15fa149c26683bd15d218d427e4527907e04044ba89a30b8a12c4293456b910a27ac8db879d0ec61bea2b0c12314911386270928a8a57048c57244ff8606299a263c00d1515004e27f8009178a004c26344ff955e136c00984db024615f457f812d15da0dac2958afd29b62ba417e838d099a201495789710ed21adc46784ff15c914ae5768841020211fc293ce7f15e9138629a84e08a330ecc3e894de8a2703bc52644ff89fe1c64151879d0ea219843fe45059cfe2d6a27fc71913d64efc1518ae489bb21f44408719116513562be8303216a25e225aca49001a12d45578aa709aa136e0048a9288ff12c423f44d58026131c3de830c898f048c57c44c1ab8a4e0a25bc3df07ba03fc2cf9306896b12d4a518883177e25f45e944b5804e0e1c00483d907ba528c4418bdf17d215ec258924d0d6e12144cf84da88571c5401b44058b8a264c4e540138b3e004a1e7c36b09990cee76d850b0a264572014c57d106e0f7c1ee930706764942009c0ff07ba0f7c41b857d12ca27243cf400d80122a4c524800d0af615f45418aa7070e004c54f895d0f123a4c0138aaf118229cc54d8a5b072611a40048a9324c255643f78a7a8027048c0048a93001a15ec541857d154e0e1c526801314ce033ca27401380122a4c006857d154e004c1ed857b15060f3c557888914e60e441c3895b15360c0c1b283bd12ea268c81284b3246629ea009c009152600342bd8a830afa2a9c1c389f107b20f6c9f691b7138a1b643c08a670086004c52683cf155e00a43d38a6d03c219548ae84d3227d00a60048a9307be0f6c01489b112b216fc53687cf03c219548b0401380122a4c006857d154e1f8427690ed155e13040928a72801b002454983db07be00343ce8012801b002454983db07be0034009c02923a2272c817400d80122a4c2cd800d154e1014557801311062a7c3d38a6d11062a7c4448a7300122a4c19a82f30606557c533440580122a4c2cd88390577131c070c1231499004e0048a930b360f7c1ed90ed149a51bc1d6840514d900360068a6d00122a4c2cd83df07b612d427f80df0576293409284d514e50036215883700122a4c2cd83df07ba0acc25b84dd106e002454985e7002600341ef85df07ba045c0708125121217049838a731436272419984d50f6246443f3884a896b002425a8a92896f002425b8a9288571ebc5368009152610ac54f859b2026299c1b885052b6629ca263c3df07ba131a282c009152620dc2cd83df07ba049426eca4d098f03fc983433587be0f742e084c7138e0cd4199899889ab15f41b584c6899315f43f88978898f0f7c1ee893506760cf498342018b1e080225bc3db07be166c4d444b5a3a2272c2e044838b66084222ac5b3040110ae215833b098d113e4438da4885720e41ef83db07ba16843d189ac801304cc0048a7286a311ac02142d5aa3216149324131a322243ca8c88a312c100260988a7b00121582051c5a70a3100261a88a8300122a6c09784690b1216a4098803501463dd452482d5154e52a437283d38692132442d42d581fe0f7c1ee88370b0a0b544cc85a30a662a2a051c891113a0f4c5578aa7001f0b5c16a400987a6045c0848009090612d41b48391077e25b416b8aaf07e22a9a004c4550ba212d421583690a421414004866f07220f641ed800f089e4e144cb400f872214841b4842b0e5616a43f086fd001e12dc9c28a22801315342a4852106d210ac337872b0b520e443f0835102620f641ed8303284225b44b7897312e246344ca88d1119e047422787ff26761bf437f8009001f48044da84d521550026139872b072203fc1ec800d001209fc14388bf001e01bc0d086a109ba4532007c00f001a17642f288db11b227bc47680a303aa1b4439a450586d210ac337872b0fc20d4409883d9001e003400485df0bca0f6c6b8896d12de25cc4b882d7121e475c4ca88d1119e0434b00844f2402487435b84b704e60c0c3ff828709ba068403788db11b2239c4f980952b4e1cd40ea870e89bb1a8499f90f2896f179c009800d001217640609215118a236c507806f0eee0c1c3ff44b586d20e4422a83a32939126e01a8104891713dc805445586a2) (q (ReplayFast.packedGroup 6 0xec9b342c1873e20e407f918d12260b044b143df80da4d921eec26506263ffa1edc36b135e0f0c26643d9801216941cf8365077e25b4489886d10d618f436b8a85051e1d9c3b6870c867b00241b783bf12de243c2c28e6d09a23aaca8c86a700f65704221433b851e577a19bca7721190c262c1839f125a3f84b0042d580121da402d91b3290a28cc05480bd0782039475591eb120507ce48c8a3b2016566c0bdc79d01aa10a200fc54114d500361b58a388013002400684fd02f6002429084bf09b600342948a7b25e610443e384a510e21562004c009001b007c54f400983e605ec1d9801f0612136c00482d509ba1e7419b859b001a2e3c5c287d116ca0cec5468b5705f2287a19dc4db066e166c184800d170a0b540bd801f03e600241ed88b306761232006c4db066e166c545800d09b615fc004817b05aa007c18481f3076613743ce833d080e1f441ec85c513a62354335844d16a611fc5468b7687b300240bd82d5003e0c240f983b309ba0f6438c956287b3136c1ec84ad067a11fc004817b05aa007c18481f3076613743e388b3173a156447c43d9801205ec16a801f061207cc1d984dd0fa2003426d857f0f3a0cf420383691082040c226850505fa0e3454692af0d121ccc0828bb0867b0b54553433785aa003426d857f01fa0f7c1ee8337260d0b560bd81f329ca2a6c30283d909b60b5419e43d987b210cc53d444d82f621040f981031cfe2daa219c17b108207cc081858f09c1007e00f817a867b00341b484db0afe03f41ef83dd260e0cf492842d58b362a2a13bc4c32aa1007e0f982d5003e28544418aa6803f0b5426d8a8b154e166c44182770452007c35b84331535007e22681f30612220c4ae930b003e27141b18b6b1706580c5ad42d58aca0b52303c90d138e28a475594d50b850b560068377106e136c2bf80fd07be0f74545859b260e266416a85210a4624344e38a29017229ec75585c329aa56d45414565889a07cc18484db142a222c5398a9b08fe4884541959114c1113642081f30206003426d857f01fa0f7c1ee896d0c0a113455388371332166c54594cb153639fc23f8a82889b25bc487800d09b618148c480b912ea268c2b280730a421132302c30914e511367c88a8a880b0eb43e884dc87b3136c1ec83db0cde12cc202844c8ab30f641ed8411039e0fe489f41f383e6293225bc53505dd0c260f98129149907ce00684db0afe07cc18484b7066f20dc5534309861220dc2ac4309801a03f41ee83df09b615fc2cf896714660cdc184876312c215660f98aa6866f136c2cf81f301720b545534309801a07cc303852109ce003407e83dd07be136c2bf859f12ce28cc0f983370d6e51641848bb907ea27ec5d084bf0a462f3a184c00d01fa0f741ef84db0afe167c4b38a330d6e516418489c90ab224540f98604866f003426d857f0b3e0f741ef80fd0ab22454290966f061227244b38a3303e6489c19b945917721816923908d167e09345f34337801a136c2bf859f07ba0f7c07e8559122a043c18489c90b86120454141f38c0a0cdc2c7817b03e629ca0bdc17b155d18261d695348c0b045c006810900122ada2efc5b3040115963c4858f001a136c2bf888312ba09dc1a18363021a02e427384e50c52159443e887f0d5604e219bc5df022e2a7c006810900120cda2efc11702f6003426d857f0212002427e84b7026a177c55744fd89fa136a2efc58f07b222242ef8fa509a63fa2289c52102b905ee0bd800d0a263a4c302860786ee2a9a302c00d09b615fc3028915021e043405c851302f616741ef83dd281a27242e1883901fa4c1c290896714663a4c5538961109a53543b186b7238e2a0a289c00d09b615fc1ef83dd281a272451d8a9f1b4e25ac5458a6d0c0e0e7c1ce8a4d0a263f745304607801a136c2bf83df07ba20e407e859d260e2a7c2948a7b281a27246d38a8b0a4228ec070417b94e6136c00683df07ba50344b7836902f50aae3c882aa8c0b003426d857f01fa0f7c1ee88390b3a15621a5c1c317b2073a0a6c3a70b660d2c0a1814d10f918063df93a90aca09b407b92f10e2a1c4405995db008509b613694408bf720fca228eb307021e2c2ae855b0dbe1b4c18f8139069a1d8443c8715016508ae11586df0da617ce3e087b7008517a635b840a8bcf12fcb1545e58726556c7d742d5801a03f41ef83dd05a9177e1bd888910bd17664429643291916fe26294688b330e143e681cd014a1bb40b1942c8abf1c442af456b870a14bc03281cd0ac31bb4431452f88de1b6c510452b8fa21822293c3fd039e4eba28cc7e5109513762d984dc89ff244c070441381721a5a1f0c88321d90c361c18114824316c40698120801b0024549800d149105769ff92ee81c31044436886b0dfe1e741f040c9870e220c01b815d01921aac0e2401390e20722006c0e100260034553838712ba2aba006c01301c20034553859d061a14841288387249a1adc545852314f60ba42198a8285d30fd44f882e9082638f2219c3d907ba15ec258843321190c360138a9a84a30e1c926883f0b22040425f830d08ae4a2ca0d87b704a10e2e1fa90cb0925049625f830d00224bd4b3f401381c22a9c54f800d01c213fc6ba838b020214845338013149a049453983930d6a29342ce886b12d61e7453685132c6d004e006852914f6) (ReplayFast.packedGroup 6 0x225c0334981993e32ac2bd842f049a32924adc95b18c916661d980ed02c23e1c32f824506520a5c98c82ad0b32214476d495ba9ca327c652895b189e05a44bbc1231801256e1d9865f0b6212347c393ef1916256c16e8325048a42bc61b495b876603b47c3865f02c206be1228c37065206ba4acc1232225253e3668a84929331245fd853118e524c65fd8c73125f11ec63748d791ae303a495d65d189124861c79558923f31249238bfa9217317c2b98c10906720cc6084909920613844198c0c920720cc5ff48ff87021e5442e48f39db61234285916491e31b2439b422b8a6e08ac72348ed848a1ce43388c3691d31b2478848dd85fa25ac1e188cc91af1a0c0208c0b0dfe0032466c367145513061b584c0919310441ae48c78822542422f442d8b3a10b2462cf391187322c3d28ca69183316c4b58c4c917b52fc62547f38afa1fca45dcdc70d8a37223c7d5150f1e010a0d3c8271cc2372a0b8c1a70d2d01260b880490d2d22e696a81d08d8715ec36148b58e0e1a02456c8452af1229e35284e88947432c25148a388224bdc20885ad294a13ac87086b08e37241c38d81ad29fe055a450c5211af50b8683491672222456c0d682e080a312fc02892f2912b20fc2c7928a87df21041f7489399c231c42178cd881db4ba4074812108e203b2444c5af29851b5e20892f7030e1b5a394c4110b5a117ca579505273117866208c310922311a02cc0590bc1115e2628456830f16b427584a50946438428f81870fa61ac236bc5ad094a438499e851e89d71044852435d8b5a129425193d708de0d7222bc7cb09d50d7632992b480a3014427241af800a06bc82481a5220106be0d7903e86b320549ef41ad86b21b5c82781ad220d065e478917b032e4f4ca6940079cfe115c421835d000e205410546b18d621ca243fcc1710f310bc61346878d0e117a225c57d0af6377221fc37106de342a1a5c44b087e414a0e3d3e5069a00dc3de8bdb0696071a0b1d3e302c521de47c8edb0f8e073a361c4b1085d0a8e25290a5052e1c8c0aa81b10b7e1de2123c5af129d06f63cc86c282c716b41be871905462a3430594c3048e10641a687c7037a058c3cc94e290eb0e4c1c68d5090e31484070486b8b2606c2433c0d5046d1f062ce8ec92bf514ae2d7852a8d07222c50a465f91062852077c6e71c8d019e11a85ad12662f6c4bd855d0ef606f40a287c10d06106c32f851f00ce091c07781968edf27244e988d50edd216ea5c93c290af0e142c785ad29861c7c391806510c64bec3bc4855870a163c25f85ad0f8e1f3443887790a5f14bc281484f839e14ba281c06510c5127624e85028ac30e143c3856090670da4282482b86ca141240ec81d2c71209e2cf88d69043438428f481d820216542348492830f16bc0c3481b8b2e0e0c0aa8723143a1de400985be895716bc03b84ab0f8e1f34237877903610b7616e82db192e0c0c63b42dd99160b6e16e82da90330d54987481784ca0bc240ac6ef0dba010a36bc6d706b120463c588c08927242c2494293800e0a4a404d3f503122cec89c40ed81da034c03680808ea715f42bd8cc28d1b326c17a8c888d0f1a1c34680428d870ff46db42518a6e0942309d0e10c2518fe3bc8a1c8c2759fc28f85210f3a18fa008c4bf002259fa1e3c3c70c25049629b81248c27244c805918d0b8e4d8cb1283cd0ea6184cacb86c28fe70dacb2d471ba2f64f4c46643cb8e360f2a3f8c59d199d1fb60c988668fd30cac28e47e58db203ca3efc18300851f5e0b48c548fab06448de420384060aba3dbc6ad094d054e234875902a51ed65ed81388d3f0da45064151829e054434f47b1876616dc3084617933e185a158c0e5002b0ac400a479f8b2e1df644181c68ef31bb436d80428d831d8c0aa94a70ff5199e33386c10e751dde38086bb0e6d1dce3bc866a8edf0dacad594208ecb27244e995ab109d1d3e1b7810e8bfb17bc2fe474b8f760efa3a4c2f31065149e42085b70f1a149a3a3d2e514311ad6449894e8d3f1a7c35a470f8afa170c8ea93828e1b19c418287fe8daf06d4ac944438dae110a381c695105500260048a448df7002445e44438012110a16cc00905b11bce00492408dc300243b246d7801257020bcc00902f1005600480148da3002446346cf801222d2361c00911fd1af6004899a8d6b00244d346b38012275234fc00911851a7600488ba8d33078c073467f9086056a33dc3ad0ccb2244a464643813e59ba2a2c5450c85196e8c888372c4a196c93f465d86d60e3c1dc896f106e4b2436381d523d2196e2a789e88ca30fd42a3966e852350ec148464b85de20f2323c371131918ce2bf8d2a890f121c4254137911604da316c2652009187621492d7094118664de91a11fd9104e35b801c851b1d8c209828c828716cc0a146178a9215443cb959909ce1adc359461191062f6c0a1460d8fba1b24047924706725204ad14605896653e20a1c87d0f6a050a2b2c96f0cd503e61c988d31f5d02d605a80f88ab30cac176428f851e4882282c38f24a503e603380f889fb0ddcb2d44e185fa0cb20e3cea3038d136e326869e826f27ac38c87b51d4604dc0de868b0ea1130e02d8499813611fe4879191080d11364b689c714520ef43cf87f326c510ce2cb86f1118211a4b1c84df0931101e00483770b0a546408793530152)))) (q (q (ReplayFast.packedGroup 6 0x1f8c4158c8684c3167c2bd85c313a623545e3892118ba3d6413041c580ee068c2cf85c313a6235402c82db03890cce1268c4c85b72484126922118b907162e189d311aa16e445989070196488464c40cba4420cb417e8cde80b3016463480cb11064f941a1895c819701640d180770722330405b8677187609144908c52816f167c4b68975231a268c08d85c501aa14a42658cac80b3032c03b81a30722167c2bd85c3138e463408d89d311aa39842fa8c4900b2297406a857b0b86274c46a89c9121e31c46dd8c61016e2fec8c49601011605be05486fa819700c42dc80d300ee068c2cf857b0b86274c46a892102de220c06580591d461c7c0e2826397c62fe20b7c59f0af6170c4e988d512420e444e3918d023603540b78c5b1b760cb462582f305fa1824626416f8af60e442cf85c3138e463408d80d502de170c4e988d5121202dc16e832c816f206c05b41a3806230840188c1700ee00c40d1826318560c3c60a93e305b50c3e1c7894e85b730ac2bd85b9080a306c0b18c2905b60ccc60c42cd93a623544904263871e30ac61381a78d8a2a120d1c0770062068c0d381c78b72034e38c855f110a16bc20c80d32c91069e2d781a729861bfc60a8c271242519447841a7871e15ec60d8c1506ce075449085730a0a25bc5fa85530aaa22fc12d8d751831068e03b803102de01641c285af1852068c4ba89a30b8a14842948c1f097e163c97987cd002615aa0d1cc1b09c230a203bcc6500ee38ec01885b90346101460e839b0b3e170c4e3918d10ce046a0d1c0771c76068c1cd859f034e170c04e809b138e463408d8c9f04c609340e342638b3e12720e3ce3b03da167c2e189c914de32a4652847f0c8e30046ba8c78834700c460e407780ee31920b7c7d110ad01de2d780310b7201dc38c88850abe52344f580d38c160d0c0d1813480ef00c403b8c1d194a167c64f8c4f211a1b244e688d111e21cec37f94a5193a19bc65380cb910600da03bc03100ee15ec64f4077994a30742cf85c3139a234403b86ff00b223b46534077983a0e6c2cf85c3138e463408d80d50b5e4b2c34b80cb110201dc1a7936501a5032e3e687c70ef221549f640b78d2e165c25580cb018a10741ef80b681a7107404f40599106071a022c30f026900c602c80450062034c63987f318e9034e7c3812301a6048c639829b1f0e2fec6348c6318de0e34362816f05f605961228c308063098c0188059008a1d4c0b2836b2cb6048c0744263806201640228123053605e6889817904c606ba14dc3b30711098e1c792c9150a1b1462941af997e31642b98c0a82f331746618573181d00c6018804512b201640b28179049a1fcc66e4179871e10bc54286c519890596671965b06d2048c6074031876603b4022895900b20e3c7c3803102f205949f187bd008232fc37f92211cda25cc4ba876311a2268c39c85c50cc214844178263048a0c820b2cf87191e048c602836b091a0ecc1c785b909ba330428582fd02ca37cc45989810ec621dc05c840309cd05e602c803106d60ecc0768f87024601144ac838f02f2235c9f187bd00821bfc38f8723001a325425f8537032a4bcc0d7800504c6320c40382871c99098e29b95152822100c0e741af91c20a6a0bcc48d076616e426e850b02ca22cc43b88f911e61bfc0068cd90a5206bc6594031876603b4018812300b20e3c02285b9181e330c1b48179142a4f8c0208cdb0dfe0efc4b9897511a2268c39c85c50a42232465b867304c3091462241799f0e32640918c0f091a03541d9838f09ba337c3ce850b0cd60bf40b2896d12e624b466d895111a2021416682cb0cce1ddc131826102f1016602c8c6487131c64ab18388893b327c654870f189d016624e8059008a38ec6558ca90b3a0e7491e81230b861bfc60089c909e70ddc352845a893b016402293e300821bfc0918c9f195230046528377147101660228e3b1f0e0164655839d118901667c38045144a01620d7c403295d016624685b907661374285816500b2327a0b2ceaf0e32231c7d440599952048c6008531189e0ecc0768f87116621dc0b281ae808b0164022895b024631d424e8bfa89c70e3c6088cc520f6317a02cc04512b6016409184e3182230142ce857b0b8610bc4e98c0b11aa019c4908bf889c70e3c47e80b900e501667c3812312b6011402c80e9093a30345fc88dd17fd12762bf82a386d2596a074c90b198901667c38123008a256c02c8c11181a30145ff87a50af6465a02cc24d0afe16e4458889300b20bf44e283252251016664d859d120501160228f870246256c02c80d398922fec634944918c501667c381230766197c0768bfb18e2318c335896f12ea243c4d191890b8a02e42948c6709d613ca022c95b054612340748f8702460e3ca72865f0206163c44a88ad08c611c40f580d300b230145fc8bff181a302c2bd836703aa2484364850512de25cc2a9855523ae267c45f88d12b4e121412d89450e7619c402240598b1e12fc1d9865f02060da44c0849d017225d44d185c50a42138c27284030f2e21dc42980588acf31442b98cac893b0e3c49083bd189a0bf462d42a39f0e197c41f81030b1e22540c58855277e159c24e85210546171416e965893030e3c47e495b98ca26044ad8c9f1956313c2bd859d0b862724487924712ed26064ad898080cf) (q (ReplayFast.packedGroup 6 0x142c22f86910e5103a61c68c94819715ec01884b1095a16b40e180cb01d206bc6338cb5183e0e3c2cf83cd196e0dac1878803089a314463d8163097e32e48568521124d0f361c78c1f196a16e40698cb9079a14840e285e7180625b42b38dbb2c6a31ea1e6c3cd25da0da460141af8062070c25684b10af6032c07481af09ba140c1c9859d27f230ac614836b124e113429084fe8a07338c6168ce106d6167c1c8844d065f463427085c6835f00c40e184ad096215ec06580e9038606bc9fc8c29065e140c614859d072610442d6852101c212fc521851511aa1f2c3e98dbb0166566460c45038b3a17044e988d50cee094c609432f9852306c4b58a43038a23543358bf4835f16e406981c3185a33840d7832f060e094c623432f8722167c28141af86ce093462f40e999b231bc6138cb3071e167c19781af192a0bf40748cdb06d6140e2ba84e181aa132a197cc2727f233720d7c7d1120e0b6c290803881d310442cf8c6f071e33642d682fd01d2148425f84cb0a2a03543ce85c70aea0cbc48d40e98b3e0b6c49a836309d60162065c57b006212b40e180cb01d20a6c0d7859d038e3e1c65a8cb707b632320e3c4110726529437f8d7b0a421d1422f41af99c633840918f871822326c307856481d3032c01884ad038653940748cb51972048c7c38c0314fa3232074c0cb0af6070c074859d035e31c40918f87294a2fec63186ff06d20bf4abf41af8b3a0e4c7c384eb294a1bfc3898717038e21b420c8a4305ba346a074d4e518ea048c27594a501d21c4c38b83850dce140a065c031096212b40e18c6f19663e1c64a81af19b6032c091896f0c1e302a0d7cf87192a13ac6378cd90386048c0d784e112da244c4b58cdd031615ae29a88c88aa715f42a9452f910a157c297455386d624d2297c381083202942ae885d0dbe02cc0e694688a5b0dac1b48d208a3f0e3c1c98dde8a27167c51d89191392402c9e1959b0b821e7437f80d50a25070e64f8031038612b464e444ba706313a0e1c1c3089600c426e81c88387048c0e144e78a7a12d625f82be88b30e7c22c41c3838600c464f8ca90392300425a80778a7a01da25acca70c1e28ec25a844b09bb1c64a5244b5853632ac7c3896b1915070e0e18c9e838b0e1c2cb8101115a07140c343cd873a0f346bd44ab8b5a20820e1c031095a070c64e43cd8dfe061a0e1c3cd0386112a02cc1fd01aa016222cc4110b5a4634489811b01aa529487086ff29d2147a225cc1d27f232aa1e6c3cd193d10661c080a510bd0f3601881c3079a12b420c41c7873a071a20cc57b18ca32ac64e8839073a048c7c384eb294a300464586ff01fa071c4998c4f03aa491c1b9890d1226258c4b5825b194e26fc63c41c79142231a0e1c1c3038e0f360e4803085b707f406a86d68393327c2588ca4838700c464f84b129ca329203bc4bf0b5a104434992f32c4611641fc85f3028a461202cc5ad0822529487081c90a3d012e3c381c2806300c4276805900ee0f34025844b05b50f7e362962485b731cc63a8c1707261674b2991971cc2170c4e389c913a646348c888d50236016c1e3404b879a01dc02c83df083212ac1c8859f18d231d42bd85c32ca6465c4e389d30dfe1e748c688d50236035416d804b18c10b6e2cb95152536556416d8c48895712ac20c83cd07be0e442cf807700b216e46348c710af61f042e19653232e31844e389d30dfe1e748c688d50236035425a824d125512d64589559236e4fb4624878305b512ae03b805918e9106601892ca87bf01dc0188c16879b01dc6324389813e1a5a16dc8b70ef108de888825326f9071638b81ab00ca1cfc50e41878b2e20fc25a8696816f104497b818680ef01640188077016e07142bf857b0ea6094460241c5838a2f1c11b8ce300962f8c6439467181d08de0e2859f0b86274c46a89210b7208dc16d8c5f009622f409a42db8b7209864c88134846f167c2e189d311aa248416d82370b5a0e3c2cf85c3138e463408d80d5085e184c0258be30836320c60595150f1618fa11bc251106507160e28c2c816f01dc1c78059006208dc130857f0af630146608d7518fa02dc6dd42618062016403b82370b3e170c5e389d311aa24841308ce318ba10bc199c24d19b5098602c8077006208dc201838f0b3e170c4e3918d023603544e988d51242244c130838906660f341ef8c4a88070d943b843df8dce0e146449653232e16b437f879d116e1a8c352852e879b167c2e189d311aa2484132824d18b619dc6178be306264b4c5fc438980b201dc01882370b3e170c4e3891313a6235444986770bc2167c2e189d311aa248412282db98b210bc62f42619242098416d824d18b50b6e490896b0cee317c1228c4684c313844494237984230b42bd81c58b3a10bc2e18c2713a6235449081a3849a305203bc059006213b46aa8c9f195630742d6857b10720e7491e8f3901fe170c41386ff138e272404e918d0d464bbc08d90ad08c625943aa853701621484653842d01ca14b425e405980ee068c02c81c50722167c22585c3138e463408d80d513a623544e4919118d231cc1b5870f109631243b18261046e31c2130c3cd05e60dac40184cd060e3184631931d1861071602c81a300ee07145e38cc2838b016403b81a30af607141c8859f0af6170c4e3918d023603541308bc71932) (ReplayFast.packedGroup 6 0x167c1cd811b01961702008c011096202dc63780b700560a540158015002202dc0948c1718e615ec289860f00b102de0cd8011096200540158cdb025204b42588c270962167c1cd84b51816183c48c84e102350046015812d002a066c01580b7002204a42bd8c2717ea30ac23d83770d8a28c4519898d13420f042a89519090a02e41f484eb281502de05b857b0b3e170c4e4919103360054015812d126102de2bd859f0b86271c8c680110736046c06a80b70a7a562a05bc011016e15ec2cf85c3138e46341cd811b0197035406540b78b3e15ec2e189c7231a0e6c08d80d503360044211802b09da093c05b8411294a0b6ca6b915b09564444a7583d1078a1c6ca43830a816f167c2bd85c3138e46341cd811b01aa02da14ad03b18e9032e290958a802300ac00880cb00560054008825518e604b42bd859f0b8627248c8892f17f5032e0948c1680b304b45fd40118056016449f80150af60a6c12a801101960a52008c57b0b3e0e6c2e189c7139246348c8811b01aa0b840088cdd182211ec67142e18b3e170c4e385210bcd0a6e0cd802b00b224fc00a812d0b8a27248c8890f053630449238ce328b2092445d429b8b8a27248c8857b085e092415f4295825230b20cdc2550055058e6148529183d016601582550af600ac02c83db02c6066ca9983d1074e1c6a0b1c41b07b61a840158059025200542bd85c51392243c20285af130e293c37f8249025a0a541708163053612e2170c3a70b5e21f486480d507a24594a43850705c110162e289c712260f6c350802b00b20f44202441b87b61a8401580590af6241c0cd85c5138e0f444898405a252459c83481b50bc10f6e127802a8713195ca3f437b8f320344ac042bf98b24e0c66d42a18d8a1b2462e429b8d8a1b246a142958b8a27248c8893083870f440ab40b18ef6010a033cc670a5231c201cc0b103850056015825500563a4c01c80670af600ac00a84b5033704a40cd8cb90a52224a0cdc5210b3a170c4e385e710fd02c641f82a108e210741c44015807212d42bd80150b3a17044e3802b0252019c0588c6f073a309c0e1841b083a093c0cd83d114ea32542168892816315ec094837b085e305c2bd842f0b3a17044e3918d107213b407f85ff220a0a6cacd945f0836016c15f8463052a02c498342bf8dfe4bba14ac58f0af617044e4899f08c611bc98380650eaa218c25e86b711ea14342444015805604b40338c7519ba019c01c802b02520dec27682bf0b8a272c46789cd11a22724487858f0af632e44498c2d18222aac337839b27fa0a5404e809b128a1adc43195990ec632243fb87ff0e9e366c0458a170176005215fc4ad0962394a01cc02b04aa00e20e1c913231a16b49fd959b0386402a14dc59d0b86271c8c685ad27f64414acd81c38ada2a5202cc3d7005500e6033802b00b20a6c01c81c285371674094857b0b86271c22c887e838712c42ce81290af617044e38459184d058e6a0924719d1032e094887880b300ac033856b0af6016401cc5210071016663a812906f630b4208839b214a016203bc39d182d019e01585af040100c66068cd902d2316a015c02b0196019c0188077198a0494610402b82c6070c03380310056330c6628cc1195a14a4493416380ce00c40658cc527f23082018c077005600c40e1806718d20e3c0658c2102c64f8c273818682c7167c661836b0ea616e466084051006323c63e82fd100a033c2c884bf126a1d8c50040cb824601de0e1802b00ce14b48898c69071e032c662807718424bb429085e70a2101de0158067180a032c662859d038631a41c78cc300ee14b47c38c8f07b633040b1822b85f6094c61d4163877a55fc4b786ff09e5032e03b85b9053604d203bc0310386019c6348187180a0e3c03b80cb184101de0338c69038632fc0158cc3051e33140188187082216e487082bf1166058a015c02b045601da1acc46906b1004629b801085d3150c174438b8b1a0e2a033c47300cd149e2fb88b885430404b10429385420a4a28ac8830f69142e08185268a070df440c44ff8b6618421a0c3b706810afe29e82be88b7210c3c6443f86ca10fa215c39110e90f3644185fa86bb222c215426d8f7209b2197c8850c010c7e1bb845a838f220c18f411985ea04620e2c83713cd012e1c88574805701dc033803100560f340c3402b80ee16e4441804b0cbe00aa03bc06719820cbc1ae81c300ce01dc6568c210a52071c0e28c0486bb0cbc03b8067038653946568cc1198a14a40918f87180a323c17e85f8865f00c40338077030d071e2bf92a4830f32b42598cbe81a70e3c1c88d4680ef019c0e185b900ee30840c380d327f233120c3cc69071e16b40658c050202165c1c384bf0a6a061c97980130d621f4ca7540cb86d20efc197896c80ef070c033807729ca331409181c70afe301203bc1c300ce33046348411197e048c7c38c05191e19ac4b68913092233140b1853506b9019e01880cb00ee019c27f84b527c612b42bd8c1f196e32e4289860f024a300a27fc0cb006201dc11584b480cf01dc0658031038613fc03384ad18ce32dc187824d18a1019e256806718ce159c0918c0289ff01dc01884b5896212b4659407780ee032a1e6c53d007101de29e8077096a00e6a5288a30ca600e20d7c38f07260e446a5416390ee3b6c1d98411091a))) (q (ReplayFast.packedGroup 6 0x1e043c9817f099e213a0bfc7810f2605fa059c7c9028202cc47f41e18e2a078224ec26502c20df41e54171862a0994081817115520794a4a877f02fd12262c787972b410eae2ce890d121e245448989c9146a4f0cadb85c287130e5c3d38f7086c30c5431641eba5e2178c1c487e2803323e4388949b1db60ecc08188410eae1d7c4bd8361003207aa0d5c1e10e2a06aa162c3810f163acc18a82650dbe1b4c8e280f30e050a4e1be810307560c5413292912b3a0aa4a4b9495052603cc1624485923a2904ab8446f86ce11362588770885b0e1c2cb88850e3217648ef89eb0eae02cc32c84a4884312c4282441b870a0994a4b818c82e3040c554831502c251aa00cc0210919005e00c801702e110160e784a487d320944119032838f0df442088830f163acc5ed86db038d0f6e442897b0abe3b6c47c86530149063613283ad062606321d8c2650f2e0ec415743cba322243ca2643b181a20ec20b0c84106fa4e040f181610763039c246418da1ea02943e7818d2445063e3768851031d0cfe50e86ed031f1b6c0c792fb02fd020613283ab020624940f1837d292e020216ac89713890b4e35184e4858b1a64981429586ca052cad3833f051109469c083150d5e47f4a3541c98a860b120c3c69d11dd020618a878b292a567407980e7272d00ae3d18d7c8023004404083b10b5e21040158405193e0f6c0e481870af215242a6854f0afe1d4c6028123140a0e1c0808d751842330463e839106ca0c0c6dd804b12da25d406a89511346171429093290f3a1f440098c8f04b6277ca38418781020f6c0e4802b080a327c0088187180a048c610859f0722170c4e988d52ab20b520c3c08107b607240158405193e00441b48187140a33043b88c211f0e323c33589751346171439394a50529061e1ed8081080a00442dc8f9a810300ac66282d307b6061c2bf8c0504a200ac16981870afe30146ba8c7d0022048c6108405193e16e466095fb12da244c040896b191d061e0158405193e00440c3836705ab08cc6294187802200ac2028c9f072616741198c532ab225b4928965d122621c40c341f1872658b41b59493058207c4a2c42d38056330c2028c9f07b60cec65f42bf86d60e4c2ce892705a611344b7891323221464b3142a38966171214dc66f224d08d61b3836919e1072601580110536061a074c89b137d02de8d98a29231a566c16a945e805700ac0088f870252048c11a84ad096208cc1ed80b7039232cc20e8cdd01d25294486859d156108d60158011024604a41ed8233046a1c9cab242358af608d415182bf0b861674608860d19b90afe4e489d3121e2354923842107263042151cbf90546317a11accab1802313c652859d066d058e1c6828280570afc008907d057e08d40158c27080a30740088c29046630541b381630c6a12a439394a518361e7460f838d05fa203a123c3670fba0ce400a4235857e00ac00883cb1852101460e852b18360bf41c68247110a30ac11a92af0d9a305215fc02b002210141208c270962307461683930b3a15ec2e189d311aa55640cdc233182904960968bf4805704940158405016e167c2bd80110b8627344e988d111aa106c15f8a050472066c1c8955918b619dc617419b994e3294627819b186d0f3e11c8c36878b2fe42fa8c00857f15ec2cf85c313a623544e49191093a0afc2fa83df18b902de00884ad09620a6c659402b824a00441238885079614ac01583b10b3e08d41e784ad078a02dc36683e907224abc54682dc87d3004401584dd19390f3e2bd85c3093a274c46a83cf0e1e0d9c66f84cd19310f3e62e8c5b079e313211ac23500210f1e62d92471819049620283db0b3e00440928cab19ba42344e988d50bea098e1198c5e824b0f6c1f489c712264f0c37f8125095a12c4a528cb2824b0f6c1f4840508360f1c09289d311aa2724487839f0842098c6274421a48e556460043c788360f6c1f489c71226402c4e988d5080a00442dc83c72596020446085f51185107662c924718150f1e1f489d311aa167c2bd849d0bea0f1a20dc2330021101e66d96251949101611e801087d3167c2bd85c3211a17042568521084232ca05bc0b718a10f6e1208010878f0e7c2cf801109da170c91e8f39104e271c4e489d3231a464446a959b00b608cc24e83c718b90f1605b8cb686170e4caac42e187524a7a0b1c29b02c50886364811583f2023437d4081922646341d488650466566c9e1900b116208e406a86ff0f3a4fb48db91bd0c4e064411086f70d5a020404f8591022a35d41a287e885b70c549a8429b8e4e5292100c8d1225d066e364912e816f1c74a52405986ee15ec303402b8b5e1ad200ad247011e552a008c01118d2004400a80b70af200ac02c8455053501662bf8059005502de01581290022308400a802b0b5a066c008859f0736331465f893f198202dc2948cad0402132c66180d5023624648c8803f1b6502de0158015002233142d680b70402330a05bc59f0b8227248c8890f1c06027404d90c9002200ac0cd8cbf14fe00fc20380ca802b00ac0948011002a15fc05b8015033600440158753197e3a4c24893f91982290465681871346439200ac02b02520044610819b002232fc248842f1482061c48e89a300290a6e0969112852b14a465640cb825a301205bc12d19c901660968d22802b) (q (ReplayFast.packedGroup 6 0x448c842847d2251058e028812f070a162c44391df040e06fc1a6818b0ac601d42d58245149e1df4194816305060a9c16e832902ae091c84b9107209e44a45fb8c1314a230cc05e80bb00ba026c25786f2850702e4123c32902ae30dc5fb8c43186a19ac49e879a82c7055c618405182c632f466a8051048e315c298812d1811091e124805082c704cc028415994ae08340958163182902de62f8531182102b66268175185d014605b80ad195233540288cdb19860564267812f181e0da4661858305d6337c1d685ab19b60e441df896f12e625c448788d1119e043c08680b9050612041228c450ce20c1c12387348507330c0978c0f0b060da41c88cdb05d6337c1df896f121e043405c8971119e25cc46883ad0b5609146228671060e46d4123c6ff11021e743fc86890ec6148435282d280a3133c66d8ca9198601440accc5d0542091c060c12f181d01466548c99071a04bc607836904660efc4b6918d26ee33341458cc3025e303c2c18ca906d232641c68cdb077e25bc487810d0172337c17e80c1064a161c29987a12326014465b91c3095e0a6a060cca91932337c17e8cdb18e6330c1228c45032e0ca406081750ce212bc8818cb72b1a4acca5240c19952326466f82fd18e631140cb8329215d02b605b80c1015a334465e84bd146a23549108c6d27461604362872d192502b606080b7015a32fc0ac82eb19820f7c1c8828318a64b24208858518090a0e1c88a7f06d604bc60285850fea31f4132837d046631a4910896d12de25cc8c6890f200a0f2c49d810d05e60c4c0a48131187632ec33885a30376046c08e8053045f02a416c415987be323c1c6815918a64b242c281f1825e30120accc8f025e30141198c69244225b44b7918d26ee07c2056c0b7018208bc05681590505101e1c78516850704ac60a8531025e2fd20acc2eb025e08cc1418cd918de309c605838f02b2320c17fc7690606383a0acc38f04ca12744b7815885070dac9a98a3511aa488423b40ad8b020e4405682830a2e3162056c39101fe0bac2c0836b106e04bc17f8a9719b2302c3fa8c8304ca05644b6896f231a243c8c8810d021e101c23c81311992168c4cc811b023a02b406e82d882b30df41b583bd0cee0bcc62090f502b2176a117c0c1045e0acc25c8c95046631bc0978c0b244225b44b7918d26ee04c466444b998b214c416fc12f181508be1b59353146a235491082df045e11de0958c16845f04ac60d838d2b5e556417d8c15045e304a16fca3511aa0b7a208c391234635d463e42ff8d8a16042b442cf911a4f9a060c0b7194632940978c01099a327c2c0837708f628cc1e0810d1462234451788cf14521b1474f8085011614c46278a3501fa16ac41b823318ca0bfc1758ca7082211dc16783ad0736463453786710e6a1bfc444888119421e742d1811b023a266406c8009042613c447b8969018209fc3fb441185d60c2465342ff993e1b1423d8a290a62313c5178a3111a208cc49c918d1d3e322c9bb8ca10516329c25c84af193a10441228ca71916319461b819706520bfc0ba867121fe06e49388734897311ec51888d10d8a14c46278309a25e0b3e1228c36851722343d0426b8f7a0a2a05bc0b704d6335c6558cc519ba338c1418391024e30b2135c0b7059e04bc66a40a38f3a028a017d2c3013e09ac01742cf816e0b3c0978ca2859f0c2405b82cf025e32f2184c0b7025e334205bc0b719ae32ac6628c1119ba338c23d8a3511aa04ac16f8c2c816f02dc1848cc31952303c66a839306d21f7462e84b9099f04ac61544b98b4a03e41198c7286130c246518c9f180211ec2988a29189e12e4266c12b183912e64898233278a3192184c393059e32f460285852592314c18483df82563082184c36b0b4a12e20b7cc1714ba058eacd816f28bd02de0b18cbf19a202dc159c12b184d02de66d8c0b0a6231646528393016e33241848c83056620d466c430987262a5caf9900b27861eb4aef896d231a566ca2f80dd067902de66d8c0b0a6231646528393016e0acc45587a085670df41b58361293902de2768c0b152e336c1598c83016e04c466c89190f8a566c06a80a282c7058c65e8cc3193e33146028c8f2bbe25b44b78913136e07c60988cba82c707c46558c9b19ba058c67142cf8d8a16041c984d083e307c4167812b19a90b3e16781f1061204ac6044309861211ec51a88d50a62173c910812b18ae531c1178c6c861304ac65142cf83e204ac66841f183e20c24167830907be3334265c4cb19c50f7e2c083df192a326c64586c5073e13421efc3df199e304466e9377122e11ea265d4f719310f7ea7b8ca107be3322184cc27183a30b45fa8c2b0d8a0e4c18442cf859e325464d8bff19163264362839f0613160c26842cf859e336c6718ca9181e16941b4830901f2023c639823318b90b3e1cb8581099632ac1678cdc8997169426586c507be29bc600847b06ee3a7c514962901164634acd945f01ae1bea265cca519a2302c2988c59048a38c422943df8b020daca4983de897b334466a8d17194507c665f8cc3193e33146028c8f184216140f883770b4a314c25cc0f9046631a20d5d3ed0dbe157c1c381aa80333b6c00c87da88330bcc36041e1910a157c20c85eb03c112d61b286890ff61ccc4f444ab875a22049a182f0867f16cc2cb833f0d2e) (ReplayFast.packedGroup 6 0x25b44b789730b4a463448991d711a203e49ad886d023a046c636879d0dfe03540ac8cb1294a331ca3680d905b608e46408115187d021e03a8ca319a2315c65e86c900a2334c3068c09024630941c885f512da25cc8c6891311a22514658808727da46dc31386f70d561ab4a818cc7229e4ddc66b81071925021e03a8cd319a232f462b86c9194618346048123184a17d44b988d1128a32c402888b1034a16cc34b80870e6e1bfc0dcc4a5094e105420b408780ea334465e8c5719a601443068c090d2e021c067c0cf1901021e03a8cbd19a231b462b86c90bea25cc468894519620a5c4b791d727d611f4028860d1812021c04681d52b4e25b48c6839101fe2a3c0a581b9192615ac66385a3023a046c04e80d90de605fc50e86f70c523a544f4905883731dd42b58cc6834b334c62b86c9194630942fa897311a225146588971119e18346048cd30b66028c2548727094e1e742388239187e51d433887fd0ff214843b1864282b331b436484af0e7619cc064c239187d028e393933280eb04cc028807502b232fc6528c59014606942ea82eb190632541c682f5019241ec60540c9834a0bac64a85d51906221c09393ed184e0b440648d01199106964438c59197e162c66c844f18de0e3c0978c0b003a41ec35b830323be0e0464140a382b231646528cbf19ba20e41c980a30baa320c9f98c0b083a40dc2c1890f12de069463781d503ea23320d2c5d519060e4c83d819d8602062e11c8c40814705646528cdd0726316465f80a30fba302a051c15919ba05646528cd90726049c613818b231a244cacd914f201603540518cc883170e4cb168c5882c7320c1ee8c4082b305640b18c4f193e31940b4812f1801058e0ac818b18a631a40b1819d034a33120cec1d506ce03e438389210b4a16844b68c21197627847c38c8e82c705640c58c6918a633041b3838f124225b40ce8cc5231a221c0958c2107e214840dc8c8f1ff60ed43ce838118fa0c0c344866f02c506e69bb829a833b244c0ea870713c2453c9e28c8f19763e1c610418b82b2062c2ea819d1892312c1b293f3034a08d462f419d831606740d2c54107e10676097818b02b222642c5812b0a8a1044257860d034a06e45fd85a511d1062e0ac82a118b631241c7812f17f20da41df897311a2062c44382a718a206744a242a7910e27da0c5c38f17f20da41df896d1226317c9e2818a8543056409782a1110e1b243068bfb181a24844b988d1128a27dc60142a186ce18340d28bfb046b03e42d2818b825606e20acc58b02b2226415c415982b204ac60e8c9f025e113c6008c4f06e61b2400a8339248e2444468890d1226329c65585a510da374c4a286ff1942529464e415982b222642c582b882bb31349bb8c5482b304bc2278159198a0e4c6608235077e25b4489914f197646340c5812b1842566c9e1900b01aa1bfc3ce85d102b9056609581b907220694150896d12de25cc8c68913121e23441e3914f054e0da40ac42a78b4a2fe460386c908b2251460141598b06491c3cd810f00760562150c3912bf20f120c5c44f031608d46608cc507260efc4b68913229e0a6e3d08cba834b317c3068c108317113c09581b904720e442c5818b0b4a16a40d2834506860d8c1a38381077e0cac1a0896d0a3a55fcaf093d52a0106e66168bf52aae30520d2c85f23be189c37b86ab0f6d062e62f87dd1821058e29f8cac80eb0144119824502c611e465f8075110e337416f8c6f19b23294620867712da244c1c7914f12de243c8c68307152e24b43cd808b010a0acc0b7d59b28be402c054809d0f4a0ac203ac12f070a162c42f87631882329466c830718de0e3c6058369077225c4467807519ba0c9c66485a70ba6148429c86750ffd01d66208ca519b20c1c637838f18160da41dc896d231a162c03a818b192a309c9bb87a11991058e0978245046601441c2816f193e30040b1829b034a03f42c184cd186e2264653867118ca32ac38388390b164f142d2918b05c628ec51e8a3f119e234439a82a10d6e11d4650886312ca1e8c3b184f10fed05be0288479048a08cc02884b9110e05bc61d8cc118d23314183892907bd05be44381a502de06e41538313025630a2189c38f0626290c46a83bf0cee0da45fb4313871e453c150812b18450a9e0958c2c837305bc0dc89290b4a03e41b48c0d060e2fda0dcc16f071e108c5558c1119c2311c15383130cee19c4045808512da25bc4b9918d121e24ec468879b0542333c2d1811d0236027400488d900e206e410b8735090246d2150c539119105be63a82a102de11da25cc245046601441c2858b10be477c14d87630d6e30ec6608c69060e19dc338897312e2234446787350ff21bfc383879d0be233120b7c117072624a45fd8583091e173c496896d011646340b744798f12460a21ac7a50ee50b4e1c286ed0c42218a0d2c2331132174423c84af048a04ac35082d321361104833916311c210d4002915926fa44340d28c311826311c10b82e288f304ac20842d38ce60b4a220d14322c611048334411993a300c65c8c1f18ce0da41e5c5a501f10c4e655892d18210b8619582e106510b4e3378c42853701441c28b6f00a20e142c5885f048a16a42e984d3138a0a6a153cce1060e311a150cc6518e20c1c618429b8656091c374834125d60a0e1828ca6848f))))) (q (q (q (ReplayFast.packedGroup 6 0x764b68920802b00e4005801d002a014464f8c69198a147c910896d12de244c031801f1981018e8a78cbb026207c2028c00b007200740958015003e01446248531025e2fea028c58100a2313c62f8c1518b6403ca62812f17f220d462a845302621f9c3b54051906e0dd436681d5010e29bc60e8ca7195603fc1cd9383145228c48c689130582258c4a1959b28be453c0fd80af013a026c04682b0802b04ac00a8c9f18a631a40698c2100a20bac647806326ee4f8c65d406385d6323c8c6896d04562332028c12f180a161444884d10d6e1c6433289eb0f421d441d6942f04a6136a00ac12f002a31242988bfa802b01446278c0106e60754366801480a3021c60a8891244225b4332918d0f420eb40ae401d807204ac01c800b003e0072012c253004a30c200ec03900161cac00e8cc3193e314c6348cc101a6308444e836703aa03fc0288cc510721694490896d231a244c16089632b36517ca7a886d015e027437f8217094a039411b8905134a12ea028c89d0b16330464f855f0cf6323c17e83b912da46349bb8cbb0e3227ac4dc860b00c500760628051003a32a462e8c2b07221f74060401d8b162274097816f01de00746328c4901222fea00ec38123be1adc00e8c4f180204561b981d5002900761c091df10be1e0c3ca839b0d6e094c3a08115003a0da462f8c5b185e0c1c193814702b104565fc8c11181a2fdc1b38307064e051c60340ef98f2312c5fe809187221f72028c0c5012232a46398aa31856337c671805101810246139889d025e05bc04882dd04a603bc6328c4917f610ac83d40ef84e60b741cd8115189e03bc6004115873609cc16e836509c60ee42d2896f121e0f1c08a8bff07322fda0b7cc1d182a2fd42b98c1681232274139825301220d0414186e8812302446328c490b9a2fea048c39b012203bc6278a5718be014462d40ef86de075483d806d029630da048c273065603fc6008bf918222fdc04888cd029609644b690d70a3a0d0c3ad40c5825e03140778ca918ba30ac66f8c0f072241ec17e867b193103be097867b02de30746148c1b05fa03ba0b7c12f1122094c4e28c79189630cc97585cd17f9031609780c5195231746158cdf181e0c0c2e64115822a0e5c3ba87a102b3328483d8c54822b322c1c88c8b20f63132062c2730cf60c9416e812f04a60314077cc1d182a2fd43d58c16818b16ac4488a4f018a0d0c33240c58abe162c139889123be1d6c36f87411dea17c4816879d039a30dc61a8615187900e601c808b84aa002a036c08f2a5a491a01cc0390482002a01cccbd001631b401c8cd518da328c03680878b02101a01cc039194632f4005808b010e324c0778897071e056466b8839022a07541b3838f05ea096c06288cd181225bca5e894d051905661f083cd1812240464040879946093404340c58b06023c0fa907a8117002c01c8ca3197a30940458c93018a03be0778c56818b03fc44b822919ae031408acc81297e3acc2098c08818b0bd412d8090811700e465e800b19460984043c897071e0b1462b8c8106ce07541298c3f0602052c83d88cd181225bc8f691d723cd00e665e800b048200e403640759f0e331a01ccc6d194600e40918573181100e6612803900db093462b40518b060e3c18187b32bf624b4247896d011602148c6891302dd00e66518c6d071e00e45888cd4807331b4651838f0072335c51b947b20f610b46044039871e334c3ee8921181225b4489803929ea331a00bd3770e0e1212005c075001632f400b8c0919a201441248c5680a305a411e8c6c802f04b4005c075197a334402880870016005c0918ca30f62335c1c98c0906d20efc4b7890f0f3601b405c8ca318120da43d88cd707260efc4b6891329c201cc66340179946309409a879f19ae165c00b806d846631b200bc5a50ac20e4449493c50e0e03e41798a3f23160cc41b2894b01aa08646408173056e4a6c64986db01e60bb2005c08700ea32f466880510016048c6518c0906d2334c00b8cd70726234c6518393229e331c1198f872ba231b200bc3b300d9002e03a8cbd002e014409a8597010e0c348db838500161bb426f80c519ae1adc6698115138a320208ac07519461eccac78158818b041ca3d829f048d005e03a8cd1010e32f402888b1002e048c9fb806d994630241b48cd3046631b41c783bf12de25cc48788d10f3602e40368599018a033e35b9598818b334c4a28cb1022a0a5c0818385277e1a94a8b8291036202941aa820280db30241b4823318da0e3c1df896f121e1e6c05c897311a225b44a892e901aa16dc1c2883f1902163c03686b710c61e043c981cf277e1e7413889c103ca05fc649406d928a32c414b81150b1e1294351951700ca59b421b4017810e01d409a80510b2e0c340808ca3184a0e444588385107e033c35b8a1d034a005c06285030f2a0a943c1820b080a0d3c036841f0509069650e87630b2e0c3405c8ca319020d941df896f129a248c19f8c92819f01d445880870b66014409a8597061a334c067815980a201d409a8597010e0c346518c250722334465e8365077e25cc4688945196206e408ac6ff0e6a19c41228c3e810f01d46518cbd19a2315c04381230c1a3022043c05100ea334465e8ca318ae021c08a94a3026904561b386c9151e220c3068cd718120e4c09183bf184a) (q (ReplayFast.packedGroup 6 0x61c6ae8d4929c2001c6ab418786ca001c1468260812b46441b28187012a46440388246801302fc005800500de095c0048595003a06cc1d494d123fe3a0c8e486f5275e12940f4822d246652da0d9c00b000a01bc0048595003a22bca6891ff1d0617f48e4814705b5002610f8365077e25b4489918d12de20dcb1e84d9001239ac6ac8d2f2792566c80593c300b618f419e4009843e002469f861919cd00261b283bf12de4644005846900125164083c6b7244d00260048cf480df0b7c005806f000a00740ee88b3020d00f60e981490c3600f40d9820b02ae27748964107820e17bc2f586ef0589077600587bf0b1a56f40b5418780e234ba0bec1870c32468c69840bf860230fa004c365106e0efc4b780ff09b225348eb896d231a0aec43d863b0d8e1524676865b052a07e408e81d70076002405488f7017d025667380718b1a17a4a2c406f80160b7c0f68d6b000a11cc00e8cd102fa22cc1919085209e425c019807b00a6025447388db00de01c421186730d4244b20bec00b046607b4a218365077625bc4b6884108e601f408cc1012c7216540ee407da322243c4a3918d288620dc1b2963d09b20464a2c89611d56546435c86bf0ece02f405d827f12c601f404a88e503be1acc367870502fa086c04e805b131e353a08cccfb19ce0814681886702310b7e002800b0456095a16dcd6b0642008cb26400599020014081800b05a716342da845b275e1d040a282c187fa4a9a002c2db0482002c129824d08e600741608dad170e37547218e411afe052c00294d1026900160ea836d0e561adc3a0874d275607dc87c89430e121c2c51880048583094c1608c3e84f320dc9d8827905a50b0600e824d01f60b6c120800b0602080c4b6896f1226475c1608e6f1b82379c6ad814b03aa08d42ad885a858309341608c56800b1adc9d58849000a1d9c3b682de85830c0416d821f0482007412680fb040625bc00582c103aa1b8c32d42df8976269435e42db955a002a169d57703ed0b1624a922707fa0d42160c24118d90af632d896e85670adc15942b9844e544a088c25502210ade15b834b08810ade21c8445088e415a159ce3f20c903d603480f484e31a8c45341879b8236b467a84fb1b7d028602e8187014107964418385107e0ecc2db8edb0a2a0794138401d803a002c153c6f10b26102a07bc6e52b31006644280b3070223e407b87150031007600e95d7001506ae44281aa803b007466842a58b5a0a9a13bc31104ca574c34d951b0c9a12820e0c593054900760e08129003907861d781030b6a3f74234827703c1070662b8c25003a08f415b81c105660074713800b1926335c6368593025a30241b982b901d2334a15cc70703aa169407f93a723160f8c51f82bd20510ade00e823d05660adc4378c8082230f5c08842b3803a08f400e82b3056e16941cf8c6d03aa1c1c8c5886d01aa28fc342894b2b8d0ade0e08cd68567007411e801d0566070466b85a5073e0e8407f8c0918da0dcc08881d50e0e462c43683e301aa28fc12c894b043205cc1ea82e6856704b400e41c18382548c00ec01d19450706159881f03810ace40f801d0016164c41f8d0902020e1c0ee944e80f301e4978401d99a2007462b42b1a9760f2c69f42a788d24cac2bb84c502b50a9614d82a18b6a4ebc29386fc853f1e5cab640eb9f0e16d47ee8469094e03ac37e91872afa47fc1fb81ee850716d42348283094d0a6e1c0929b0c7108d62f495a684070eec51583931bd101d611a91bc803b080c0058593107e0a6c00e8c2502060ebc03a85b12a8a11a413bc5770a1e1bf203ac00b00ea0ebc2c9883f03c316d413b40759f0e335c66383930b6a1684aac8abb275d007614d820303c252ec03a8c6d19ae324c3a1801c80eb52ec66b8261184a168403a4277820611a4974857704ee438214dc2030016164c61282918a1647fa146c5a51cc90a162d6932b05071bf4293840a848f34d42d2824684db164c2058e830fc9098663680f919ad091e69a80f919f508de3c185be839b16bc2c98469275e0a5c24b8e83039e0734262835b07dd004e4f885b30b264ebc14b87230026073c03295fd08b508d60b981b6845716cc23642178ae2010a102d5cf1a05080e0f0881283f7217c8ef8627020d07d6472809282d73a0c0b541e18b2e002c0918c57184a0d9c0f08cd70b4a17d407c896d18da5344741918d12261b64acd900b278603543ce86ff26561a8c663946d0f4646f4669819304da010a0f8c6eb10d507861c3944f0b2e040441f81dd88d216cc24941bf83aa2484a2a95a680930e1c2cb938f009106e644b82c481ef2214263852e8167157c44281e101ee1f3c05941b186d60bd432d8204834b0e4cb1d41998b061a7a0b7c5eb0c56187c0cc40b1910602c20b6c58f10c605fc0f294b082bb0eb4b0341599106528a09fc1e326c902c65ed83851d4613fc3be834d027e4914058885c827f157436d877910b214543b0413d88ca1c0435d81dd0d51023e6d6808f1a1104c6a8282d30d3503be09e813f12c501de1cf807681cb1da41b88aa081a70ddc1ba8bf8818b0dc41bb8bfc81831bfc2ee40af82da453a048c3070775023638385dc81170e040df406391164ea2028cc630f5e31aa005c08b001500e666f87a3199900561bb840e8017002c126800b0482005200fc27f12c5) (ReplayFast.packedGroup 6 0x4092076c525180d02ae0888031071e0da40d980ed0702070413280ab03b2058447e83bf017225c497f82af119e10620ecc01106d20e3c1df816b12de166c4878cbb038b491c62a40ab82060e0481a80ab02c2078c1d841c180220704041859b1976324466484b120d619aa0e0c0110afe1f841c785210a4a4b8465d8c91096219ac47e967512de02e430b40ed8afe04243f083b70b7222cc07688f90dfe07040e2859b010507160088cbb001a33220e0c0110fc20e3c29292e1034e32ea0d9c01f006105c64598edb0b6e0ecc37e92e90bae24da088c02d006100e61778ccc80631f841db85b9006200e405bc8b1138902be1508860807300e401840ab80221f842928de50ae632ea041c38f02d500e6b3989c4806300c4041895900220e3c01c8cc519c6069c66e408380620774055812319f202846058c0f051e3042018c24d006100e63f082bf199a00e42928d7c80630e3c018808281570e3c041c0110106048c6028c0f18222fe40578c0681071d4c0848111057e02dc6624031824633e4050838f077e25b4a9c89130dfe02aa00cc08302e2048c1c780190062061c00f8011038a330466c8c0d0366332a018c1710032048c0bc801f006233020bcc38112b900661e6801882e300b41db85b902f2007c0b888b311f21bfc66c8cdf19820036258800c82e300444ac812301da0dac0b88c05180e2ed46054171802205c41d9838f048a070491084d1034e25b44ba8cbb191e30ec4a389511346166c17d81750b861cbc974821901aa53220e0c011071e332465f859b03f103b60088cc3181e336c66684b106d20702020d515008203b40e786ef080212520bcc02d003e048c0bc4111998615cc62e40cf896632da041c0830b720edc08881d90436048c06781e88437164c378829a83d30e3c0088cc5199e304466e857b036712c42cd9674819f07640888123036630342ce8811180a302c25880cf1e2106ce2ce836901f233642ce836901f220440408011192a33240d982451881076612681108383166c282415386ce5522088c153022207a40cc83b70b720702088c111182252fc670411182220666662857318bd04460888ce082a7054c0cc81d90246167467b80f91a6d07661c0878b0372048c2ce8c0517f2302c25888e883730a8452f419982a616741db85b906d203e40e08109071e40dc0cc8cbe82a7054c0dc8123181906e60dc8111297e00445fc8bff180e0d9c0d9825317ed054e1c081d90416164caa781030b6a054a105cc5b0ae63302102c59302a6553a0ecc38f112e1e2c4df8eb30d4a0da42bf859d0dfe1cf46bd957f0a421d22041c1d9010607a60918c1081070764041836903d200446628ce3199e166c4c68203849a33720fcc3690afe0664268848124a5076604181d90246303c147824d181507662ce808306d203e40ec81e9049a00442ce8cbf19b2332402c8913136e32543c8829283d3077404141df8b1a27920eec1030b6a4ebc37e8655017d07662ce836901f20cca09dc543090d020e091808302763014607808717f104eea9c8bf90dfe0e3c490896d122602ae3ae8c10810733e404185b50afe03f41c780ab0022315462e8c5318be166c41b805912261d74b3186ff094e118c4cc84ef0c0502ae67c80a181060e3ca9c86ff077e25b4489875d18bd020e2da857f01fa0e3c08b81d50ae6248447e896d12de251c48796010076020c05580a10dfe54e42538011198632ec2318cc5106e180c724859b09de2662050c219043a04ec05040ab81fa02ac4b18839106e338a0ebc57d057d074e3d18f50838b15fc2bd8d1e83670bec0d241878766071a0bec7912ad105ae2bf8a068223225c2c989be8193096c1ca961f12a5030ea44851c800b04440028ca2817f4d2c22d8814812b0dc441b961a812711a42c6922700fb47248ff40078a860fd4003926080df0e44910896d12de463408e84c30235014e1c880098b0a4b22002cc81003a001466a400788d61254ac1838a800b001c0048245024602fc0048233000a0e3c6364005865a25bc8c8890f12da244c0058005000e00241198cd100a631b46048cd705fe53842c68cd313ca331a029c00b003f16341484009800a002418080c918da334462b838f2442585c4b74009800e001400580090472048c6688c57065a25bc8c8897311a224ec4a691d706ca11cc36389bb10f621246988ced159e1d8c3b3876d02960a540fc81f7017200ec0ec81d7266a024c68988e50ce61acc32081b68013048c196800918ae197443d8cfa801325bc8c8890f12da20dc1b28dbd1bc634bc1c781d501fa258400f9518800f00140058007048a08e4004403d83aa1b1c41b827904ea07140614009a8e60d941df896f0012315c01e8cd12c2e31b201ecc57007a1974636403d86ca51cc1df896f1b7a378c0ea94d10d6e196a004c36528e60efc4b7963d001256ac67a8cfb1cd234ba004d473001200f40298dc305623682029c32d12de46444b68473003a05f401e8cf500fa16344b087bf0ec64bec0b5403d8c32197467d4009865a25bc8c891d7121e36f46f18d2f03aa16344ed8234800f01bc10f8009017e0d94119820312de25344b68913001607b4002801d115e20dc239809502120404b1c83830172001c1958f81210a413c84b84d90066014c03d809911ca1b3c12e8963051200f4b17400799a2))) (q (ReplayFast.packedGroup 6 0x3302092c59b184e30ac610898d06ee0492130c0b3005a00ac006812d02fa0e6c13a937701be46344e382610102152c2be85bb0712337a13aca69192e32645ff85250afa070a0bec12d185205f46158bf51b4e01c44e440818b3613b46d385c119be020460642618b3640942e1857d19bd091e1e883d7217108d61058c0c843f30749bb8c8a802f3044605801717fd086e64794f7198900b60598255005900e665d8c550a623332016c0b3049200ac05981e3005a332462a8169043500b6006802b0166078c6118cbb043600b462a8379043e00e418d8cc90afe3334117c37303aa0e6c07f8837137a28a45188a3312c6250c1e08259131653f4086421f843e332201cc521007220f210fc57f0b3e17044e49191007e333210ec093094d00b610d8cc9005a164c2bf8455199e22d4290883d0f2e0e2a10dc12d180d0846a009246840b01dc08d41e3828a00420eec841020907662bf88b483a707543a3803e839b093462a41c386ee167c9fe81fd0b82476403b402980525342038d19100e106e6a8a888b0f7a0d7401b87110f1e010c345882882fb15f42bf8cea82f715f431941719a5a1794679408d8d8e0dd404641118afe0e6c2cf81fd27fa170402d809b13924644088416580a601ba0a2c01906be04120a1c00d259504464de847e81d3164c0e6828481af19bc259873a81570d840f9407780b608bc086402b80563182028c5af00c500ae059802b001a095460b8051002231a4635859f18de0c6c84689c7231a4ddc63183a104ca14740748c7480a300b4639857d18de305c0748c7500ee04b45fd8377075654640288111017205f2028c12d005a31cc2be8c750b3e17040558f5101ae0142074c31b074e223c1278c3103d6539c0e181ad01b718940a140d79392271c18d8379074209941b0851d19f902ce00685b900cf35d409a40418d6e5342015c00d0056010460b8c71025a2fec2bf806718ea01dc05b8c6b0022227c63980e9280a07f47a8817b18c5019e015903b008300340158c71182e019c63a8077025a2fec2bf80b718d6004402080ab93f217fa033c00d0056305c2cf8c6f025a2fec0338c69066e0924624406797f631c40558067028a12dc14f8c7281572fec2bf800d182e167c01583790b8227240558c6304ca0c44802952318e502ae2bf800d182e167c2e089c9121e271c8c68a5d072e4ddc0fe93fd18d6035c06d85af04220b646394041a7f2019a015c00d00823194055801118d6305c6388c6900560e442bd81fd016e037c63a8c6301662b3463940e98a420bbc0334041815600446328c6b182e31c46378c690b3642344e988d5008219dc0b240ab9aea319460b8c7117f6167c1c888fd02d602e40558144808317d4624402b89da0514638400d801a00ac0948c64805b164c074402b825200ac0068c78805700ac0068129024630042bf8041194e00b465281b9189e05c46508da7139227348c888d1003e327c258847b1952566435b8308837304a40168ca50246076460041718b7200441268170830f06e44e440418252048c600802d194a07740c38ca906ee0104650859b131a074a020c3b3008200420eec129005a32940918c01189e07660b481d3803e327a0b8c2a702e106e62c6890f232254644b0945901721d8c35b84970ada06e20afc15f246d06e62c6865109d106ce20e8cbe831b149465340b78a4a074a015c00d005604a44bb402b8afe00340c6816100561e2c09482d50b3a0e0465284911482268c0dc908d193d00ae0b08381020604a465385b5016e0814008802a816f16e405b418d801a06340088161036604a46548c9f19421e442ce853100b2313c4898293038f26dc64541b382c200442bf8129194e00ae0158ca0831b00340b0839d0b3a15fc0948ca92a720ddc37f886d14764644ab34161825232aa057c5210a460bbc65c40818a42192a006c00d18c20584040838f001a06340088c7f0b3614940b5402b8a4a00aa040c00d01020634008838f190a31f463f857b0b36532c64184b12cea02ba0c6c01f010302040b0c00d015f048c5fe4081801a0da40408c8918fa167407c85731906029e1268c4a8143129c27792c4810302042da93af0b26040c0538282810316d437e93af0caa0da408180bf014100360068081036602bc0848103002205146358c691f22271c4e489cb13a6244c48788cf11aa10ec48f91890cd631d41be80b918c60ecc132849d02c2525c63992ff055e06341ed82f30ec630c49e08c6e815f048c0578bfa828b149463540af803e0edc3f085b9028a22c40e38381015d071e63a857f057e31ca0a2cc750afe0afc07b8c72810300340a28c71010206ce0918bfa810300441b48c6918d6166c0408c75076600b46378337131a31240e38c72810331ac2cd83690afe0e4c0d98c6f09620cdc4c68f39189231cc0408050836731ac3c881b305aa31ca0d9c59b0a6201646248913052626dc6314145803e03b42c68282822314846398c6b05de148c63340ed82060b4a053c71708d2116c0a280a707fa54f2055c17d2b0e019a018c1030033175c36a400d8032044401883b3020602ac0d98011001a048c60280ed1816301c2bd84b10b3616f44e988d503b22fe4708867705fa2fdc20d8bfe83b312c40e0400d836602ac08880310fc20edc2dc88b311f21bfc0918c051816003460741c1859a) (q (ReplayFast.packedGroup 6 0x7168c68913036b122cacd416785ea059a0a9c153090206fa064c39504b6166c17c85250f4e032416585570a01064e4db83c30b9506162918ca081230d9c04841819992332c3388c3c80671b2425880330b7901fe02a86cb00fd054e490945502a505f69bb918f124101de5148a33231a0f0408d918d106e03fc08e80ef00ed05be292816e82f70d9c9764179873e02da0bad59b0df6517a0b7c39701be0fb42a581fc82cf037c02541258896327a089ccc318ba491c60740e3991e2ffc9238c4c81a3308c2918c1e80ff03fc2e089c7231a27241cf8d7b1ea2517cacd84d90d4e18f43d484f90d7a4c1c03f88ca816b12c4929407b8a6e4892034c011043632ea027c2e9191900d62cd801104f100ce10089cc805b004465d81c5180d006e00d8273002e16e46ba823d026900862f585ed03e1006e1398017046600cc016879104e6005c1d785b9025208e400d848d057205e4393880b0d461a9411690d12a1e51aa00dc035024609cc00b8239005a04a4008879100f60c54027883f07022714acc8fdd0b6a2094406882305a2006c010826900d2439cb3e84a280d30ebc081846108be0fe403481ff030101ee13980170472048c01a802d025255f405a86f910e6013c13281ef06f6044c07995ba809f055c092859b01c6059c51d896f00f6013caac839301a1059e4879191036612c407340b584e6005c0168129006a048c11c8fdd02ae04942cd80110f220ebc41f83812b3212241288355016a038c00d822d1d4e26cc8168c3b096231020abc57f0af6301201ac273002e00d401640dbab5a272201ac58d020616d422d80ad01b615bc01a8543037904960088cbb1992328460381218c1a3152071c5c3138e2724489890f00f6038c07840398072301a073cc53198626f460240e38b36170c4e988d5138e244c0278f592cba326a06dc15b2a7103461c68c9a80f731344db8c5e809f071c655402d805a00ce1398241002d00b66ba803300f627143a9802d0b3609cc00b804f047a08cc06d86f90b8245d44e38da521164594489903709021cbc66289c31981013e019802d0b3601ec4e287530a4217044e4890f04e6005c119823901e21be411e84ed0b72151c1d78fdd2afa21cc09080e701a20fec0278167024a038c0c982690085049609293c727b206b2092d22304d20a740ad82708243006c1948121044e4f2a090c1ad269a055a078cbf71876491c617403380f609cc00b8da504e6005c11c8273002e00cc7ee405d86e615fc0864033805a13b413980170b7200cc0f380e701a20ffc9198547240900ce03d802d09da09cc00b87d9047a0ca408b820d0b7248cc41e85470d4201748bc906d2256422c8b881b500664f54836915d07e64dd206dc59b09da14940c68d390167337c66c898d198102ae41f80b280f709cc00b82390b7201ec1398017015612341eb88b30702036c08182e1278e088c9df40db8b720f5c11988b3091a0ae41d7848906aa5442055c5b907ae22c203dc841107e22a2016c12904e6005c12081230156036c016817b1942332c66682bf199d00b61398017075e040c2d880112a8a079c09080f10059017684f908b22f2445414c807b00ba1914982818481e309cc00b80110466142411c80f1006a48642c6840b01a20ffc235958323c903c61fb84952ad6117206dc0ab04e6005c2dc8f968157048c13980170156036c65d8ca1180e3324306823318a9036e41f8273002e02ce2c980ad81d60782055c83f04e6005c008859300223e1c0f0402d897e47ba00bc0b304aa0034015802d01660494056831b06f2166c2768e93002e0e84132812d02be0aac06d861d07361f0c3dc81d90b82148c07880ab0b361704291826506f20c6c3c882a9029242340b781f323ae0d844c58c0518060d645fc416f998a02bc60840f181e204569198cb6815733740558c0a81e3336c67186c31985005e2cd812d02be036c2658275002e1484291837701e20bbc10d8059131a46349bb8c9481e332e4a7b8c8c81b7057c6138c2b185a2fd4361842f116a3084259852105de307a056d03b09da5724011888f074e0c6c1bc812d049e0924a7380f102be036c08a937701be246485b919102ea02b4622803f1881045664a8c9917fe08bc62640db982606b406d815681e3223c1d38249049e04b4a31831b0fd65114759855b0d6e03c40b78bf7185e045461d4125816600b4015800d04c2049412a817c83b3271c4e4918d0a3a243c08d93891556304467180dd01b20b62040c15f010105f60be839b2b3e04b4124815f03b207cc05b919119b2337c01f8c5a83b333845558cdd1822338c292811082fb04b40ec4125816640ec13080b3005a166c276802b2a4604b40af812502fa09e62e08da725c24234660417d862209941bc859b139205f48028c0b180a263412480d282fb336c6078cc302d2092462e4125805a02cca91812d02be04948fa808082bf15f42bf8c0e824b00ac01680b304c20034a91812507360c441bc859b02360354342842904ca16cc14b86fd0282057c9be412582fa0492130c0b3005a00ac006826104aa04b40ec80170afe09d42928c9729ee338213ac39b0b3617040fe89c701be244c64a94e1193507666138c29185a2fd429281d884c302cc81d80b3005a13b4015800d2a4609843a98125073604b413a80df03fa0f9c29292e10962) (ReplayFast.packedGroup 6 0x317a02ac02501be006c2cf80b5004e009400d805b193e09dc63c8ca906e2093462780550249016e0138099004a004402d8c69197608041268c5280b7009c008805b01ce333404381cc81cf0094013805b0132006c10080a7004e026401280df0241016e012802b14ba0f64639402781ce009406f801b0b3e016c6628c75195632242bd8365004e108466e40278022333c662857b003632241b2821b004e338202dc02501be006c2cf805b016b07a405a8c6918fa32fc098c36501f102d60cc801b004a15ec05a86c3190604861b292ed038a144205ac57b004a167c0158c6f06ca02d202dc0e7004a037c02d8c9f04ee15ec05b8027194d016e41c802501be006c07f8011024231ac63f8271150e0d942bd8771049a315449081d502a625b48c6891312c6171ca2f96632786097c12e805b03e10486073801b024231f43d98027198104860738025002215ec0908201049a0434013829c8243039c008802b004e0a42087c1c70421043600d802b0402312a078c23518e1039e96f8025804a08f40738c170022308c2cd8c210036306401280f1184e1b0c3238c2d0bbe30aa078c2550049039e094802480db01b46624085802233240428270804b006c00880e71842308c60e8c190b36009460b810d184e423407889d2821b039c0128241182d03c646a8679007708e460940258036039c60c8c1d06ca0044611859b184215ec01d80e7184230740128c2b010e068a012c0e70022308c610857b0036306460e8365051230a4013802481cf048c01240a18332333a012c5b9004a04d201dc421184d009600d80250076028463c8bfd190631f430680e38466312a050c0a1193e09dc6528c010b360cdc1198c4e8143004411980a1180e33240908270814308cc071810d021e32fc62980a11986039c43d8a3306020f0407840a182ae369444182390141043e071859b021e191c84683371392274c62e890f11aa172c626930b18b619dc078c23901e1043e071815718b206cc298890f19b625bc4e485cb006a4c2c64a410d8466038c2cd8365003604346628cbf07261ecc19d83bf02d63304661896d0a423f74489875d0b1e1e2437f86a3086d04362cd810d211a3374aab8c58821b27244e9890f11aa491c62f8393047219b461740e38b360d940ab8c0517f2302c2588647234a494cb2e8c0f181a0e34608930b17fd02163238ccc80db33743238ce280770094147803b00da327c6278c65194a05a4600406d807600441b2829f00da31ac66487d704e101b603683b306ca0a7c01d81570b36015c1c7828904160efc4b78975121e46444d192e90366423406a80e72616220c76d879d12aa038a02bcc6918de0cdc624403b82ae006c1228131193e29bc13b8c65194a300461b84b10b361b0c323836f211a32ac65489c7139227344e581e5027a243c49d88d1119e0634653832b021e0434331870d0ce20c14824803b010a02ec3708287036e015c3684131848a055c00d801106ca0a7c03685b7076606ec6358cc904e230f41c781a709620c0466681e50b1e0cac0c08131224d06ee1b2801b0b3602840f28299052a0e3c1df88fd12de25cc49d81f914fe32fc6618c3b1cda06ec26841f9896207e466d40a1803600d41a0965880db0d9414f80fd02ae01b441c859d03320e4c2da83bf02d625b44899663014221b214fc157002230146038bfb1816166c210429990560a566348c6f0c8e31ca0f4cc9f18ca1b0c6524199802231ac66486c304e101b60f48c74805b30145fd8c110d86302a012c157002209341298241051e00b41b280252996539401c829b05320a2410540258b6a0092016cc9f189e31946008c3703aa052c036402586ca055c012838f052a0efc07e819912da25bc41c859d1226243c928966310da0284016429d98aa317c3d98c5a853725246344299980a2fe41878c0e852b0a546028bf91242054c4b7814b121e094c078429582ae004414a829904e215cc62a4299871e0d9492a429597f25974608402598d231945fd8c4918ea0e4c012429398d631cc2648c7081431bfc050429198d6319463a87b318e107a60f48caa851f005c0068c1883ff244c53c93c3219e54020edd2ed03fe577a0ddc7330d7220dc07e95ab04fe0a1c45f81b70376076c02b8177088504e62d9858d26963a0c36e8139275e1c8c0e780bf06ae56ea146c36f139246544e94289871e086a142c36f0afe086a0fdcdbb23424f3a0c7c57d080505b61c2858f03f6063c1c2816c84f3004461142778022328213ac37904ed01b61b9806c84e3004465d42698a420ada06fc39101bd02663a9800a802f09cc00b40978afe13f2001c0990006025a130c4b1084d094601f825101110536447814c84b716cc10ec469043909460e28a2881b7167c06d85c08423167c2bd8210845f0e7c9fe84f7203d086e2cd821a845b0c0414a421b8a4a280a100c36712424bb40ffc1c512d9037e1cf839b1bad032607f80df019107ce51d8919139206d42e040558d9a28a40e2805483e3026c31e870902a107be1cf857f1c6638bc0388a3b12322724805811b09ee1702054c8390a4601fa044c59f0afe170445a805d938e4634acd89c9121e15fc1b9805d1c160224054918d01fe05d641c839f01de05d20f0c34908b6073c1fe86eb092901d69e196630dfe1cc43ce807483b31a8c6db41c7921a)))) (q (q (ReplayFast.packedGroup 6 0x570c6344055805a009c01a801b18fa00bc66184c91982223c0198cbf14fe009408885210b6652440a6849f191e0bccb2040358066006c0178027004a167c01a8c871906263409680c4806b00cc016802f004e00942cf8035111e01543239491192a4ddc8c6805926e101562cf8cdb211a52444e38a13193100d6012859f0066009c02a812d0069015632380398992336201ac033005e026401a89c9121e009c1248112805b009c012802d005e04b42cf8011003631fc042824b007100b6013823d005901166078c5d066e336a016c033003600b463e8c8919061b0c015402d806600bc012859f00da009c0198025005e01142cf829500aa04b40164055804a53dc0178099004e0dbc02a8a7f198632fc38393c5011a462c51d80dd093208ba02ac8390736167c07f86c319b6325402c83a1062e463448980c3023a084c9e140458036026402b8035008a271c48980551912016e67184c919c1015e04c8c7d198a330c0728cc0805f009c2ef8027047a00cc01380571d2600ba02bc011014100be013802500ae04b401740578492009a02ad4f50d863362022c57b18ea31c41308c6e80670954013402f82ae00cc0178ce1181a316c08783c6806733140bc8cc0805f14946d389c71226374c608821118bd009e012859f022e009c00d802f193e09dc63c8045194a423432389c71952463410f805518ca08cc6278337180200cc4418078806700bc64f80250b3e0114652827700aa31941198c4f0af6329c0c68033079d01560178025022e09dc64f859f008a329484689c7231a087c4e688d11392475c00d8c790c8e32a4258857b14de009c07f839b027a209c08d809b013a03645dd8ca702da313c1b681d50d92198c0fb81511076097cb0f4045805e01141208c64808b006c0178c7904ee009c01281170e32011465484c9194e522c09b821f122e0492022c02f004a006c63c8277004e045c02280750452313c64580c9194d00be00d8027004a167c008802f00ae015463e8c7f190e0dac4c68c8300b631dc0b793b31909016e013802f00aa006c02b8c8718fa00942cf836b131a320c0088c7f07224dfc02d85250aa608ec1a0405580ae00bc01280270b3e16e41b28063010a059c02a93a3191d018e1b28057013200bc0128391004e167c034821b02ce018c660937f191d01a60088ccd10064ecc6654063804e00bc1b28057013200941c8859f0436059c02d93b3192d016e013802f00ae00949bf8cdf00b6146c62d405b846600ba02bc02f004a006c02b8c7d0af6016c641846f01c5016e120802e80af00bc01280270b3e00441b2824100aa32ec65f8167191e08cc62985f512ea268c02b815702b233048d284b3052e1c9c2d984a9195a05040bf84a70d46028c1fc847106a5015e5dd803480ab00bc120801100ae3324258805480af15ec0128027005e0d9412083910b3e086c0b3805509621c9c2d98c9502ba336202ac57b08060092017c0250b3e015402b805b005e021202dc099003600ac63e8c83190e0dac210402f80ae015404c80250722009c2cf8365052a086c0b380b300b629fc6618cbf191e4b24311818f00de1efc62985c7096630145cb8e6d027e035465685210ec600bc14b92fb082a1a1a02dc59f06ca02641c8821b0166059c07f85b30842336c64a8837031e05743df84ad0e461c7c0ca8cb3039231045cb83bf09a20c044b684750486012a02bc0550036009c012801100ae31ac63f8271199a021c4018c55026e332a02bc055013200941c8801b004e167c02b8c7d06ca086c0b38cc129ba323a02bc0550036015c0158c87010e029a02bc055013200941c880270b3e00441b2821b02ce09342d9805700c6326463180871899015e62d8cdf061e0a4a02ac01b004e00942cf801100aa31ac63f827106ca15ec02b84211991015e126842d18aa15cc60340558036009c012805b00d2015463e8c83189615ec23740558722167c07f836502ce01546348c8f197e314c2fa81d512da25bc4b889750b662eec8c68947119e268c66085c7006a0704292830301aa153425a961f0f3a096425540558b3e0d940b383910af6086c02a805702b20a7a02bc59f00ae15cc5dd8c4c80d3016c00d8027004a045c03a80690056312c0be8c7680d3009408b802700ea167c1b2806902ce323a03ac5b9035604d2034c0250b3e0d940b3805b0722009c2bd821b085a03c41978c63189a15cc5ff405b804a006c013859f008a016c63e8c83211a271c8c6937702da31da02dc025004e167c1b2816700b605b4647405b86ca01140128391004e167c2bd821b016201562bd8cd9084231c2022c027004a045c2dc8044804f009400d802700aa33146558c890af60d94120844d19b90156013820d003600942cf839f00b6327c537827718f215ec02a8ca50962423441389c71392463411991d70472046c6278c3701b2088202dc025073e009c00d801100b631f465d806906ca015465f823318a60efc4b6897312ea463448981c51276268c2e382390b8a035461d8301029601d202dc025004e006c2cf80110af6015402d8c7f190642344e38233038a05ec625405b8af60094008836500b61134664405b86ca15ec012839f0b3e016c0e2925080b70d94012859f12da271ca10908d033901561208027803600942cf802700aa331463a8cab1912338c04386470406) (q (ReplayFast.packedGroup 6 0x15f40088473000202046058095a3224464a68405b97fa016c0968c78810b020c04a8029010a00440138ccf096e126a04ac083010a00440138cdd1556044429080af05de126c6674085810615f41cd8011004e304409694d119561adc26840838106021404c80290022025466693f90935026604c857f0136333466d93f9019e10ba04dc57f002203a4664842f096648cc65740998afe004404c8cdb085e12cc08a4099873615fc05b801700220a9c04c810d190a3a4c63c4099802213b42cf836f24660264291883d19663a4c07c8c9c81330e6c2bf80b729ee13b47c888b525da271c64a8cd9194a0c5c0ff40858106009c0428ce3012b575c0084085802e009c0428ce3002203a40138cce810b00440138c8919ba338c2c9809519c23a4c0428caa812b15fc00880271b4e2734468840b24661adc06b8cb88107020c04a80112bae303a04ac0950106004404c809b028a34aa04dc59f107e00440828011054e11a40138d2702e212443838d07147e3a4c4688d290c0a49846884099a9ee13b441c839b01fe005c008802717fa302c6078bff09221c1c1538a3b147a28fc521918b17f2587c8e8894b11aa03540ea8259043224840b98c011d260e8460682f10a4a02dc4eb930105ed02560358083810604040148011066a026a041c083013a005c0088595025a167c04c840b23fe53dc35b80950b3e48cc0808019004e16e434b843309be46dc45880a11906179462540a187360d9407c83bf192a31644b681ff037e0c640a58c40813b00442ca812d0736167c6528707081648cc35b8c9d096641c204dd5d7199902662cf8011010e25f404accdb0262016a043ccc9026231fa041c1010022009c04180292bae0cd47334083802e020c008802719c625f46674083804e020c644808587360044013836519ba0efc91989751972268c29182a2810704b40138caa8103167c0f9406f804e30b2035c0271821011e41c839b0b3e03fc2e0868127fa271c10980c280070dc42be81da800315f41b888390736167c07f8faf0e0e023421788b5147628f452089132316177425984f709ea13c48c884d901ba036411786bf0d721ccc4b3884b0136119c465876708fe238c47586d112fe1af400183eb0c92083c0bb88bf000209fc13e804680af009c63a404591161efc035402780222ab40408027051e005c013802b008a015c02dc59f00220e3c5318c83190e15f49648a8500de1adca688bfc808b009c022801718f1009e02d80830022009c0ac85b302722ab410e4027804e015e00880138b66004c0f093ae804f009c02b801100b3210408c405780b200440428057010e0774665408780b21354042405780d2015a042c011008a329c26481dd1941016602c801100d207746664059804e01146548841002216cc0ee8ccd103a015a013c0270022040442080590b66024c351837e804f0114013801f01074b2c022c045010308ac00840398072336a022c04509060042022c249008901fe60382ef195d0116094807f111e40ec0968081008a00ac14d81dd0525020600d8c29183230ac264827903ba308a022c15f0036167c1cd8045018a02045fe8c4b190601dc4de408180360114062859f0102316462d898d0992314c0ee8c54810320dc1cd859f01fe057c0ea8081131a1b1c01f81d3012a28a45188a331232258c07789430782047412e81f7013602740a7827b0d9e366c0fa408199b2132404281dd199101162cf85b3008a0874661407fa75a40ec049801080d70eb4a4581eb0bc6518c388869528a601aa03cc59b0fe101d6487874e80db02b409a4069806a006c0368035001a006c0348c870052320c008822b06763222036c12918f101a601a800d0156004201ac035108e040c01480110b6a54e437e8655017e024a01ac03500b7007c0084035824604a4014859b002200d46548cdb19c610fc0c980f9193231cc2c680ea806b00442c9883f005202b41414033981603e45fd402984aa00a2016c4ed002216e46068187010100a600d8011005200b45568c88805b006c0148c79005a00be008839300365344aeb86b7150a321a016c241028600a60088aad005a00d4008859b08e6016c0148cab183a32a42be8371005e42cc62780a900d232740e28a29027500be0148c0100b632a41b8857d006a3074655859b09da0044239824d189e02a4034802f03dd00a602d802d006a00cc120802880d315f441b859b00fd00a600881af005201a2020c57d002201042684069802213b46718c2b18e6132ca6890b30d6e31740df8921029648cc4b68c45063207fa031c52105de034202dc02d006a00442dc8985026900b60168059955a004202bc01100ae01642648c290ede020202cccdf18560e44142405797ea303c4018c0c805b090401640338b7200d409a402d802200b465384c92bae32a2016c4ed052200d400881af005a016c3d9805719be30a42be82012166316a016c03509da004437282a7005a00cc1c38631289e137c50e4033924225b4489918d0b3600940198083050a06d4614405780b6004401283930f66337c146808080ab31d45fd8a0b18e500d60768010806730441428ce0805f1484177402d853a313a012cc110f663032008c011004a167c017802d04e233340198cc90036191c63f402d804e00d40658035003631f40178cc309923304016802700aa) (ReplayFast.packedGroup 6 0xaa012c0070006004400c8c030a46026200cd2330021005e000823d0022164c41f8003000216e403640078002009400b8033000e006411e859d0afe17044e4890f23220044016803912f256ac01a85f91942077c6534019800208f4003857f006616742e089c9121e366c05c89d311aa271c4898025003250144db85cb194e01cc6504019800208cc2ce857f0b82274c46a8c8b0616313200bc0170082167c07f8001041a15fc1b780db0b8202f405d89c71392006403a4041802e00940018bff000653dc0f18c06802f00942cf8001041a009c00b857f06de036c2e080bd01762724555953b121e4ff40fe86fb0e9d00e660e876518550096000820d0066167400380fd0afe0dbc2e089c71392243c3a78d9b017a02ec00c89d311aa08cc11e8025006a3e1c650830b18a9009660e830b182900668c68174800f000411e80070066000c0af8018800f004401980030132000c0008039000601a45fa839f0052302c000801104662fe401380252ab21e244b68007122612cc9e18c030dfe0fd42a181d8807308f46004033806600440138145199d00ce00b80010466009c7c88c5f00d2274c61688d50bea08f4655402d9952326417a85f8803330041c983652ba9005e001806a801b3a4c642400792da25d40e28d1c8007000400380030022165408081231d06308c995867f0549000e0018007002200342be802a801b005c0018007001a006c00880010032004419d802a8033534435b82411906332466d836501824caa00bc0070031000e0088001001a005c1c9859d000600b4aac896d12264d6c436879d0dfe0e1c92686d90d2e031c4f880cd03ce089491984a5030652dc02182c92b7500b600880010466001c4be8c54802f0044003812d12fa3282003c00d025a00040348029002e001c60e8c2718560e4c2be92c90335001e00b8029001a004400d800300020e7c016823301f6001c017852325da15f466d8c5d096623ea017ccb7067632ca016c017001a006c096801118f232a42be8371012a020200bc069001a006c008812d0002079c00183870d2e00b460c8c1d0326306ca688789019a27c406386d904da005a016c01b0002004434b8387001a079c00194f70f12493406689f1018e1b64017802d18ed00be008800d000208cc0018789025a00a400d804929ee03341c389f103ce1a5c04f80c7249a1b64017803316de00e464a82390322310433c896d07d229e201cc011249a1b644f88789073e0004119859d007255644b68975231a244c4d1959b26b621b42e280d50f3a1bfc25987d5009d00e6008800103ce00b4626402f805e0042019c39f0022148429181c5071658b4628402f83ce322c016c0f3002f4bec3ef400d802204b40008027195600346678123185a0e4400b8ce30afa00b462f92c912be3372016c2330001005e013800d199e25f4008400d804e04b4655800100d200a46168cdd07220034671857d2592098a006c027003632240968cab00d230b41c8800100060e1c119869718be02e4aac896f23ae253492686b7047208b46234003804e000c096801b001a321c6448c8503ae31e2006c12d001a005c0088001005a329c6658cdf0676257c66c402d825a003400b801100320e4c0fd802b828a333200cc12d0022040400c4017805200e400b8ca70676337a00bc4c90f6632a2006c12d004e338c6708cab1006048c6164003870e165c01385b9002204b4a2795d7116247fc26f91b6800300040948003002e0004015800d004e0044a9c8c650dfe0152015c00100d2005c008802d18d5005e00b800300561674000800d020600bc1b88011006a54e437f8019141603b4019401980323282017c02b0b3a00040068011005e0d9407c80352a721bfcabf82f501da33247c38c94805f00346548035194200b6aeb80e8805700ac0138161000100ae0088027000200340158003182216341c781fb051a33840168ccf015e3e42016c001001a0dc41398027097e0c7c29b896f282e1a341de402b8002003408180270022338c41f80351cfe333a00bc1290001000e09180018002305c0018001002e004460c802b185600b45fa81450afa00446118029184e018c45a402d8002000c00b8c19005630ac1ce812d00823072015c01100562fd42bf836f005a0514611402d873a167401480b7184e30a407c8e93183900ae2ce8011025a575c60e8131184d000e03780018002000c015802d17f615f4008814518d601c4040402d825a319419d8c6f0052078c635402b80060004639802d17f615fc0158011054e05146248c6b00520204637890f0112366c2908523017256d4633402d802204040968c652bae31bc0088469054e22549198c4918d6319c2fa85230fdd000e02b800181060214017801700220514000802900e225bcaef8255194100061bb81090afa211c41b839b01fe004400180b701020004016919109b2070c09d852318f5000e084857d00222a1c6648111085e1484259807e80030ddc2be8847002211cc00094f70102000c01c8c95232232941d083170276011c2918cb2805f021404180170022016c014802f06e2021c04cc145180d00be00b8bfd025a00bc63c4087802215f409694d10d6e21348c8900f0a26328202dc57d108e167c008805b0132021c6058c07085e175c2598c02810f0044080812d0032021c650409986e2))) (q (q (ReplayFast.packedGroup 6 0x640318007000a00740068039018235d41bc8265062a1e4415582a90c3a05243df804180822fe404d80830066262c4a093c48083016c81e80ab002e01340244039803200a6031803901790066002800d04aa09040148039026a010402e801d062a011400c805b19f20efc4b7890f0f220c542c284d12a321adc05c82ad239656540054041803a03b402040399aea0012014c0051aea095409a806f001a09540688039048202b405983bb12de01b4445802900a901b6036808a805302b41dd896f01a201fc0448029010e130403880848117003412a80d10072090405680b3077625bc02ac09900aa025c2608071012901b6006825501a200e40598eaf00da01fe0d2806880df095403f406780ce0012035c741239100ae337802a80b30554065801c80a3022c00e403d8baa007201bc375007900be145907d018a00bc49f800b00b204d2017c02f127e01fa017c0a9014200dc062800103aa034401793e300c61b1c0d8806e805f01ac0628001006e007407d80a101a2210402880c9077e018c4b791912c2e041401740c980a2018c01b80a100de197405440c5800e1a0c0314037a7c600dc18e893f20fa031a03dc377106e19a44de403780f624fc0628037111600747cd407b8f7a01ec01b95150b5e1ef40648881069a0d0cae981468193222ca8a893f039e1a3c0634037aa2a1ef401b93e5069a0d0c0e795d328a50316062853b03720b3c49f831d018f003412b40c5911a0322001c00308c200aa061c2a7001502f600381348147093c02140798b52527a03ac12b000e0364031405788ba033c01540158b1a16148c8801528b215b4083402b805632740998056805701d40158013001500ae0058057017a300c8d3802b071e01e2015c0bd1806031405180571a8a00ac6ec40bd825e015a053c3bf12da20dc07e80ef0b0a13ec4b7890f231a031c06140a380ae01d42d5846d001501d603a8cb880f30efc4b783a3196d01d60058079018a01d40068d3c80eb015c03a809f86d2023e1c9874a80f30e4caac896d018a015c00582d7183d01d603a805680ef1eecaac4075825e300a015c3a51ae1009e00e809f000a030400682531aea009c05380630056001c02980a280e7023c03b4041817a01e201cc36b06ea011a017c075270601ca016c039008200bc298802c81b3528400540198032009c1ce802480330e4c1c78018806300c4005401f8dd60b92003c0d901a2007c2c28007071e003496480a8803f003400f812317f1007e06e80d1000e0e3c964812301a2007c4f640dd800e03441b580dd0a92048c07c803281bb034426b8007800e028206dc38f03aa0af44664007846602a406880d701b2001c2c292c9072601a2003c0d90246035c068803307260c2c964896d0a9227b448985b5000d0366094807e81af08ac00540d1803a016a006c00d0015013638393c5231640242618a3a801b035c2c48473049a0914119824903da436499d85a924024874741937d0caa149c10a820704121b740e7800d2466116c09c810506ae3cc4b3e80d1065201343c282dc809b3b4c75f8f6d009a3c8206bc00b000a093411982491aea4d2c09a801f054103461d68141102e1562067c0cf1012062411f40cf9012033c21e842520c1033e82b843122790336605812f00c5032e2c5840c819314eca8a826b0f7a20c44168621039d031e2d18204818b04ac02b40c3872251dc9c4404f803a013a060c23d014102fe23485a921b2149c25340bd80ee011c298803480030004a3940058002001200ec0010039023e000808e81770004a3640b7800258f205ac0011cbd02ce00094c681630004a7940af8002410a056c001287d02ae0008b308153000462b40a780023682051c0011a9102860008c6c813f00046f3409d8002398a04dc0011a6502660008dd0812f0004681409580023872044c0011b71021e0008d24810b000472d40838002339a040c0011aa501fe0008ca280f300047204077800238e203ac0011b4501ce0008dfe80df0004640406d8002331a035c001192501a60008cd680c70004668405d8002302202dc00119a9015e0008cb080ab00046d4404f80023702024c0011a7d011e0008dac8087000461f40418002358201fc0011a7500e60008d9c806b00046844033800234d2017c00119d900b60008d908057000467d402980023782013c0011ba900960008e42803700047374019800237a200bc0011b8500462c588990ba5003642188450085002e000800a800f4da49d74003856609a40018441087a4522001c4492c9d000600d800300520044003800112be31fa001c00d0252005c00c800d000600440038c8300d231e463f80970966175c63d4019801a004400380010156321a006c0170b3a0064001857f000e00046418c19073e00346438377046201dc01f8c4a801b001c001857f0b3a0044000820d0466312c02e80890b8612cc63d85d718fe14940064019800e000c00c859d0afe000463c8c83183208cc1c98c4b2ab20224b3a896d0a420714259891318fe038463d4003800e000c5fe4019804e322200bc0271912001e00382410001001e01280190022005c003852105de0514000802700f200ac0168523199212cc085809718aa08c40c2402d805600046598caf00d203440178251193a08c4628402b804e273a00cc017000e004400c8cb70a46) (ReplayFast.packedGroup 6 0x140078ca8800b00640118003183a000400583f1002a007c01485a9003a004411c921d186e1adc019400380060014006802d0016023c0004015823e0002002c0030002002c006801b07e20012003c01b000b200401240038006008c0068bf5182a30640028c2b002a309c27d89bd185228d401388d50726001c336803b182d0016011800100160fc4616883f0b5204140088c230f6630a2001c0010016008c00c800517ea30740108c2b01ee00f490085a9005e487437e823900063a3c10a93d511be304a010c023000a2fd400a8c27001a008c60a8bf5003230744de8a3511aa002caef8921003e08ac60b40158032008c60e800d182a0004005858904a609044008c13035e00541638c28802b024400a896e800b000400582c30016000400b8019000a068400580c70456006400281a1018e00340188c01005a0184000800b0b12007c010933b00fa4872010c83f004200f46068307064e0a946034031800a0004005800d00620fc407b803d003e00a41cf8033005a1d2a019c0190002002c6538671056a18da018c0050016000400b800d003234140d0800b0002031c018808f0456006a018c019001a3414000800b19521614018801f056a1772018c0190342035c0634005801600640068001006200cc01a8029000a30dc6548c4f04721614632808d004a006a002c035001a002c0008025000900d600580190002094c1208801186e311406f81ca8067002c07b800107e200640028c37047200ba002c01f073e002c011800d000201dc0024031800200640068c0117ee00b4129823900522fec01883f10796007a018cbf704a60034000800b01264cea017c001003a016499d402d86d20d9c5fc4029805a00c466d802f194a002c0318029006d00c601880c318b100c601a8c0b00c600cc44c8cd9005a00bc652800b0256309c21a82d7192a25b4018892118dd00d6031802f194a00b41c9800b0866049c62c8077184d00ce0198035005e00b466d80630016329409380378812309a01ac02f005a336c031800b194a0f2460540338016018c91c85890066229495340338066018c8bf834900161bac41f802d10ca018c23485a90b12067c05f403380161bac35b8063005a219423485a90b1200cc86c80bf03a21d64030818a8067002c99d8062805b002c00f802f002600b2018c02f194a0e4404895fb02c500be0998062805b00b40148c26805b336c6528865004e33641b58391019a00b40538cc8805b077400540298256018a013c01f05020002012c589243a3a0c14b86f4804704ac000401f803630b409580688037006c0068c5e802f16a400b401b804e008c63a801f19c6006c6558069004a002a011c00b00d2006c655801f19c6008c608805300f23372013c023182100961d28920804704bc034401f804631d4034800b08d216a425387210e4a1624032801f08b60d2402f86b704720184623401f8e4a056c00f82c0804701a400580250dca22740114025801601a4106801c804748e423485a9107e16241e991de803b02fc90e401b826601a200cc1330001005e9d78741243900268e591e0800f1b1c1c981d501b6196c01b8a3b0aaa3eba001c847000204bc001823900ea0e041da803d06d200246168c4719c25074338897311a2001a004c001013e0e4c0068001047201d41c083b5000a00f46148c13012225b4489800100420e0413283a900ea436499d86ff0caa089c111872102b621a4052826f08ae1e7407a82f0800f566435b82b50e6900161b48c5f011e3052001c23d04720904006800b000637146d78bf906d20012001c241001608e4001836719b6001603a80cd0752014401e802104ca310466c8cdd184e0c1c19385a50cfa3324025957f01aa1e7437f87ed046e085a001c241047a3292000c01d00b6000c11c8027001a093c1298063002e00146ba8019000e0074000803501021614046825b00490006001825300c6001c11c8001001a093c00b80051aea009c00c83750b1a00741df92c9001225b42a489131f5e102c8ff803300d652aa00cc0070156011c027804917f205942d181450111005e001825300c6001c1278239000a007400680b51aea009c00b8047009e00044f684d0802f007400b8ca90136183404e4017800e0dd44f6884d1462250c9c5807300024b22001c0170032002c07680028033005c001825500cd000e00180c10051000e10680c707a2083400180c700c6001c00c801b001a00146ba8063000e08340638003003200b40cb8022805b00740a2802c8047083406383d70359006e25f800d000a031c0018d75003a255c350853500360e9c2d795070c4a06f430f802d016a401a00cc0bb0046010c058824680070014063837900c6001c006827506220e841338019000600bca8580f500ad00be00280c7001a0de4188801904ea4df402b4003818e001413a80570006141c9be84a0803309948e592fd25fd005e00b802f0032006e0028d75018209540318007015e0074006806900b6034c0318707000e00740a2802d016a27b42ee884d274a012200cc0170062019a00bc039008a00640318007047a005c1d3888f29ce02ec01190b7048e40ac0d480a2802f0304002831b06f2011400c8063000e007400680af1aea1e4405b804102920aa412c803f0036005c03d8032807f02ec02d864f007e01243178082808b)) (q (ReplayFast.packedGroup 2 0x1c005800d000204bc016808f0011001e00380098002002c00f800d155a004c01240078002002c011800d10ca16a42348005000e007437e933b240208e41138c13001208541f24007800217440014005802e0002001c001025e002c0118019001a00040018c1d000a001c00180190002002c0118c1d1802) (ReplayFast.packedGroup 1 0x400185c90032001c0068ca7004630740058469000a129c37e921d2402002401486ff0d6e11440158636801b000c2a08000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42998 : (runProg 6 (evenMask 217) (s42998,get4 s42998 0) p42998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h88 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3079,Z6680,(R u1 Z3 1)⟩,⟨(R u88 Z1125 88),Z3829,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1757,(R (R Z4910 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u113 Z2517 113),Z5639,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u71 71),Z3263,(R (R Z6970 u64 64) u70 70),(R (R Z244 u70 70) u71 71)⟩,⟨Z1321,(R (R Z4086 u12 12) u76 76),Z1321,Z1321⟩,⟨Z1940,(R (R Z4986 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2654,(R Z5964 u68 68),Z2654,Z2654⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3422,(R Z7580 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1424,Z4248,Z1424,Z1424⟩,⟨Z2212,Z5132,Z2212,Z2212⟩,⟨Z2791,Z6238,Z2791,Z2791⟩⟩,⟨⟨Z959,Z3637,(R Z7847 u64 64),Z959⟩,⟨(R u93 Z1533 93),Z4518,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z5371,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u106 Z2978 106),(R Z6529 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3095,(R (R (R Z6730 u64 64) u68 68) u70 70),(R u65 Z24 65)⟩,⟨(R u88 Z1175 88),Z3861,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1815,(R (R Z4928 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z5695,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3306,(R Z7165 u71 71),(R (R Z322 u8 8) u39 39)⟩,⟨Z1350,(R (R Z4112 u12 12) u76 76),Z1350,Z1350⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5006 u12 12) u76 76),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2679,(R Z6004 u68 68),Z2679,Z2679⟩⟩,⟨⟨(R Z776 u71 71),Z3488,(R Z7632 u64 64),(R Z776 u71 71)⟩,⟨(R Z1460 u76 76),Z4310,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2242,Z5163,Z2242,Z2242⟩,⟨(R u103 Z2829 103),Z6358,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z989,Z3675,Z989,Z989⟩,⟨(R u93 Z1580 93),Z4583,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z5426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3003,Z6564,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 (R u93 Z3147 93) 109),(R Z6811 u68 68),(R u1 Z43 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z3885,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z1833,(R (R Z4948 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z5745,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3324,Z7390,(R (R Z483 u12 12) u42 42)⟩,⟨Z1376,Z4136,Z1376,Z1376⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5026 u12 12) u76 76),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2746,(R Z6060 u70 70),Z2746,Z2746⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3528,(R Z7741 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1483 29),Z4366,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2280 106),Z5218,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u88 Z2870 88),(R Z6398 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z1019,Z3739,Z1019,Z1019⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4620,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5501,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3033,(R Z6600 u64 64),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3208,(R Z6850 u68 68),(R u1 Z102 1)⟩,⟨(R u29 Z1266 29),(R (R Z4067 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z4966 u12 12) u76 76),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2628,Z5808,Z2628,Z2628⟩⟩,⟨⟨(R Z533 u12 12),Z3357,(R Z7539 u104 104),(R Z533 u12 12)⟩,⟨Z1402,Z4198,Z1402,Z1402⟩,⟨(R u106 Z2183 106),(R (R Z5055 u12 12) u76 76),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2772,Z6170,Z2772,Z2772⟩⟩,⟨⟨Z926,Z3586,(R Z7796 u64 64),Z926⟩,⟨(R u93 Z1499 93),Z4458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z5322,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2942,(R Z6446 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u93 Z1070 93),Z3793,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4711,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2498 49),Z5572,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3052,Z6638,Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3083,Z6684,(R u1 Z7 1)⟩,⟨(R u88 Z1136 88),Z3843,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1786 u39 39),(R (R Z4916 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z5649,Z2522,Z2522⟩⟩,⟨⟨Z264,Z3294,(R (R (R Z7015 u64 64) u70 70) u104 104),Z264⟩,⟨Z1328,(R (R Z4098 u12 12) u76 76),Z1328,Z1328⟩,⟨Z1948,(R (R Z4990 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2663,(R Z5976 u68 68),Z2663,Z2663⟩⟩,⟨⟨Z671,Z3428,(R Z7596 u64 64),Z671⟩,⟨(R Z1434 u12 12),Z4258,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2224,Z5143,Z2224,Z2224⟩,⟨Z2802,Z6256,Z2802,Z2802⟩⟩,⟨⟨Z968,Z3644,Z968,Z968⟩,⟨Z1552,Z4534,Z1552,Z1552⟩,⟨(R u109 Z2357 109),Z5379,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u106 Z2984 106),Z6536,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3099,(R Z6770 u68 68),(R u65 Z28 65)⟩,⟨(R u88 Z1183 88),Z3873,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1821,(R (R Z4934 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z5702,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3311,(R Z7247 u64 64),(R u1 Z408 1)⟩,⟨Z1355,(R (R Z4116 u12 12) u76 76),Z1355,Z1355⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R Z5010 u12 12) u76 76),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2705,(R Z6012 u68 68),Z2705,Z2705⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z3495,(R (R Z7711 u64 64) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1464 u76 76),Z4326,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2259,Z5180,Z2259,Z2259⟩,⟨Z2835,Z6368,Z2835,Z2835⟩⟩,⟨⟨Z997,Z3716,Z997,Z997⟩,⟨(R u93 Z1590 93),Z4599,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5449,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3011,(R Z6570 u104 104),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3180 u64 64),(R (R Z6831 u68 68) u104 104),(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z4051 u12 12) u76 76),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1837,(R (R Z4952 u12 12) u76 76),Z1837,Z1837⟩,⟨Z2600,Z5757,Z2600,Z2600⟩⟩,⟨⟨(R u106 Z495 106),Z3328,Z7495,(R u106 Z495 106)⟩,⟨Z1382,Z4154,Z1382,Z1382⟩,⟨(R u106 Z2165 106),(R (R Z5043 u12 12) u76 76),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2750,(R Z6082 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z883,Z3538,Z7748,Z883⟩,⟨(R u93 Z1487 93),Z4386,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z5230,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2877,Z6412,Z2877,Z2877⟩⟩,⟨⟨(R u88 Z1026 88),Z3759,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u80 Z1642 80),Z4679,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2468 80),Z5508,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3038,(R Z6608 u104 104),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3233 u64 64),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R Z4073 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4970 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2640,Z5864,Z2640,Z2640⟩⟩,⟨⟨Z551,Z3375,(R Z7543 u104 104),Z551⟩,⟨Z1408,Z4207,Z1408,Z1408⟩,⟨(R u106 Z2187 106),Z5069,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2776,Z6184,Z2776,Z2776⟩⟩,⟨⟨Z930,Z3596,(R Z7810 u104 104),Z930⟩,⟨(R u29 Z1503 29),Z4478,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z5342,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2959,(R Z6504 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R u93 Z1083 93),Z3799,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1712,Z4719,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z5580,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3060,(R Z6651 u64 64),Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3087,Z6692,(R u1 Z15 1)⟩,⟨Z1161,Z3849,Z1161,Z1161⟩,⟨(R u103 Z1796 103),(R (R Z4920 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),Z5661,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3298,(R (R Z7087 u71 71) u104 104),(R Z268 u8 8)⟩,⟨Z1336,(R (R Z4102 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z1971 u104 104),(R (R Z4996 u12 12) u76 76),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2670,(R Z5988 u68 68),Z2670,Z2670⟩⟩,⟨⟨Z696,Z3455,(R (R Z7611 u64 64) u104 104),Z696⟩,⟨Z1440,Z4274,Z1440,Z1440⟩,⟨Z2232,Z5151,Z2232,Z2232⟩,⟨Z2815,Z6274,Z2815,Z2815⟩⟩,⟨⟨Z979,Z3651,Z979,Z979⟩,⟨(R u29 Z1556 29),Z4550,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5385,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u106 Z2988 106),Z6542,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩⟩,⟨⟨⟨Z35,Z3103,(R (R Z6798 u68 68) u104 104),Z35⟩,⟨(R u88 Z1229 88),Z3877,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1825,(R (R Z4938 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z5713,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3315,(R Z7312 u104 104),(R u1 Z421 1)⟩,⟨Z1359,(R (R Z4120 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2044,(R (R Z5016 u12 12) u76 76),Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R Z6020 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z819 80),Z3501,(R Z7726 u64 64),(R u80 Z819 80)⟩,⟨(R u29 Z1470 29),Z4349,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2268 u12 12) u42 42),Z5184,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z2846,Z6378,Z2846,Z2846⟩⟩,⟨⟨Z1004,Z3724,Z1004,Z1004⟩,⟨(R u93 Z1594 93),Z4607,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z5462,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3021,Z6576,Z3021,Z3021⟩⟩⟩,⟨⟨⟨Z88,Z3195,(R Z6839 u68 68),Z88⟩,⟨(R u88 Z1245 88),(R (R Z4057 u12 12) u76 76),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1846,(R (R Z4956 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2605 113),Z5783,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z505 106),Z3335,Z7516,(R u106 Z505 106)⟩,⟨Z1388,Z4170,Z1388,Z1388⟩,⟨(R u106 Z2174 106),(R (R Z5047 u12 12) u76 76),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2759,(R Z6120 u71 71),Z2759,Z2759⟩⟩,⟨⟨Z901,Z3572,Z7761,Z901⟩,⟨(R u93 Z1491 93),Z4422,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5257,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2887 u104 104),Z6426,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z1039 u68 68),Z3763,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z4690,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u80 Z2480 80),Z5527,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3044,(R Z6620 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3242,(R Z6876 u68 68),(R (R Z163 u8 8) u12 12)⟩,⟨Z1304,(R (R Z4078 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4976 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2646,Z5938,Z2646,Z2646⟩⟩,⟨⟨Z558,Z3385,(R Z7551 u64 64),Z558⟩,⟨Z1412,Z4215,Z1412,Z1412⟩,⟨Z2193,Z5093,Z2193,Z2193⟩,⟨Z2780,(R Z6204 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z934,Z3616,(R Z7822 u64 64),Z934⟩,⟨(R u29 Z1507 29),Z4492,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z5354,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2968,Z6514,Z2968,Z2968⟩⟩,⟨⟨Z1105,Z3813,Z1105,Z1105⟩,⟨(R Z1736 u42 42),Z4731,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2509 113),Z5595,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3067,Z6660,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3091,Z6704,(R u65 Z20 65)⟩,⟨(R Z1170 u24 24),Z3855,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1800,(R (R Z4924 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z5670,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3302,(R (R Z7136 u64 64) u71 71),(R Z273 u8 8)⟩,⟨Z1346,(R (R Z4106 u12 12) u76 76),Z1346,Z1346⟩,⟨(R Z1975 u70 70),(R (R Z5000 u12 12) u76 76),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2675,(R Z5994 u68 68),Z2675,Z2675⟩⟩,⟨⟨(R Z745 u16 16),Z3462,Z7625,(R Z745 u16 16)⟩,⟨Z1448,Z4294,Z1448,Z1448⟩,⟨Z2238,Z5156,Z2238,Z2238⟩,⟨(R u103 Z2821 103),Z6288,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z984,Z3665,Z984,Z984⟩,⟨(R u29 Z1566 29),Z4570,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z5403,Z2382,Z2382⟩,⟨(R u106 Z2992 106),Z6552,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u45 (R u29 Z3121 29) 45),(R (R Z6805 u64 64) u68 68),(R u1 Z39 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z3881,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1829,(R (R Z4942 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u49 Z2578 49),Z5720,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3319,(R Z7352 u64 64),Z459⟩,⟨Z1369,Z4126,Z1369,Z1369⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5020 u12 12) u76 76),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2736,(R (R Z6028 u64 64) u68 68),Z2736,Z2736⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3510,(R Z7733 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1474 29),Z4358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z5190,Z2273,Z2273⟩,⟨(R (R Z2865 u24 24) u64 64),Z6386,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z1014 u24 24),Z3732,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4615,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,Z5494,Z2435,Z2435⟩,⟨Z3029,Z6588,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3201,(R Z6845 u68 68),(R u1 Z92 1)⟩,⟨Z1254,(R (R Z4062 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z1865 u104 104),(R (R Z4962 u12 12) u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2615 113),Z5788,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z525,Z3351,(R Z7523 u104 104),Z525⟩,⟨Z1394,Z4186,Z1394,Z1394⟩,⟨(R u106 Z2179 106),(R (R Z5051 u12 12) u76 76),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2768,(R Z6148 u71 71),Z2768,Z2768⟩⟩,⟨⟨Z920,Z3579,(R Z7770 u104 104),Z920⟩,⟨(R u93 Z1495 93),Z4430,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),Z5303,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u113 Z2927 113),Z6434,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u29 Z1051 29),Z3769,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4698,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z5549,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3048,(R (R Z6628 u64 64) u104 104),Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3258,(R (R Z6883 u64 64) u68 68),(R (R Z167 u8 8) u12 12)⟩,⟨Z1311,(R (R Z4082 u12 12) u76 76),Z1311,Z1311⟩,⟨Z1934,(R (R Z4980 u12 12) u76 76),Z1934,Z1934⟩,⟨Z2650,(R (R Z5956 u68 68) u70 70),Z2650,Z2650⟩⟩,⟨⟨(R Z562 u76 76),Z3413,(R Z7563 u64 64),(R Z562 u76 76)⟩,⟨Z1417,Z4231,Z1417,Z1417⟩,⟨Z2205,Z5100,Z2205,Z2205⟩,⟨Z2784,Z6220,Z2784,Z2784⟩⟩,⟨⟨Z953,Z3620,(R Z7832 u64 64),Z953⟩,⟨(R u93 Z1527 93),Z4502,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z5360,Z2329,Z2329⟩,⟨(R Z2972 u42 42),Z6522,(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R Z1118 u24 24),Z3823,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u106 Z1752 106),(R (R Z4906 u12 12) u76 76),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2513 113),Z5614,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3074 u64 64),(R Z6672 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3080,Z6681,(R u1 Z4 1)⟩,⟨Z1128,Z3830,Z1128,Z1128⟩,⟨(R u106 Z1758 106),(R (R Z4911 u12 12) u76 76),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2518 113),Z5644,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,Z3291,(R Z6987 u70 70),Z255⟩,⟨Z1322,(R (R Z4087 u12 12) u76 76),Z1322,Z1322⟩,⟨Z1943,(R (R Z4987 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2659,(R Z5966 u68 68),Z2659,Z2659⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3424,Z7582,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1426,Z4250,Z1426,Z1426⟩,⟨Z2217,Z5133,Z2217,Z2217⟩,⟨Z2792,Z6244,Z2792,Z2792⟩⟩,⟨⟨Z960,Z3639,(R Z7848 u64 64),Z960⟩,⟨(R u93 Z1534 93),Z4519,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z5372,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2979,(R Z6530 u64 64),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3096,(R (R (R Z6747 u64 64) u68 68) u71 71),(R u65 Z25 65)⟩,⟨(R u88 Z1178 88),Z3864,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1818,(R (R Z4931 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z5696,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3307,(R (R Z7166 u64 64) u71 71),(R (R Z323 u8 8) u39 39)⟩,⟨Z1351,(R (R Z4113 u12 12) u76 76),Z1351,Z1351⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R Z5007 u12 12) u76 76),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2680,(R Z6006 u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z3489,(R Z7696 u64 64),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1461,Z4314,Z1461,Z1461⟩,⟨Z2247,Z5164,Z2247,Z2247⟩,⟨(R u103 Z2830 103),Z6360,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z991,Z3677,Z991,Z991⟩,⟨(R u93 Z1581 93),Z4584,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z5438,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3005,(R Z6566 u64 64),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 (R u93 Z3150 93) 109),(R Z6812 u68 68),(R u1 Z44 1)⟩,⟨(R u88 Z1238 88),Z3886,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1834,(R (R Z4949 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z5746,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3325,Z7490,(R (R Z485 u12 12) u42 42)⟩,⟨Z1378,Z4146,Z1378,Z1378⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5027 u12 12) u76 76),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2747,(R Z6064 u70 70),Z2747,Z2747⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3531,(R Z7742 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1484 93),Z4374,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2282 106),Z5220,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2871,(R Z6400 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u88 Z1020 88),Z3741,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4674,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5502,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3034,(R Z6602 u104 104),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3209,(R (R Z6855 u64 64) u68 68),(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),(R (R Z4069 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1871,(R (R Z4967 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2633,Z5809,Z2633,Z2633⟩⟩,⟨⟨(R Z534 u12 12),Z3359,(R Z7540 u104 104),(R Z534 u12 12)⟩,⟨Z1404,Z4199,Z1404,Z1404⟩,⟨(R u106 Z2184 106),(R (R Z5056 u12 12) u76 76),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2773,Z6172,Z2773,Z2773⟩⟩,⟨⟨Z927,Z3589,(R Z7797 u104 104),Z927⟩,⟨Z1500,Z4470,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z5323,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2946,(R Z6448 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u93 Z1076 93),Z3794,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z5577,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3054,Z6640,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3084,(R Z6686 u64 64),(R u1 Z9 1)⟩,⟨(R Z1146 u70 70),Z3845,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1787 u39 39),(R (R Z4917 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z5654,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z265,Z3295,(R (R Z7021 u64 64) u70 70),Z265⟩,⟨Z1329,(R (R Z4099 u12 12) u76 76),Z1329,Z1329⟩,⟨Z1949,(R (R Z4991 u12 12) u76 76),Z1949,Z1949⟩,⟨Z2665,(R Z5978 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z688,Z3430,(R Z7604 u64 64),Z688⟩,⟨(R Z1437 u12 12),Z4262,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2225,Z5146,Z2225,Z2225⟩,⟨Z2805,Z6260,Z2805,Z2805⟩⟩,⟨⟨Z970,Z3645,Z970,Z970⟩,⟨Z1553,Z4538,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5380,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2985,(R Z6538 u104 104),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3100,(R (R Z6778 u64 64) u68 68),(R u65 Z29 65)⟩,⟨Z1187,Z3874,Z1187,Z1187⟩,⟨Z1822,(R (R Z4935 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z5704,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3312,(R Z7282 u64 64),(R u1 Z414 1)⟩,⟨Z1356,(R (R Z4117 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u103 (R Z2029 u71 71) 103),(R (R Z5011 u12 12) u76 76),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨(R u113 Z2708 113),(R Z6014 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z3496,(R Z7717 u64 64),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1465 u76 76),Z4330,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5181,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z2840,(R Z6370 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z998,Z3718,Z998,Z998⟩,⟨(R u93 Z1591 93),Z4602,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z5451,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3012,(R Z6571 u104 104),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3181 u64 64),(R Z6833 u68 68),(R u65 Z70 65)⟩,⟨(R u88 Z1242 88),(R (R Z4054 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1838,(R (R Z4953 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z5760,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3329,Z7496,Z502⟩,⟨Z1383,Z4155,Z1383,Z1383⟩,⟨(R u106 Z2170 106),(R (R Z5044 u12 12) u76 76),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2752,(R Z6084 u70 70),Z2752,Z2752⟩⟩,⟨⟨Z894,Z3540,(R Z7753 u64 64),Z894⟩,⟨(R u93 Z1488 93),Z4402,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z5234,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u88 Z2879 88),Z6416,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z1028 88),Z3760,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u88 Z1643 88),Z4682,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u80 Z2471 80),Z5521,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3041,(R Z6610 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3234 u64 64),(R Z6863 u68 68),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R Z4074 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1905 109),(R (R Z4973 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2642,Z5865,Z2642,Z2642⟩⟩,⟨⟨Z555,Z3380,(R Z7544 u104 104),Z555⟩,⟨Z1409,Z4210,Z1409,Z1409⟩,⟨(R u106 Z2188 106),Z5071,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2777,Z6190,Z2777,Z2777⟩⟩,⟨⟨Z931,Z3613,(R (R Z7811 u64 64) u104 104),Z931⟩,⟨(R u29 Z1504 29),Z4479,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z5347,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2961,Z6508,Z2961,Z2961⟩⟩,⟨⟨Z1091,Z3800,Z1091,Z1091⟩,⟨(R Z1733 u42 42),Z4720,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2506 113),Z5588,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3061,(R Z6652 u64 64),Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3088,Z6694,(R u1 Z16 1)⟩,⟨Z1164,Z3850,Z1164,Z1164⟩,⟨(R u103 Z1797 103),(R (R Z4921 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),Z5666,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3299,(R (R Z7094 u64 64) u71 71),(R Z269 u8 8)⟩,⟨Z1341,(R (R Z4103 u12 12) u76 76),Z1341,Z1341⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z4997 u12 12) u76 76),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2671,(R Z5990 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u80 Z709 80),Z3456,Z7612,(R u80 Z709 80)⟩,⟨Z1441,Z4276,Z1441,Z1441⟩,⟨Z2235,Z5152,Z2235,Z2235⟩,⟨(R u103 Z2816 103),Z6276,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z980,Z3654,Z980,Z980⟩,⟨(R u29 Z1557 29),Z4552,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),Z5386,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u106 Z2989 106),Z6544,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3104,(R Z6799 u68 68),(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z3878,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1826,(R (R Z4939 u12 12) u76 76),Z1826,Z1826⟩,⟨Z2575,Z5715,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3316,Z7321,(R u65 Z434 65)⟩,⟨Z1360,Z4122,Z1360,Z1360⟩,⟨Z2047,(R (R Z5017 u12 12) u76 76),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R Z6022 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z3503,(R Z7729 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1471 29),Z4350,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u106 Z2269 106),Z5185,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2852,Z6380,Z2852,Z2852⟩⟩,⟨⟨Z1005,Z3725,Z1005,Z1005⟩,⟨(R u93 Z1595 93),Z4610,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5464,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3023,Z6580,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3197,(R (R Z6840 u68 68) u104 104),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),(R (R Z4058 u12 12) u76 76),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z1847,(R (R Z4957 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z5785,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3337,Z7517,(R Z506 u76 76)⟩,⟨Z1389,Z4174,Z1389,Z1389⟩,⟨(R u106 Z2176 106),(R (R Z5048 u12 12) u76 76),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2762,(R Z6126 u71 71),Z2762,Z2762⟩⟩,⟨⟨Z906,Z3574,(R Z7762 u64 64),Z906⟩,⟨(R u93 Z1492 93),Z4423,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z5263,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z1042,Z3764,Z1042,Z1042⟩,⟨(R u88 Z1650 88),Z4691,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2482 u104 104),Z5531,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3045,(R Z6624 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3244,(R (R Z6877 u64 64) u68 68),(R Z164 u8 8)⟩,⟨Z1307,(R (R Z4079 u12 12) u76 76),Z1307,Z1307⟩,⟨Z1924,(R (R Z4977 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2647,Z5942,Z2647,Z2647⟩⟩,⟨⟨(R Z559 u76 76),Z3386,(R Z7556 u64 64),(R Z559 u76 76)⟩,⟨Z1413,Z4218,Z1413,Z1413⟩,⟨Z2197,Z5096,Z2197,Z2197⟩,⟨Z2781,Z6212,Z2781,Z2781⟩⟩,⟨⟨Z936,Z3617,Z7825,Z936⟩,⟨(R u29 Z1508 29),Z4494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z5357,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2969 u42 42),Z6516,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z1114,Z3818,Z1114,Z1114⟩,⟨(R Z1737 u42 42),Z4732,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2510 113),Z5603,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3068,Z6664,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3092,(R Z6708 u64 64),(R u65 Z21 65)⟩,⟨(R Z1171 u24 24),Z3856,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z4925 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z5671,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z314,Z3303,(R (R Z7146 u71 71) u104 104),Z314⟩,⟨Z1347,(R (R Z4107 u12 12) u76 76),Z1347,Z1347⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5001 u12 12) u76 76),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2676,(R Z5996 u68 68),Z2676,Z2676⟩⟩,⟨⟨(R Z747 u16 16),Z3463,(R Z7626 u64 64),(R Z747 u16 16)⟩,⟨Z1452,Z4298,Z1452,Z1452⟩,⟨Z2239,Z5159,Z2239,Z2239⟩,⟨Z2822,(R Z6292 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z985,Z3670,Z985,Z985⟩,⟨(R u29 Z1567 29),Z4574,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z5407,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2994,Z6554,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 (R u29 Z3124 29) 45),(R Z6807 u68 68),(R u1 Z40 1)⟩,⟨(R u88 Z1234 88),Z3882,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1830,(R (R Z4943 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2579 49),Z5723,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z465,Z3320,(R Z7361 u64 64),Z465⟩,⟨Z1370,Z4130,Z1370,Z1370⟩,⟨(R (R Z2054 u8 8) u39 39),(R (R Z5023 u12 12) u76 76),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2737,(R Z6036 u70 70),Z2737,Z2737⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3512,Z7734,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1475 29),Z4360,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2274,Z5203,Z2274,Z2274⟩,⟨(R (R Z2866 u24 24) u64 64),Z6388,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z1015 u24 24),Z3733,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4616,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2446,Z5498,Z2446,Z2446⟩,⟨Z3030,Z6592,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3205,(R (R Z6847 u64 64) u68 68),(R u1 Z99 1)⟩,⟨(R u29 Z1255 29),(R (R Z4063 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z4963 u12 12) u76 76),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2616 113),Z5802,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z529,Z3352,(R Z7530 u64 64),Z529⟩,⟨Z1395,Z4188,Z1395,Z1395⟩,⟨(R u106 Z2180 106),(R (R Z5052 u12 12) u76 76),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2769,(R Z6150 u71 71),Z2769,Z2769⟩⟩,⟨⟨Z922,Z3581,(R (R Z7775 u64 64) u104 104),Z922⟩,⟨(R u93 Z1496 93),Z4435,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z5305,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u113 Z2928 113),Z6436,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u29 Z1056 29),Z3773,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4700,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z5550,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3049,Z6632,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3259,(R (R Z6951 u70 70) u104 104),(R u1 Z195 1)⟩,⟨Z1315,(R (R Z4083 u12 12) u76 76),Z1315,Z1315⟩,⟨Z1936,(R (R Z4981 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2651,(R (R Z5958 u68 68) u71 71),Z2651,Z2651⟩⟩,⟨⟨(R Z563 u76 76),Z3417,(R Z7565 u64 64),(R Z563 u76 76)⟩,⟨Z1418,Z4234,Z1418,Z1418⟩,⟨Z2209,Z5110,Z2209,Z2209⟩,⟨Z2785,Z6224,Z2785,Z2785⟩⟩,⟨⟨Z954,Z3632,Z7835,Z954⟩,⟨(R u93 Z1530 93),Z4506,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z5363,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2973,Z6524,Z2973,Z2973⟩⟩,⟨⟨(R Z1119 u24 24),Z3825,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u106 Z1753 106),(R (R Z4907 u12 12) u76 76),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2514 113),Z5615,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3075 u64 64),Z6674,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3081,Z6682,(R u1 Z5 1)⟩,⟨(R u88 Z1132 88),Z3832,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1761,(R (R Z4912 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z5647,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z256,Z3292,(R (R Z6991 u64 64) u70 70),Z256⟩,⟨Z1323,(R (R Z4088 u12 12) u76 76),Z1323,Z1323⟩,⟨Z1945,(R (R Z4988 u12 12) u76 76),Z1945,Z1945⟩,⟨Z2660,(R Z5968 u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3425,Z7583,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1428,Z4252,Z1428,Z1428⟩,⟨Z2220,Z5139,Z2220,Z2220⟩,⟨Z2794,Z6250,Z2794,Z2794⟩⟩,⟨⟨Z962,Z3641,Z962,Z962⟩,⟨(R u93 Z1535 93),Z4531,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z5373,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u106 Z2982 106),(R Z6532 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3097,(R Z6766 u68 68),(R u65 Z26 65)⟩,⟨(R u88 Z1179 88),Z3866,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1819,(R (R Z4932 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z5697,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3308,(R Z7207 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1353,(R (R Z4114 u12 12) u76 76),Z1353,Z1353⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R Z5008 u12 12) u76 76),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2681,(R Z6008 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u80 Z806 80),Z3491,(R Z7704 u64 64),(R u80 Z806 80)⟩,⟨(R Z1462 u76 76),Z4318,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2248,Z5178,Z2248,Z2248⟩,⟨(R u103 Z2832 103),Z6364,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z992,Z3691,Z992,Z992⟩,⟨(R u93 Z1582 93),Z4587,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z5441,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3006,(R Z6567 u64 64),Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 (R u93 Z3151 93) 109),(R Z6813 u68 68),(R u1 Z45 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z3899 u12 12) u76 76),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1835,(R (R Z4950 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z5747,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z3326,(R Z7493 u104 104),Z491⟩,⟨Z1380,Z4148,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R (R Z5028 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2748,(R (R Z6072 u70 70) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3533,(R Z7746 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1485 93),Z4378,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2285,Z5225,Z2285,Z2285⟩,⟨(R u88 Z2873 88),Z6406,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 Z1022 88),Z3756,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4675,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5504,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3035,(R Z6604 u104 104),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3211,(R (R Z6856 u68 68) u104 104),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z4070 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z1879 45),(R (R Z4968 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2636,Z5856,Z2636,Z2636⟩⟩,⟨⟨(R Z536 u12 12),Z3372,(R Z7541 u104 104),(R Z536 u12 12)⟩,⟨Z1406,Z4203,Z1406,Z1406⟩,⟨(R u106 Z2185 106),Z5064,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2774,Z6180,Z2774,Z2774⟩⟩,⟨⟨Z928,Z3591,(R (R Z7802 u64 64) u104 104),Z928⟩,⟨(R u29 Z1501 29),Z4471,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5335,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2950,Z6496,Z2950,Z2950⟩⟩,⟨⟨(R u93 Z1077 93),Z3795,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4714,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2500 49),Z5578,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3055,Z6644,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3085,(R Z6688 u64 64),(R u1 Z11 1)⟩,⟨Z1148,Z3847,Z1148,Z1148⟩,⟨(R Z1788 u39 39),(R (R Z4918 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z5657,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z266,Z3296,(R Z7029 u70 70),Z266⟩,⟨Z1330,(R (R Z4100 u12 12) u76 76),Z1330,Z1330⟩,⟨Z1956,(R (R Z4992 u12 12) u76 76),Z1956,Z1956⟩,⟨Z2668,(R Z5980 u68 68),Z2668,Z2668⟩⟩,⟨⟨(R Z694 u16 16),Z3451,(R Z7606 u104 104),(R Z694 u16 16)⟩,⟨(R Z1438 u12 12),Z4266,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2229,Z5147,Z2229,Z2229⟩,⟨(R Z2810 u39 39),Z6268,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z971,Z3647,Z971,Z971⟩,⟨(R u29 Z1554 29),Z4546,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5381,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u106 Z2986 106),(R Z6539 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3101,(R Z6793 u68 68),(R u65 Z31 65)⟩,⟨(R Z1200 u71 71),Z3875,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1823,(R (R Z4936 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z5705,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3313,Z7285,(R u1 Z415 1)⟩,⟨Z1357,(R (R Z4118 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2041,(R (R Z5012 u12 12) u76 76),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R Z6016 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z3498,(R Z7722 u64 64),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1468 29),Z4334,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2266 u12 12) u42 42),Z5182,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z2841,(R Z6372 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z999,Z3719,Z999,Z999⟩,⟨(R u93 Z1592 93),Z4604,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5459,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3016,(R Z6572 u104 104),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3182 u64 64),(R Z6834 u68 68),(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z4055 u12 12) u76 76),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z1839,(R (R Z4954 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u113 Z2603 113),Z5775,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3331,(R Z7500 u64 64),(R u106 Z503 106)⟩,⟨Z1384,Z4156,Z1384,Z1384⟩,⟨(R u106 Z2171 106),(R (R Z5045 u12 12) u76 76),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2754,(R Z6092 u70 70),Z2754,Z2754⟩⟩,⟨⟨Z897,Z3564,(R Z7758 u64 64),Z897⟩,⟨(R u93 Z1489 93),Z4410,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z5252,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u88 Z2881 88),(R Z6420 u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z1030,Z3761,Z1030,Z1030⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4686,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u80 Z2474 80),Z5522,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3042,(R Z6612 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z151,(R Z3235 u64 64),(R (R Z6868 u64 64) u68 68),Z151⟩,⟨(R u93 Z1293 93),(R (R Z4075 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z1906 109),(R (R Z4974 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2644,Z5866,Z2644,Z2644⟩⟩,⟨⟨Z556,Z3382,(R (R Z7545 u64 64) u104 104),Z556⟩,⟨Z1410,Z4211,Z1410,Z1410⟩,⟨Z2189,Z5083,Z2189,Z2189⟩,⟨Z2778,Z6192,Z2778,Z2778⟩⟩,⟨⟨Z932,Z3614,(R (R Z7816 u64 64) u104 104),Z932⟩,⟨(R u29 Z1505 29),Z4490,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5349,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2964,Z6510,Z2964,Z2964⟩⟩,⟨⟨Z1095,Z3801,Z1095,Z1095⟩,⟨(R Z1734 u42 42),Z4726,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2507 113),Z5592,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3062,Z6654,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3089,Z6696,(R u1 Z18 1)⟩,⟨Z1165,Z3852,Z1165,Z1165⟩,⟨(R u103 Z1798 103),(R (R Z4922 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2528 49),Z5668,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3300,(R Z7124 u71 71),(R Z270 u8 8)⟩,⟨Z1344,(R (R Z4104 u12 12) u76 76),Z1344,Z1344⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z4998 u12 12) u76 76),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2672,(R Z5991 u68 68),Z2672,Z2672⟩⟩,⟨⟨(R Z722 u70 70),Z3458,(R Z7617 u64 64),(R Z722 u70 70)⟩,⟨Z1443,Z4278,Z1443,Z1443⟩,⟨Z2236,Z5153,Z2236,Z2236⟩,⟨Z2818,Z6280,Z2818,Z2818⟩⟩,⟨⟨Z982,Z3656,Z982,Z982⟩,⟨(R u29 Z1564 29),Z4565,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z5387,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z2990,Z6548,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3105,(R Z6800 u68 68),(R u1 Z37 1)⟩,⟨(R u88 Z1231 88),Z3879,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1827,(R (R Z4940 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z5716,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3317,Z7323,(R u65 Z446 65)⟩,⟨Z1362,Z4123,Z1362,Z1362⟩,⟨(R Z2051 u39 39),(R (R Z5018 u12 12) u76 76),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2731,(R Z6024 u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3505,Z7730,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1472 29),Z4352,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2270 106),Z5186,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6382,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z1009,Z3726,Z1009,Z1009⟩,⟨Z1604,Z4612,Z1604,Z1604⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5472,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3026,Z6582,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3199,(R Z6841 u68 68),(R u1 Z90 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z4059 u12 12) u76 76),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z1852,(R (R Z4960 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z5786,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z512,Z3339,Z7520,Z512⟩,⟨Z1391,Z4178,Z1391,Z1391⟩,⟨(R u106 Z2177 106),(R (R Z5049 u12 12) u76 76),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2763,(R Z6128 u71 71),Z2763,Z2763⟩⟩,⟨⟨Z907,Z3575,(R Z7767 u64 64),Z907⟩,⟨(R u93 Z1493 93),Z4426,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z5267,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u49 Z2907 49),Z6430,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u29 Z1044 29),Z3765,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u80 Z1651 80),Z4692,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2490 49),Z5537,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3046,(R (R Z6626 u64 64) u104 104),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3246,(R (R Z6880 u64 64) u68 68),(R Z165 u12 12)⟩,⟨Z1309,(R (R Z4080 u12 12) u76 76),Z1309,Z1309⟩,⟨Z1927,(R (R Z4978 u12 12) u76 76),Z1927,Z1927⟩,⟨Z2648,(R Z5951 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R Z560 u76 76),Z3390,Z7559,(R Z560 u76 76)⟩,⟨Z1414,Z4219,Z1414,Z1414⟩,⟨Z2198,Z5097,Z2198,Z2198⟩,⟨Z2782,Z6214,Z2782,Z2782⟩⟩,⟨⟨Z941,Z3618,(R Z7826 u64 64),Z941⟩,⟨(R u29 Z1509 29),Z4498,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z5358,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z2970 u42 42),Z6518,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z1116 u24 24),Z3820,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u106 Z1749 106),(R (R Z4904 u12 12) u76 76),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2511 113),Z5604,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3072,Z6668,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3093,(R Z6712 u64 64),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),Z3857,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z4926 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),Z5675,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3304,(R (R (R Z7151 u64 64) u71 71) u104 104),Z317⟩,⟨Z1348,(R (R Z4110 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u103 Z2015 103),(R (R Z5002 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2677,(R (R Z6000 u68 68) u104 104),Z2677,Z2677⟩⟩,⟨⟨(R Z748 u16 16),Z3465,(R Z7629 u64 64),(R Z748 u16 16)⟩,⟨Z1454,Z4302,Z1454,Z1454⟩,⟨Z2240,Z5160,Z2240,Z2240⟩,⟨(R u103 Z2823 103),Z6350,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z986,Z3671,Z986,Z986⟩,⟨(R u29 Z1568 29),Z4575,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z5410,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2999,Z6556,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 (R u29 Z3125 29) 45),(R Z6809 u68 68),(R u1 Z41 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z3883,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1831,(R (R Z4946 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2586 49),Z5741,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z476,Z3321,(R (R Z7376 u64 64) u104 104),Z476⟩,⟨Z1374,Z4132,Z1374,Z1374⟩,⟨(R Z2107 u42 42),(R (R Z5024 u12 12) u76 76),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2743,(R Z6052 u70 70),Z2743,Z2743⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3517,Z7735,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1476 29),Z4362,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2276,Z5212,Z2276,Z2276⟩,⟨Z2867,Z6392,Z2867,Z2867⟩⟩,⟨⟨(R u88 Z1016 88),Z3735,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4618,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),Z5499,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3031,Z6596,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3206,(R (R Z6848 u68 68) u104 104),(R u1 Z100 1)⟩,⟨(R u29 Z1260 29),(R (R Z4065 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z4964 u12 12) u76 76),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2617 113),Z5806,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z530,Z3353,(R Z7531 u104 104),Z530⟩,⟨Z1396,Z4190,Z1396,Z1396⟩,⟨(R u106 Z2181 106),(R (R Z5053 u12 12) u76 76),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2770,(R Z6164 u71 71),Z2770,Z2770⟩⟩,⟨⟨Z923,Z3582,(R Z7781 u64 64),Z923⟩,⟨(R u93 Z1497 93),Z4446,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5306,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u113 Z2933 113),Z6440,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u29 Z1057 29),Z3774,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4702,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z5557,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3050,Z6634,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3260,(R Z6954 u70 70),(R u1 Z200 1)⟩,⟨Z1316,(R (R Z4084 u12 12) u76 76),Z1316,Z1316⟩,⟨Z1937,(R (R Z4982 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2652,(R (R Z5960 u68 68) u71 71),Z2652,Z2652⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3418,(R Z7566 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1420,Z4239,Z1420,Z1420⟩,⟨Z2210,Z5114,Z2210,Z2210⟩,⟨Z2786,Z6228,Z2786,Z2786⟩⟩,⟨⟨Z955,Z3633,Z7844,Z955⟩,⟨(R u93 Z1531 93),Z4510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5364,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u106 Z2975 106),Z6526,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z1121 u24 24),Z3826,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u106 Z1755 106),(R (R Z4908 u12 12) u76 76),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2515 113),Z5616,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3077 u64 64),Z6676,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3082,Z6683,(R u1 Z6 1)⟩,⟨(R u88 Z1134 88),Z3842,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1765,(R (R Z4915 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z5648,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z257,Z3293,(R (R Z7000 u64 64) u70 70),Z257⟩,⟨Z1327,(R (R Z4097 u12 12) u76 76),Z1327,Z1327⟩,⟨Z1946,(R (R Z4989 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2662,(R Z5974 u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3427,(R Z7587 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1431,Z4254,Z1431,Z1431⟩,⟨Z2223,Z5142,Z2223,Z2223⟩,⟨Z2796,Z6252,Z2796,Z2796⟩⟩,⟨⟨Z967,Z3642,Z967,Z967⟩,⟨(R u93 Z1536 93),Z4533,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5376,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z2983,Z6534,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3098,(R Z6768 u68 68),(R u65 Z27 65)⟩,⟨(R u88 Z1181 88),Z3868,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1820,(R (R Z4933 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z5701,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3309,Z7246,Z406⟩,⟨Z1354,(R (R Z4115 u12 12) u76 76),Z1354,Z1354⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R Z5009 u12 12) u76 76),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨(R u49 Z2682 49),(R Z6010 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u80 Z807 80),Z3493,(R Z7706 u104 104),(R u80 Z807 80)⟩,⟨(R Z1463 u76 76),Z4322,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2250,Z5179,Z2250,Z2250⟩,⟨(R u103 Z2833 103),Z6366,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z993,Z3706,Z993,Z993⟩,⟨(R u93 Z1583 93),Z4598,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z5443,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3009,(R Z6568 u64 64),Z3009,Z3009⟩⟩⟩,⟨⟨⟨Z61,Z3158,(R (R Z6817 u64 64) u68 68),Z61⟩,⟨(R u88 Z1240 88),(R (R Z4050 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1836,(R (R Z4951 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z5752,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3327,Z7494,(R u106 Z492 106)⟩,⟨Z1381,Z4151,Z1381,Z1381⟩,⟨(R u106 Z2164 106),(R (R Z5042 u12 12) u76 76),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2749,(R Z6080 u70 70),Z2749,Z2749⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3536,(R (R Z7747 u64 64) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1486 93),Z4382,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2293 u76 76),Z5226,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u88 Z2875 88),Z6408,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z1024,Z3758,Z1024,Z1024⟩,⟨(R u88 Z1641 88),Z4676,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5505,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3037,(R Z6607 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3232 u64 64),(R (R Z6857 u68 68) u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R Z4071 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1894 u39 39),(R (R Z4969 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2639,Z5862,Z2639,Z2639⟩⟩,⟨⟨Z550,Z3373,(R Z7542 u104 104),Z550⟩,⟨Z1407,Z4206,Z1407,Z1407⟩,⟨(R u106 Z2186 106),Z5068,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2775,Z6182,Z2775,Z2775⟩⟩,⟨⟨Z929,Z3594,(R (R Z7807 u64 64) u104 104),Z929⟩,⟨(R u29 Z1502 29),Z4474,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z5340,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2953,Z6500,Z2953,Z2953⟩⟩,⟨⟨(R u93 Z1082 93),Z3797,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z5579,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3056,Z6648,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3086,Z6690,(R u1 Z14 1)⟩,⟨Z1160,Z3848,Z1160,Z1160⟩,⟨Z1789,(R (R Z4919 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z5658,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3297,(R (R Z7030 u64 64) u70 70),Z267⟩,⟨Z1335,(R (R Z4101 u12 12) u76 76),Z1335,Z1335⟩,⟨Z1967,(R (R Z4993 u12 12) u76 76),Z1967,Z1967⟩,⟨Z2669,(R Z5986 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R Z695 u16 16),Z3452,(R Z7608 u104 104),(R Z695 u16 16)⟩,⟨(R Z1439 u12 12),Z4270,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2230,Z5148,Z2230,Z2230⟩,⟨(R Z2813 u39 39),Z6272,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z972,Z3649,Z972,Z972⟩,⟨(R u29 Z1555 29),Z4547,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5384,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z2987,(R Z6540 u104 104),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3102,(R Z6795 u68 68),(R u65 Z34 65)⟩,⟨(R u88 Z1228 88),Z3876,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1824,(R (R Z4937 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2557 113),Z5711,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3314,Z7309,(R u1 Z420 1)⟩,⟨Z1358,(R (R Z4119 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2042,(R (R Z5015 u12 12) u76 76),Z2042,Z2042⟩,⟨(R u113 Z2714 113),(R Z6018 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z3500,Z7725,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1469 29),Z4346,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2267 u12 12),Z5183,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2843,Z6376,Z2843,Z2843⟩⟩,⟨⟨Z1003,Z3722,Z1003,Z1003⟩,⟨(R u93 Z1593 93),Z4606,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z5460,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3018,Z6574,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3183,(R (R Z6838 u64 64) u68 68),(R (R Z87 u68 68) u70 70)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R (R Z4056 u12 12) u76 76),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z1842,(R (R Z4955 u12 12) u76 76),Z1842,Z1842⟩,⟨(R u113 Z2604 113),Z5776,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3333,(R Z7514 u104 104),(R u106 Z504 106)⟩,⟨Z1385,Z4169,Z1385,Z1385⟩,⟨(R u106 Z2172 106),(R (R Z5046 u12 12) u76 76),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2757,(R (R Z6100 u64 64) u70 70),Z2757,Z2757⟩⟩,⟨⟨Z900,Z3566,Z7760,Z900⟩,⟨(R u93 Z1490 93),Z4418,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z5253,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u88 Z2884 88),Z6424,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u88 Z1033 88),Z3762,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u88 Z1647 88),Z4687,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u80 Z2477 80),Z5526,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3043,(R Z6616 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3237,(R (R Z6873 u64 64) u68 68),(R (R Z162 u8 8) u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z4077 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4975 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2645,Z5868,Z2645,Z2645⟩⟩,⟨⟨Z557,Z3384,Z7546,Z557⟩,⟨Z1411,Z4212,Z1411,Z1411⟩,⟨Z2192,Z5091,Z2192,Z2192⟩,⟨Z2779,Z6200,Z2779,Z2779⟩⟩,⟨⟨Z933,Z3615,(R (R Z7817 u64 64) u104 104),Z933⟩,⟨(R u29 Z1506 29),Z4491,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z5353,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2967 u42 42),Z6512,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨Z1101,Z3811,Z1101,Z1101⟩,⟨Z1735,Z4727,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z5593,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3066,Z6656,Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3090,(R Z6700 u64 64),(R u65 Z19 65)⟩,⟨Z1167,Z3854,Z1167,Z1167⟩,⟨Z1799,(R (R Z4923 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z5669,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z271 u8 8),Z3301,(R (R Z7127 u64 64) u71 71),(R Z271 u8 8)⟩,⟨Z1345,(R (R Z4105 u12 12) u76 76),Z1345,Z1345⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z4999 u12 12) u76 76),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2674,(R Z5992 u68 68),Z2674,Z2674⟩⟩,⟨⟨Z724,Z3460,(R Z7622 u64 64),Z724⟩,⟨Z1446,Z4290,Z1446,Z1446⟩,⟨Z2237,Z5155,Z2237,Z2237⟩,⟨(R u103 Z2819 103),Z6284,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z983,Z3660,Z983,Z983⟩,⟨(R u29 Z1565 29),Z4567,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2365 109),Z5389,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u106 Z2991 106),Z6550,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 (R u29 Z3115 29) 45),(R Z6801 u68 68),(R u1 Z38 1)⟩,⟨(R u88 Z1232 88),Z3880,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1828,(R (R Z4941 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z5719,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z455,Z3318,(R Z7331 u64 64),Z455⟩,⟨Z1368,Z4124,Z1368,Z1368⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5019 u12 12) u76 76),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2734,(R (R Z6026 u64 64) u68 68),Z2734,Z2734⟩⟩,⟨⟨Z830,Z3506,(R Z7731 u64 64),Z830⟩,⟨(R u29 Z1473 29),Z4354,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2271 106),Z5187,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6384,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z1011 u24 24),Z3729,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1606,Z4614,Z1606,Z1606⟩,⟨(R u109 Z2424 109),Z5476,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3028,Z6584,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3200,(R Z6842 u68 68),(R u1 Z91 1)⟩,⟨(R u88 Z1249 88),(R (R Z4061 u12 12) u76 76),(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1858,(R (R Z4961 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z5787,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z524,Z3341,(R Z7521 u64 64),Z524⟩,⟨Z1393,Z4184,Z1393,Z1393⟩,⟨(R u106 Z2178 106),(R (R Z5050 u12 12) u76 76),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2764,(R Z6136 u71 71),Z2764,Z2764⟩⟩,⟨⟨Z908,Z3578,(R Z7769 u104 104),Z908⟩,⟨(R u93 Z1494 93),Z4427,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2307 45),Z5298,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u29 Z1050 29),Z3767,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z4694,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2492 49),Z5541,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3047,(R (R Z6627 u64 64) u104 104),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3247,(R (R Z6882 u64 64) u68 68),(R (R Z166 u8 8) u12 12)⟩,⟨Z1310,(R (R Z4081 u12 12) u76 76),Z1310,Z1310⟩,⟨Z1928,(R (R Z4979 u12 12) u76 76),Z1928,Z1928⟩,⟨Z2649,(R (R Z5954 u68 68) u70 70),Z2649,Z2649⟩⟩,⟨⟨(R Z561 u76 76),Z3412,(R Z7560 u64 64),(R Z561 u76 76)⟩,⟨Z1415,Z4230,Z1415,Z1415⟩,⟨Z2199,Z5099,Z2199,Z2199⟩,⟨Z2783,Z6216,Z2783,Z2783⟩⟩,⟨⟨Z943,Z3619,(R Z7831 u64 64),Z943⟩,⟨(R u29 Z1510 29),Z4499,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z5359,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z2971 u42 42),Z6520,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z1117 u24 24),Z3821,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1751,(R (R Z4905 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u113 Z2512 113),Z5611,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3073 u64 64),(R Z6670 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3094,(R (R Z6726 u68 68) u70 70),(R u65 Z23 65)⟩,⟨(R Z1173 u24 24),Z3860,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z1810 103),(R (R Z4927 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2549 113),Z5694,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3305,(R (R Z7157 u64 64) u71 71),(R Z321 u8 8)⟩,⟨Z1349,(R (R Z4111 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u103 Z2020 103),(R (R Z5003 u12 12) u76 76),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2678,(R Z6002 u68 68),Z2678,Z2678⟩⟩,⟨⟨(R u80 Z756 80),Z3467,(R Z7631 u64 64),(R u80 Z756 80)⟩,⟨Z1457,Z4306,Z1457,Z1457⟩,⟨Z2241,Z5162,Z2241,Z2241⟩,⟨(R u103 Z2827 103),Z6352,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z988,Z3672,Z988,Z988⟩,⟨(R u29 Z1569 29),Z4582,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z5412,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3002,Z6560,Z3002,Z3002⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u93 Z3141 93) 109),(R (R Z6810 u68 68) u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1236 88),Z3884,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1832,(R (R Z4947 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z5742,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3323,(R Z7382 u64 64),(R (R Z481 u12 12) u42 42)⟩,⟨Z1375,Z4134,Z1375,Z1375⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z5025 u12 12) u76 76),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2745,(R Z6058 u70 70),Z2745,Z2745⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3527,(R Z7740 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1477 29),Z4363,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2279 106),Z5217,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2868,Z6396,Z2868,Z2868⟩⟩,⟨⟨Z1017,Z3737,Z1017,Z1017⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4619,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z5500,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3032,(R Z6598 u64 64),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3207,(R Z6849 u68 68),(R u1 Z101 1)⟩,⟨(R u29 Z1261 29),(R (R Z4066 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z4965 u12 12) u76 76),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2626,Z5807,Z2626,Z2626⟩⟩,⟨⟨Z531,Z3355,(R Z7538 u64 64),Z531⟩,⟨Z1401,Z4194,Z1401,Z1401⟩,⟨(R u106 Z2182 106),(R (R Z5054 u12 12) u76 76),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2771,(R (R Z6168 u64 64) u71 71),Z2771,Z2771⟩⟩,⟨⟨Z924,Z3585,Z7789,Z924⟩,⟨(R u93 Z1498 93),Z4455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z5316,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u113 Z2934 113),Z6444,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1065,Z3787,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4707,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z5558,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3051,Z6636,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3261,(R (R Z6958 u64 64) u70 70),(R u1 Z207 1)⟩,⟨Z1317,(R (R Z4085 u12 12) u76 76),Z1317,Z1317⟩,⟨Z1939,(R (R Z4985 u12 12) u76 76),Z1939,Z1939⟩,⟨Z2653,(R Z5962 u68 68),Z2653,Z2653⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3420,Z7579,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1422,Z4243,Z1422,Z1422⟩,⟨Z2211,Z5127,Z2211,Z2211⟩,⟨Z2787,(R Z6232 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z957,Z3635,Z7846,Z957⟩,⟨(R u93 Z1532 93),Z4514,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z5368,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2976,Z6528,Z2976,Z2976⟩⟩,⟨⟨(R u88 Z1122 88),Z3827,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u106 Z1756 106),(R (R Z4909 u12 12) u76 76),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2516 113),Z5620,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3078 u64 64),Z6678,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42998 ok42998)
