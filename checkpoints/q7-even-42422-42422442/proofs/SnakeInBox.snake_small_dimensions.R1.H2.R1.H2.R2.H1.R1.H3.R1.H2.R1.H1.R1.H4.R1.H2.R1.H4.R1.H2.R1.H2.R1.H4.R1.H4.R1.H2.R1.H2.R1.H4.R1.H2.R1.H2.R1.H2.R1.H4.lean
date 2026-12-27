import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s12118 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 66528037642313) (lf 116561319559252) (lf 8855401035659521736776)) (node (lf 2751782949) (lf 134706416615636) (lf 116556286296080) (lf 2751782949)) (node (lf 581699) (lf 3359023) (lf 1144031961552699422) (lf 581699)) (node (lf 1108007568553951430) (lf 131954482479120) (lf 1080958476622889004) (lf 1108007568553951430))) (node (node (lf 108862792384647) (lf 16175177957) (lf 139646433230915) (lf 9371909876321398472788)) (node (lf 11068532865973856059404) (lf 1711436585663037500) (lf 95660598951966) (lf 11068532865973856059404)) (node (lf 598085) (lf 3293515) (lf 1080959575597105192) (lf 598085)) (node (lf 8389402717) (lf 139646432993310) (lf 900815589428756526) (lf 8389402717))) (node (node (lf 25840603750411) (lf 17114734831) (lf 116553870016528) (lf 9372026971011221946454)) (node (lf 130853629149350) (lf 140204243271902) (lf 900815587817930782) (lf 130853629149350)) (node (lf 122059750949006) (lf 3285391) (lf 7895990184446622285868) (lf 122059750949006)) (node (lf 17114587351) (lf 900827139535339566) (lf 1080973869248479284) (lf 17114587351))) (node (node (lf 1351843) (lf 13651122103080490516530) (lf 117653515960336) (lf 127552879132686)) (node (lf 417835) (lf 3277077) (lf 8053506078) (lf 417835)) (node (lf 1744981) (lf 3539325) (lf 9371846803936382615596) (lf 1744981)) (node (lf 15638241445) (lf 13087211574) (lf 139646433230900) (lf 15638241445)))) (node (node (node (lf 1204359) (lf 131957033582820) (lf 1135023662652096579) (lf 1135017065582428232)) (node (lf 1400875) (lf 69827109511223) (lf 117655797940240) (lf 1400875)) (node (lf 1630403) (lf 3391797) (lf 139646433230878) (lf 1630403)) (node (lf 8120885321) (lf 107214061027358) (lf 954858784151732270) (lf 8120885321))) (node (node (lf 11476787339) (lf 16175177901) (lf 139651063988344) (lf 1080980466855444564)) (node (lf 130303739076749) (lf 16980541676) (lf 131948911853598) (lf 130303739076749)) (node (lf 127557309112518) (lf 3490139) (lf 6442893352) (lf 127557309112518)) (node (lf 1024093) (lf 10939531304) (lf 9371909855430677545006) (lf 1024093))) (node (node (lf 5435957263) (lf 17114718439) (lf 8053391376) (lf 131949449314400)) (node (lf 3691421747) (lf 3227907) (lf 1135002771930857502) (lf 3691421747)) (node (lf 1712209) (lf 3391859) (lf 963864884029063212) (lf 1712209)) (node (lf 1892581) (lf 1080971124630487086) (lf 116554675683380) (lf 1892581))) (node (node (lf 1351717) (lf 16577880243) (lf 139646432870416) (lf 1343524)) (node (lf 499765) (lf 3440925) (lf 1135017065582231582) (lf 499765)) (node (lf 120960574963908) (lf 3441023) (lf 954857687056285740) (lf 120960574963908)) (node (lf 15369543845) (lf 109957605818435) (lf 138546787582004) (lf 15369543845)))) (node (node (node (lf 1335435) (lf 7449976939) (lf 117655797940291) (lf 9372026963314640552008)) (node (lf 7181033515) (lf 69826975031351) (lf 8053850128) (lf 7181033515)) (node (lf 15369674949) (lf 3424567) (lf 138546787581982) (lf 15369674949)) (node (lf 761939) (lf 117653516083230) (lf 1135002771930906670) (lf 761939))) (node (node (lf 3020038157) (lf 16980484269) (lf 116553869934608) (lf 1144030862041350228)) (node (lf 129753983254668) (lf 1720444884563640382) (lf 94561490010142) (lf 129753983254668)) (node (lf 120960239304844) (lf 3408225) (lf 1080981565829988392) (lf 120960239304844)) (node (lf 1826911) (lf 954857684640038947) (lf 1144009971320225838) (lf 1826911))) (node (node (lf 696373) (lf 62129856946257) (lf 963864884028997648) (lf 139646433427552)) (node (lf 7852171315) (lf 3416479) (lf 117653515960350) (lf 7852171315)) (node (lf 62128917192721) (lf 3449251) (lf 1144008871808237612) (lf 62128917192721)) (node (lf 1892547) (lf 6442999860) (lf 117654187327540) (lf 1892547))) (node (node (lf 125355399856260) (lf 68727597867093) (lf 8053506064) (lf 127554489745446)) (node (lf 1024061) (lf 3359007) (lf 1080980466318344222) (lf 1024061)) (node (lf 7986667603) (lf 13086474256) (lf 8855401020266358947884) (lf 7986667603)) (node (lf 15638257831) (lf 109964249989192) (lf 1135024762163740726) (lf 15638257831)))) (node (node (node (lf 13221798021) (lf 68727060930605) (lf 1144031966183538774) (lf 963886874932985940)) (node (lf 1417261) (lf 135805928259798) (lf 1135039055815114768) (lf 1417261)) (node (lf 14430036103) (lf 3506491) (lf 900815587817930792) (lf 14430036103)) (node (lf 1827027) (lf 131954482479134) (lf 1080959575597170734) (lf 1827027))) (node (node (lf 94567463469188) (lf 69826438324271) (lf 8053309456) (lf 1135024762163822678)) (node (lf 61026049777679) (lf 140204243271902) (lf 94564442800158) (lf 61026049777679)) (node (lf 16040845521) (lf 3228003) (lf 139646433230888) (lf 16040845521)) (node (lf 8523604055) (lf 1080971124496269356) (lf 6442893364) (lf 8523604055))) (node (node (lf 156136825651212) (lf 132507124990184) (lf 963865983540641808) (lf 1144052852273938552)) (node (lf 7986405415) (lf 3383707) (lf 138546787024926) (lf 7986405415)) (node (lf 14430150867) (lf 3416479) (lf 7896107278036934131756) (lf 14430150867)) (node (lf 7852630117) (lf 117660831105078) (lf 1144031961552699444) (lf 7852630117))) (node (node (lf 95668720124038) (lf 68727329169461) (lf 1144024264971190288) (lf 1998964)) (node (lf 4228243487) (lf 3457321) (lf 117654187327518) (lf 4228243487)) (node (lf 122060220809414) (lf 116553870237712) (lf 1080958476085887020) (lf 122060220809414)) (node (lf 16577781927) (lf 1144024269602144328) (lf 139646433230902) (lf 16577781927))))) (node (node (node (node (lf 1106053) (lf 66528037642281) (lf 1080980466318344259) (lf 963880279473832008)) (node (lf 7046766631) (lf 2023543) (lf 1135023662652096528) (lf 7046766631)) (node (lf 614467) (lf 3408175) (lf 131948912312350) (lf 614467)) (node (lf 6510272597) (lf 8053612560) (lf 9298239971626505338924) (lf 6510272597))) (node (node (lf 4899282961) (lf 132507057823917) (lf 138546787582019) (lf 116556286394452)) (node (lf 11068532865973856010252) (lf 1711436585662906428) (lf 109955994943518) (lf 11068532865973856010252)) (node (lf 1044949476249747652) (lf 3342667) (lf 95665565057064) (lf 1044949476249747652)) (node (lf 794717) (lf 139651063988254) (lf 954858786567913518) (lf 794717))) (node (node (lf 1215997189231337482) (lf 140203907735727) (lf 117653515862032) (lf 1135024762164019286)) (node (lf 130853629149326) (lf 3162371) (lf 963865983540641822) (lf 130853629149326)) (node (lf 130855843971214) (lf 3408241) (lf 783720899605282860) (lf 130855843971214)) (node (lf 2089183) (lf 963865983540641827) (lf 109959216431156) (lf 2089183))) (node (node (lf 1368227) (lf 16577896691) (lf 6442876944) (lf 1163278)) (node (lf 1414164371881738282) (lf 3211543) (lf 963880277192015902) (lf 1414164371881738282)) (node (lf 696389) (lf 3359103) (lf 7896161321232462676012) (lf 696389)) (node (lf 16443613413) (lf 139651063988278) (lf 131949449314356) (lf 16443613413)))) (node (node (node (lf 1335431) (lf 128108541542600) (lf 1135023667417153620) (lf 1144024264971386952)) (node (lf 3154485291) (lf 66528440148023) (lf 1135024762163740688) (lf 3154485291)) (node (lf 1728707) (lf 3424565) (lf 131949449314334) (lf 1728707)) (node (lf 6510256201) (lf 109955995164702) (lf 963865983540690990) (lf 6510256201))) (node (node (lf 93468018966667) (lf 16980484325) (lf 1144052852273938499) (lf 9298239993616737894484)) (node (lf 95119165653132) (lf 16980541660) (lf 8053391390) (lf 95119165653132)) (node (lf 1486246156182241290) (lf 3539291) (lf 1080973869248479272) (lf 1486246156182241290)) (node (lf 1810645) (lf 6442999848) (lf 1080959575597514798) (lf 1810645))) (node (node (lf 5435957261) (lf 17114718383) (lf 139646432772112) (lf 1135039055815114848)) (node (lf 7717953587) (lf 3260675) (lf 1144009971319816222) (lf 7717953587)) (node (lf 62128917192777) (lf 3252619) (lf 94564442865708) (lf 62128917192777)) (node (lf 1925349) (lf 1135014320159031342) (lf 1080980466318344244) (lf 1925349))) (node (node (lf 29140078370853) (lf 16309182643) (lf 117653515976720) (lf 127554355527716)) (node (lf 8389107765) (lf 3473693) (lf 1144024264971190302) (lf 8389107765)) (node (lf 134155184283858) (lf 3473791) (lf 9298113870836938735660) (lf 134155184283858)) (node (lf 1892455) (lf 109964249792584) (lf 139646433427508) (lf 1892455)))) (node (node (node (lf 1597579) (lf 16040960235) (lf 117660831383638) (lf 1135017065582624840)) (node (lf 11745468587) (lf 140204310421719) (lf 138546787385360) (lf 11745468587)) (node (lf 14430052551) (lf 3473719) (lf 139646433427486) (lf 14430052551)) (node (lf 1558297154291384394) (lf 10939531294) (lf 1144009971319865390) (lf 1558297154291384394))) (node (node (lf 1206988890464952330) (lf 1957999) (lf 117653515780112) (lf 9372081013107238862932)) (node (lf 1433647) (lf 1720444884563509310) (lf 900814488306286622) (lf 1433647)) (node (lf 129756332327052) (lf 3473761) (lf 131948912312360) (lf 129756332327052)) (node (lf 6510338135) (lf 94568939520044) (lf 9372026949020989390894) (lf 6510338135))) (node (node (lf 18522734644) (lf 1657386792662171752) (lf 94566053412880) (lf 1144052852273938528)) (node (lf 11363716799950764785700) (lf 3449251) (lf 6442876958) (lf 11363716799950764785700)) (node (lf 1712329) (lf 3187075) (lf 954857684640120876) (lf 1712329)) (node (lf 1925315) (lf 13087014964) (lf 1080981565829988404) (lf 1925315))) (node (node (lf 1026915284114751620) (lf 68727597867061) (lf 954873077803057168) (lf 1704016)) (node (lf 4228309039) (lf 3408159) (lf 116556286296094) (lf 4228309039)) (node (lf 974935) (lf 13086556176) (lf 963864886311043116) (lf 974935)) (node (lf 16577847527) (lf 1135017065582231619) (lf 131948912312374) (lf 16577847527)))) (node (node (node (lf 11208351879) (lf 13429734148749317144620) (lf 8053850179) (lf 8855401042256591503444)) (node (lf 11068316684945203691532) (lf 8121147509) (lf 138546787581968) (lf 11068316684945203691532)) (node (lf 5436416071) (lf 3522875) (lf 954858784151683112) (lf 5436416071)) (node (lf 14899970258) (lf 8053612574) (lf 95665565122606) (lf 14899970258))) (node (node (lf 1171471) (lf 69826438291503) (lf 138546786844688) (lf 1144031961552781398)) (node (lf 11142328850567594852390) (lf 17114775790) (lf 1135001672419213342) (lf 11142328850567594852390)) (node (lf 16040730767) (lf 3309923) (lf 131949449314344) (lf 16040730767)) (node (lf 6376054815) (lf 107213927415852) (lf 139646432886836) (lf 6376054815))) (node (node (lf 1288081174635470862) (lf 1085498367919587536) (lf 95663954444304) (lf 135249326424076)) (node (lf 11437512784544503578662) (lf 3178765) (lf 139646432870430) (lf 11437512784544503578662)) (node (lf 16309199059) (lf 3441021) (lf 8855337969871575646252) (lf 16309199059)) (node (lf 15906709733) (lf 6442893347) (lf 131948912312372) (lf 15906709733))) (node (node (lf 126455515504802) (lf 139104664576213) (lf 963886874261880848) (lf 108864805060676)) (node (lf 8523341871) (lf 3375405) (lf 1080981565829988382) (lf 8523341871)) (node (lf 135254830145746) (lf 10939531280) (lf 94566053838892) (lf 135254830145746)) (node (lf 15503777959) (lf 963886874261880899) (lf 8855392028460266979400) (lf 15503777959))))) (node (node (node (node (lf 1204357) (lf 62129453998121) (lf 116556286296131) (lf 9298122893429356281928)) (node (lf 7046766629) (lf 69827109511283) (lf 1144030862041055248) (lf 7046766629)) (node (lf 680003) (lf 3457327) (lf 8053850142) (lf 680003)) (node (lf 6510272585) (lf 13087211536) (lf 9372080991117006307372) (lf 6510272585))) (node (node (lf 1006739467) (lf 16980517101) (lf 138551552344184) (lf 1135023662652194900)) (node (lf 95119232770189) (lf 1711436585126035516) (lf 117653515862046) (lf 95119232770189)) (node (lf 114362699792580) (lf 3359067) (lf 1135002771930857512) (lf 114362699792580)) (node (lf 8389369941) (lf 107213926793256) (lf 963865985822670894) (lf 8389369941))) (node (node (lf 95667109314694) (lf 16175194287) (lf 6442778640) (lf 1144031961552978006)) (node (lf 130853629116558) (lf 3195139) (lf 95663954444318) (lf 130853629116558)) (node (lf 130856783577230) (lf 3457393) (lf 9371729710346070769708) (lf 130856783577230)) (node (lf 1585320401457348688) (lf 95663954444323) (lf 1144024264971190324) (lf 1585320401457348688))) (node (node (lf 1400995) (lf 16443662547) (lf 8053489680) (lf 91270471270436)) (node (lf 1458346) (lf 3375389) (lf 1080973869248479262) (lf 1458346)) (node (lf 958549) (lf 3383707) (lf 954857685445673004) (lf 958549)) (node (lf 15906676901) (lf 954873085252239432) (lf 1135039055815114804) (lf 15906676901)))) (node (node (node (lf 1597575) (lf 131957033582792) (lf 1144030862041055299) (lf 1080973869785677896)) (node (lf 7181017131) (lf 69826975260759) (lf 1144031961552699408) (lf 7181017131)) (node (lf 14295834821) (lf 3359031) (lf 1135039055815114782) (lf 14295834821)) (node (lf 8120967253) (lf 109964249595934) (lf 95663954493486) (lf 8120967253))) (node (node (lf 1155085) (lf 139104127590573) (lf 1144052856904466556) (lf 9372026969911710318676)) (node (lf 129753983303844) (lf 16980476124) (lf 138546786926622) (lf 129753983303844)) (node (lf 14832771213) (lf 3318163) (lf 116554675683368) (lf 14832771213)) (node (lf 16980353237) (lf 13087014952) (lf 95665565466670) (lf 16980353237))) (node (node (lf 1225023080250851340) (lf 9372026984762366017710) (lf 900814488306286608) (lf 1144046255204073568)) (node (lf 133052920774802) (lf 3293443) (lf 109955995041822) (lf 133052920774802)) (node (lf 53331750363153) (lf 3408249) (lf 94566053478444) (lf 53331750363153)) (node (lf 1990885) (lf 1144021519413788718) (lf 116556286296116) (lf 1990885))) (node (node (lf 94569074278532) (lf 2007157) (lf 6442893328) (lf 127554489745446)) (node (lf 499757) (lf 3490077) (lf 963886874261880862) (lf 499757)) (node (lf 134154714497220) (lf 3506559) (lf 9371900847131911159852) (lf 134154714497220)) (node (lf 16040927463) (lf 1080973874818842696) (lf 116554675683382) (lf 16040927463)))) (node (node (node (lf 7158066364012550996100) (lf 130857723322538) (lf 1135024762163740739) (lf 1144024264971583560)) (node (lf 11611234443) (lf 140204310323415) (lf 139646433230864) (lf 11611234443)) (node (lf 15503794375) (lf 3359035) (lf 1144052852273938462) (lf 15503794375)) (node (lf 1827037) (lf 6442999838) (lf 963865983540707374) (lf 1827037))) (node (node (lf 11610988683) (lf 69826572574827) (lf 6442696720) (lf 1080981565830070358)) (node (lf 61026049810471) (lf 1720444884026638398) (lf 954857684640038942) (lf 61026049810471)) (node (lf 129757137731724) (lf 3490145) (lf 8053850152) (lf 129757137731724)) (node (lf 8523620447) (lf 94564442988588) (lf 1144009971320422446) (lf 8523620447))) (node (node (lf 5838921759) (lf 1657386792527921232) (lf 1135001672419213328) (lf 1135039055815180400)) (node (lf 3691405351) (lf 3482023) (lf 131948911951902) (lf 3691405351)) (node (lf 1974481) (lf 3375485) (lf 94564442882092) (lf 1974481)) (node (lf 1990851) (lf 138546787147828) (lf 117655797940276) (lf 1990851))) (node (node (lf 1368103) (lf 66528306044981) (lf 109959216431120) (lf 1900648)) (node (lf 4228309023) (lf 3490079) (lf 1135023662652096542) (lf 4228309023)) (node (lf 7986667603) (lf 107214061027344) (lf 9298122878036193493036) (lf 7986667603)) (node (lf 16040911047) (lf 1135017070347386952) (lf 8053850166) (lf 16040911047)))) (node (node (node (lf 13355835527) (lf 132507057873069) (lf 138546787385379) (lf 963886876543598676)) (node (lf 11068532865973856059428) (lf 1693419988264583272) (lf 139646433427472) (lf 11068532865973856059428)) (node (lf 598087) (lf 3350935) (lf 963865983540641832) (lf 598087)) (node (lf 1810525) (lf 138546787147806) (lf 1135002771930923054) (lf 1810525))) (node (node (lf 17043571204107) (lf 16175194347) (lf 139646432690192) (lf 1080981566367072342)) (node (lf 11142328850567594852366) (lf 17114775774) (lf 95661001654302) (lf 11142328850567594852366)) (node (lf 16040648847) (lf 3342691) (lf 139646433427496) (lf 16040648847)) (node (lf 8523603999) (lf 1135014320024813612) (lf 954873077803057204) (lf 8523603999))) (node (node (lf 352291) (lf 132507124990160) (lf 95665565057040) (lf 1146892)) (node (lf 516157) (lf 3244303) (lf 117653515976734) (lf 516157)) (node (lf 16309215443) (lf 3473789) (lf 900814491527741484) (lf 16309215443)) (node (lf 16443580645) (lf 6442999862) (lf 8053850164) (lf 16443580645))) (node (node (lf 126455045701766) (lf 139104664461525) (lf 116554675683344) (lf 114362363281476)) (node (lf 8523341855) (lf 3391789) (lf 117655797940254) (lf 8523341855)) (node (lf 135254360342726) (lf 6442999824) (lf 1135001672419639340) (lf 135254360342726)) (node (lf 66527500754985) (lf 963886881576763476) (lf 9371900862525073948744) (lf 66527500754985))))) (node (node (node (node (lf 1597573) (lf 66527500509225) (lf 116561319755860) (lf 9371909869724328706120)) (node (lf 1333122667058085924) (lf 69827109511255) (lf 1080981565829988368) (lf 1333122667058085924)) (node (lf 1614019) (lf 3506479) (lf 138546787385374) (lf 1614019)) (node (lf 8120967255) (lf 138551552344080) (lf 900815587817979950) (lf 8120967255))) (node (node (lf 9597722763) (lf 139104396091565) (lf 139646433427523) (lf 1144030862041153620)) (node (lf 130303739125925) (lf 14020088509751603462204) (lf 6442778654) (lf 130303739125925)) (node (lf 127556839325892) (lf 3391835) (lf 6442876968) (lf 127556839325892)) (node (lf 761941) (lf 6442778659) (lf 9298122879135705120814) (lf 761941))) (node (node (lf 1140973581) (lf 17114718443) (lf 131948911853584) (lf 9372081014206750490710)) (node (lf 1466419) (lf 3219847) (lf 95665565057054) (lf 1466419)) (node (lf 130856783495310) (lf 3482023) (lf 954857684640104492) (lf 130856783495310)) (node (lf 106994141370981130044981282) (lf 95663954616366) (lf 963886874261880884) (lf 106994141370981130044981282))) (node (node (lf 1466531) (lf 16443662515) (lf 138546787024912) (lf 127554355527716)) (node (lf 4094074925) (lf 3391773) (lf 109959216431134) (lf 4094074925)) (node (lf 1098999269653364932) (lf 3408255) (lf 8855392013067104190508) (lf 1098999269653364932)) (node (lf 16443547813) (lf 963880284506996808) (lf 1144046255204073524) (lf 16443547813)))) (node (node (node (lf 1204363) (lf 131957033566408) (lf 117654187327555) (lf 9298239987019668127816)) (node (lf 3154468875) (lf 69826975162455) (lf 131948912312336) (lf 3154468875)) (node (lf 125908377215173) (lf 3408183) (lf 1144046255204073502) (lf 125908377215173)) (node (lf 8120967241) (lf 116553870237726) (lf 95665565106222) (lf 8120967241))) (node (node (lf 1140957195) (lf 15906676909) (lf 109955994861584) (lf 1135023662652391508)) (node (lf 129753983303820) (lf 139104597410012) (lf 139646432772126) (lf 129753983303820)) (node (lf 129757137731780) (lf 3375457) (lf 117654187327528) (lf 129757137731780)) (node (lf 2072797) (lf 878297596391964716) (lf 1135002771931267118) (lf 2072797))) (node (node (lf 14161436819) (lf 1974385) (lf 954857684640038928) (lf 138546787582048)) (node (lf 3557187621) (lf 3326211) (lf 116553870114846) (lf 3557187621)) (node (lf 62127843385361) (lf 3424633) (lf 1135001672419278892) (lf 62127843385361)) (node (lf 1876163) (lf 10939531316) (lf 1144030862041055284) (lf 1876163))) (node (node (lf 125355869642914) (lf 66528306159669) (lf 131948911968272) (lf 1359910)) (node (lf 8389107757) (lf 3522845) (lf 116554675683358) (lf 8389107757)) (node (lf 134155184283844) (lf 3539327) (lf 963864884700430380) (lf 134155184283844)) (node (lf 16577798375) (lf 109959216431171) (lf 117654187327542) (lf 16577798375)))) (node (node (node (lf 11074117765) (lf 1941613) (lf 1144031961552699459) (lf 9372081006510169096264)) (node (lf 15772000427) (lf 139654554599654) (lf 131949449314320) (lf 15772000427)) (node (lf 15503909063) (lf 3391803) (lf 94564442800168) (lf 15503909063)) (node (lf 1810643) (lf 13087014942) (lf 95663954509870) (lf 1810643))) (node (node (lf 11610988677) (lf 69826572574767) (lf 131948911771664) (lf 117655798022230)) (node (lf 61026049810447) (lf 14093884494345342271550) (lf 963864884028997662) (lf 61026049810447)) (node (lf 129757137633420) (lf 3514795) (lf 138546787385384) (lf 129757137633420)) (node (lf 6510338079) (lf 107213927219244) (lf 117653515976756) (lf 6510338079))) (node (node (lf 18656968758) (lf 132507192107241) (lf 95661001654288) (lf 1144046255204139120)) (node (lf 7986405427) (lf 3514795) (lf 8053489694) (lf 7986405427)) (node (lf 16174948553) (lf 3391869) (lf 94566053494828) (lf 16174948553)) (node (lf 8929278100447367282850) (lf 117653516083254) (lf 1135024762163740724) (lf 8929278100447367282850))) (node (node (lf 30239724216359) (lf 68727329300533) (lf 1135017065582231568) (lf 1949806)) (node (lf 8523341879) (lf 3522847) (lf 1144030862041055262) (lf 8523341879)) (node (lf 1108007568553951430) (lf 109964249595920) (lf 9371909854331165917228) (lf 1108007568553951430)) (node (lf 16040911015) (lf 1144024264971190339) (lf 138546787385398) (lf 16040911015)))) (node (node (node (lf 13356032135) (lf 16980484331) (lf 138546787385411) (lf 9298122900026426048596)) (node (lf 11068532857727317475340) (lf 2072701) (lf 1144052852273938448) (lf 11068532857727317475340)) (node (lf 5436416069) (lf 3547567) (lf 95663954444328) (lf 5436416069)) (node (lf 6510321749) (lf 138551552344094) (lf 1144009971319881774) (lf 6510321749))) (node (node (lf 25840603766799) (lf 16175194343) (lf 3624206352) (lf 9298239994716249522262)) (node (lf 96218677297294) (lf 17114710238) (lf 95661135872030) (lf 96218677297294)) (node (lf 130856783577286) (lf 3244397) (lf 783720896652492844) (lf 130856783577286)) (node (lf 1827031) (lf 1144021519279570988) (lf 109957605818420) (lf 1827031))) (node (node (lf 417827) (lf 132506990739664) (lf 116553870114832) (lf 91268994875406)) (node (lf 499755) (lf 3408145) (lf 6442893342) (lf 499755)) (node (lf 14430134419) (lf 3506557) (lf 9298059827641410191404) (lf 14430134419)) (node (lf 15638241477) (lf 8053612598) (lf 138546787385396) (lf 15638241477))) (node (node (lf 1035923583015338118) (lf 138554908754148) (lf 1080980466318344208) (lf 127557308317776)) (node (lf 565315) (lf 3457325) (lf 1135024762163740702) (lf 565315)) (node (lf 135254830145734) (lf 13087014928) (lf 1144008871808598060) (lf 135254830145734)) (node (lf 66528037642341) (lf 116554675683395) (lf 963880277863219272) (lf 66528037642341))))))
set_option maxRecDepth 524288 in
private def p12118 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8dc38583630d8d1c961708178803f1b3400f817c89df13e433084ee8e2b1c542fb4307846e0c1a023c65d008e198a05ac0b505611c8e1418233056d1c8601f86628e3f044c092471d842e1aba38dc5ad0a0a1bfc31b471984821afa112c2250d5d1c5e11480ac8e2b14dc03b85ae8e27147c01f84a68e23044c0a14243832e04da030c0930486018403e81f9041d1aa636386a90dcd1c2e0de870a8ddf1bbc2d540e18df2155205ac0e1016a036a387c0f900b51bfe01f80f90dfd0d5e1ab83148dbb043436e4215842a075a377c03f0a050ede37c857887670ecc1db81d6818303bc0d486ef0df101f6060870f0185006e00d807c8e1f006c1a5470d820e0424091470b807e016a384c5ad007e141214cc1cd03920a62370c1ab0dc11c1e0ad81668e0b054c099470384da1bca380c02d03c91bfe0dd805a8dfb054c35946fb82ae1b8237cc1a90d9d1bce086816c8d131a240d483570d9d1b660d482a4847b08f411f81d6866f03dc19b46bb81f61aea35ec1af0db104ae081812a8597040c16542b3837a0aca0dcc0f70371079607886f280e30784038401783ca005a196c6bd01350ace07e82b2837306e419641a7834e1b3a000c02500011bde0db81c505fe0cbc11986830d4e00ec02d46f58d560aca379c1a900b11bc602c86ef85de0d8415246ed84621aba054c2d900b5018612182ba802f005c05480608cc306ac192465f8cc2020c32f46eb8782092c1fc46b7801a1ada1a0c34105491ba60a981408dcf06f402d4053835203c415240018002014a1a3c1bd068d1b960c5818d08e91b8e085810902f11b86086812e8dbf06d40d182cc8dbb05640b446db820e04ba36cc225026d1b5e0d186ce844703dc11146a18346037e36780a38d42071204fc0a301be027a0a3c2ed0d0603f4363805b046600ec0a346d582b21b4e0df811302f11b460aa81448d9f03b4018805886bb089409742a184860afa04ec27301de0864150835b06ba0c2c131809c80eb08cc03a80c08d9b07e403146cb803601e2364c2370d8f03f40de82b48d8b080c33a46c383820afa360c28901920c4415946a980761aa2183c30701791afe0e182be80df0794037430785ea0c1a04ec06b013a1af607080d28653032406941e780de079c0f282ae844706d419440a18116028203dc07b06410876111821d03ad1a060dc86808d7708dc15a432b837a0caa35cc07501b51a1e0fb8062866f0a241598337053919b6040866c8d030a1c15944c181560794038436f840609521b2c0f10352085c152435982b205e21a9c07701b50d46101829c869303ec07e84c0868f03f4159836300b509961328280867b0d9c3428698834b069413882a2867709c418a43398d2e0a8a19bc2d306d10cd6167836c865b0a44159432b81ee0ca614482b283e307c403142db83ce01ba066c3030179000e00180708067033416d8032864f079c038432582b20dba0f4c1e900e10b76244849103061202161c131032b065409f404380860b741614323804a0b12170c199028100061708000863f03b434042f7863e0bda177c31f05dd0b3e19b82ce863b0cdc19a4073863a01ca165c32d059501ee196807a85f30d1c17c430b86a20c2a130c35904c10b361ac82cc85930d64164431786ca0c5a186c365061903361a980cc84c30d2413041c7867a071a190c33b038d0c6619c81c683270cac0c94317864a064a167c32903250b36193819282570c8c09542cb864204aa071c31901c50b2618b80e280030b2c00042c385920002066c2c3000101ee166800080e70b3c000406380c601ea030c06100e501c6030807080df0184037407980c601e2033c06701990c56078868680ff070c18a401f803e01fa348c1af0d21096e122825a8d5b06fc0a2407d80c607e403e431584960b020b5c1ab02d50bfe0da86ac84370d9418a80e282df018c17f416d82da065c0b742118422086a351c1df04110dbe0df819a8697018c03e417f85ce0bca0bec17d033205fa18dc15902f50b761a582dc82ef06fc089817685ff007c351406d80c2005c0364263868e0bfa126c26304fd072e0e5824c804f009c022431186de038c18f831a812b0d44188406580ca025400a46b78016075a35ac093017d0d3e0f6820885a70b4c1a7426584ca066a014c09300520112359c1ab021a04c2358c27d04f6075a357c1af05590b1e15582ad04c6078c0eb42c580020b1c16246ad838a0ad4355c2ed065d1a760d5813485e31a7417846a98466030a16cc2f105b20cbc0e246a78126030a34fc1ab02d10d0634f81c483f7070c12582be80ff018c0fd807e85c30d04170433f86960cfa352c6a50c9608a42be46a5844a08c42bc46a383f601f2350c2e706610bf61ac82fc8d3f1a14198469d86ca0d5234dc1af026d1a6613980eb0545083e04980c0841b08340e4820e818f02ac0728069018e034a1abc2d706bd0d1601682170d250a5e0f9829685a30d5c10c82d10686095216ac2d506891a2607686888d2f0bb41aa468f81d21a3a34ac06500ce0392349c093015d1a4611882ae8d1f06a413982a285cf0d64173430986b20c22346c10b03351a2e136816a8d1306a410c82a48d0f06a41514305868e0c12180c36506011a161ac83568d070d94178436386da0bd619b82f485db0d941b142d785ae0bb2340c03100b20134173835905bd) (ReplayFast.packedGroup 6 0x11b4040807b09210206018848f092a116c11b84450922080c33b8675069e07b40e5406f81e20b9c34281e50db200b4058406d8d1e18da009c237037a032407b80b501160d9c009404d8d2e0a92009c303056e036405d400b8016004c0eb4031809a1bb4018404d80da01bc022806d03860afc018804d03f61c9c040865f0dde1b143844081809a04ec09e8129004618242df80c70b4101be026806d03f61c9c040404583c20822007c00f00120112009c6b700260112018c06d0062013403780a1010607ec39340a1841207740ed82a8813709a403340318136013403680310afa141c07481fb0b5e1ca4045803f017a0bea018c04d006201b412f857b04e6080c33c871b0ce900c632585db0af203840a1864901e200c417582e904e6098c185832c813707a42ef406d81361bb405085390bc215fc332806b00d9026e05085090c9a14e42f086530ca217e4028874f040609cc313835b05a6015414e809b0c75028605081eb0bb61bb426985df01fa0d8c3a6858c83d7028437680a103d607fc32785f70a0e03a403d41ff8e9a137c028821d0e9107ae12981ff0be61d1439785050ea207ac1aa425381421bb4050864b04a61d4c2d5425381f6192c324868f06aa1a0c3858502834f03ec38541438a6601ac2bc40e1876e192a050c0a10a4e07a42ef86af09a6176c07e85dd0406152c38e83cf07a606bc10f82ab01c217441438681068e0d9c1b5803b05ce0b540d3836f04a617240c4814904661ac40a185be81c3078c12c40a184be15ec2bc80e10aaa03a425c807b01410386026857b0afa09cc277868f069a0d7c1a882d70512038212fc04d00d600c4036406f85b601bc1544259837e0c9413240b9817219ba010c119004107fe33685ae83d703ac04640d181ea03f42fc40b58116039c164401181ce01ea005c01100160112026c0b503f6013437685370a3e149c02680c780a203c40f581e5005a0344139868f06aa0d6c341830b03fe03cc064821b0112031a0ffc4df0e8e17b2068c0510a0a034431141eb80a20b94177868306c21a3c31140b1842e02c20c8c26704fd034607c80d0816b02d429c415f84d6057c03340b5809a02d40498191046200e43484191816a013429b874d094d033e32e804b0ce502fe34182ed0d5102d629c804d0dda129c38986e705e61a1429387550a6d026e141831a811b0324046409584be04ec12c408d851202d2026c04d0a2d01ee144807a80ff041c00386bc80f703dc06481bd05660d1c36083690076022404a86b9017d01363ab8225009a129c03d80fd064d01ee0268757094e0eb41d480ed035e1abc155821f0136069c367852d03221ac40f58535094e14cc0fd8539035e0aac13681bd074e149c1d5852900fe03243608337007a033c04681ff00f5026e0fd853905ca1a0c373803d074e0eac16282e3013614d2026c757009a12e4050857f0a9606bc35782ab045601442b2827b076502862a1829f035e1cbc35282ac809b1d5c112803101da1d5c02684d30bb6163401f808b04c2178405e871d05f60282130c0f9060d033e142826106ce0aca026c04d0a3d03361378275038d026e07e82ed0d020acc1448056809b1d5c02681c3057e0af41198249048e033c06680f90135033e01f809b87260e5c0d782c6809b022c018866701360b7c17980cf0a12193401f86ff019a013431d82330292053c399860a819f022c333809b05e61c2c25340cd8116033404dc03101da0bf416480cf0135001613480048eaf145c29b81a90d9e0bbc1b085270eab1a3c29a47538a061d34326406d8cba01b4334475189a61a3c282474f8bc21a3c328474d81260d141b382f30d511c6e0ee82088c47188c330871a81a303c40d482f305ea1a141528315042e0344057808901c51d2e11781e1016104ce10b813285e30bc434c472980d61ca218dc1bf063513be173868509dd0d1607881a905ce1a141a246a981fa1aa203ec09300f913be37c868f0af5092e1398356843b0bb4075821d037213ba03ec07d0496083a3a4c0f103520b941aa834583ca0d1415247478dfe19842f74745898a16c42d6874383520cf4195432783f614e20f4c54b0d12176a00cc01903d100160028066854f00b40d480f1054e079201cc0af015a00dc19340078026001c01c47418076050a373c0fd0dcd04de0d581368e7f1a242b746d1848a1b42392c1bf0e491cf6086869e843b0bb410e80f50d060bb437380d70076086c04480c281af035c159407f80fe14a20fbc0c3017e07dc1a5473b82be066a336c6670cd90c1e01f83070e151cde144803f068d1cb60aa869c816b03cc176830d016a086a394c0310116026a1d9c1c3057e091c12483b28de306ac09743018402095205ec0f90d060c0402d80bd03621cb2336c6530e52141a1abc3570df10a9e17782a68ccf03e407d85088ccb00c42bf41ef83da07ba041c0830cda199a041c083010a1992040c66f010219a210ec2330d8d050e08a8142842b08a40aa825c83f3087410a407f8e6e129a03ec24b00fe07e403e402980520392160c0f103521bc2153c361054d07be0f782c0804f00a401380ae8e73044c37447378a6a14e439ac289068d1cce0898731837e04fa104c209069e07bc15d45f38b2e17cc26f85f90e5f03e41b1472d84660afa395c283056d1ca61b1864a8e4f1a1c36682ba86c7)) (q (ReplayFast.packedGroup 6 0x3160e180c4858b0b0c1ff41bb88360b1420781a9020a040c1ca81bb062e0d5434c83d0858b0b0c33083fe858701441e842c18226054c39842bb82a61b8215cc1490d590abe15a82330e650a7614e838e823304640a142a9882a0a9e0c38422853b06341cd4295852a10440c683fa852b061c0c1840485230414081833504cd0a2e1188692850b070411340c5835a031213ec1c3044d09be0e180c484cf05cc159422b8dc2085c14e86b281bf09941524097821a1b8406f822b0e0e025a132c2170dc10986081810505990876078821c84af068419e8222849306d40db84f6848307140da81b70a26063427b423d84521a4a113c1af018907560a886a0818b1a5406241638d2a075208ec6950239025e34a809682131a5408441238d2a048a003c695000d041e34a810681bf1a5406f40b98d2a02e200ac695002903ee07d81a102c507d6341811a83e70ce403c40438d0e1b3415c4025804a010a0ccc1990e7907b601d872483af06ac37d41c9835e0722003c107000d04760e0811d057907560e080c483a705340a8852a818b031415f41d1837e1b420e7c1b50d41058e0a8826482c303bc10c814b043904e61a28330826705bc10741238172025c0f68122826306fc39c40c5818a0af208ec295052602e208dc1b703b5042e342868b0545042612482470171029e05380e4818b07cc15682130189025e10981f50171000600081e4800f001c04b4107800e08f2032c00700c9037e00386b0818b001c16340b9800e075a00ac0070029027e2e280510bf9002e035809e800f002c00381310dda0e1a005c00b0506046c08482bb02fa047203fc151001b03ec132400b80160744006834a8017046c003820f00fe07440e981d5039e046c003820f0016198c05c867680ff01fc0b1811b07920e240a881a304be1afc1e6407f800e089438c811b0212042c03f86a70076089c15483470286047203fc22503a607440e781d502660a9c0058721044d001e0b181a3000e04e40a48163020e03141b8838506e604c40db838700fe0e0410181c506660b541378254818b03140b0822704c20e62062c161027205240b181b7038a0cc417380c504821c6406f42418d9e0ee2062c1390292058c0db81c506620b9c1978683034e095c34186e70076046c0e8800d069603120b0c163027205240b0824101bd05860b181b5027205240e2833105ce099c19982d502c2001c08386cf07760dbc137c2170d35099e36783a481bf0efc1d181b701bd095e1ba86cf075d018e07d80628483046c35f4161844e06dc0d18131014609f209cc11b020e042400382c2823b04e413384290522104a08dc163023a098408d811d0e3208cc15481a305fe03f4113411b823a041c0a4816102361bc4098840b031a0902026c04d0d8d046e08e82570292058408481070262046c13783f48273099c144828b08310476142811d026204e40a983f4827306bc14281390d190aa6098842c850b042408381250466058c08e838d036e0a1419782ed05521b1c07c86ea850b058c0d1828503890aa6176868302c604740848107036e016c363803b0282070c09283f8854f04c41e54285850a0e040a683ec850b05440a5837684fb0e1c36b83bc84c31bb403f424182621092113c131073d05860d7816083d706b411382ac834b0a0c0be419586ce1a140294161820e0d72099c131070d04760838109023904c60b0813102661002098c1610262063c099840682f3017402f82c882c304c40c5816082cf03e413041318262058e099840102c301441e94133820e042c34f413182c204cc09881a9032a07140b181b1036605e40a9816682f30424085817907f90656098810706620b9c34281e500a600b410b870482c304cc0b081070cf905860a98130826704c40a4810702120492098c10907d60ddc0b0814902a204cc1f6836702ce04c41f28195030608cc120824507ce0fe41e0828501f60ad20b0c3eb035204240d281c502c206c40d983e506b20f9a0d2c0f1020e0cc4342831504da05b41f281a507e104ce0a4810705ce1a140f28053005a04ca0b0c161034209f40f58331050a0712098c1070db604c410b829d805a0b020b3c107021606ac0b386f1026209b410b82a6850b06c4371427d8d0a041c18a826d02ca05b41f2426f82ae1c32128c0ef043206841524207840e12a410084aa840f0814103850a8423094410842698b361654143859e84cf0f8c1ec828707c1099611b82fe84c3054401f811e824303bc10c821c823f06dc0d080a8823b0474090867a8237047c08d867a84bf06dc0e286ab056503ce0da80f284b306ac0b341c9845609f4157407981fa1a02031c08b06221aea001c06300f20724001425381fa1bda0a3c1bd028d08760d0834083ff03b402c41f9836a06dc25741eb83d60f9c0c183e483d706140c583fc83d30bb411141e1836a06dc0d9850083bb06d40db843c83b700fc38741cb866207120a1c1bf02f1025e0eb809703f103ce37a81c481c3068c18f40d9818e061c0c684ec818f13cc0c184fc817b02f40c3818d0c4102f632281830c6102d63728481031e11ca050c0f306a5020604081fb03860afc12382490062111422d8463057a0a0c23680c901e60d4c187868506fe0dec028847d014212443478492816301ac33440a1835a1ac41554081806210d423180e9092a) (q (ReplayFast.packedGroup 6 0x85c11780a704aa064410086f30c0901c600086390082068c31f81510b4e050427f406d842e090a000c041000201c42e880770ade1be4177836100d901de038807709f201843a6863a80e301dc0208071015a05240a68719008203d41ab86f901820b9410b82ed00f603ec0c6829b0566059207dc6030baa1b84028861c81eb15cc2ac818d0456158a056c041034203d40e2833105ce1a140d086f901f501c603b81030292024c114823d015a00dc038825a820703d40d08139038903d60d882a103c101de02080770c6a1cfc31b85d101260d14347805106860d7c30c82d703ca00b434980ab042e08bc05381910de617fc0a7830080ef010407a807702a215c4082863c80ef010408181b700ee13ea081c1a1038a0cc408186a10d0a1a642a440f5808203d40a48151029a18f4300818d0456186a07ac1a1068a0cc40e281b701b205dc27e40638596043a000c00100c618dc2e885ef09f21c643a1863a80c703d402080630b4a1504125858a80c7018c08f871900f503d611480410e3203d42d2858b0b2a095c2d440f581ea047c08a416589da08ac271406389fa018c2b9411f8342047c34c825706aa07d426e411f89a21cdc2db4115834214042ec82f1023503d627e85d502360144179861d05ce02ee0aa87010d3901ee322857704961762031c16d0235010e0a686a080030104000803100c602ec02181a102a21cbc0b2825e800301040188001008501de34484b6808718f40c6818f0c36037430040018082070c00084c309fa137415e8043022a0a641018077041219c2000c151034206dc03d8167031a07141e18595066203d41738685023e1a3c0004177831e03742714115822a14c20b6c17f0dad04161ab8271020905962d485a5051209a20a0c1b705b2046a08ac52f0a3a059c25240bb817613e2031c63b00c61402025c33f0229009602580248003012c00040cd80960332039c04b00e504560258318821f012c19041098096071a082c14902a205342b8861b0c02099406041038ae61a2431e4101829208aa07dc5490d3215ca06ac1b701a9035e0a8825281ab18fc0ea8574817713fc26184fb01f61402031c0630c8d01ee31e81670b49018e2d481670c810106031843280670104173803280c7018c03d8063088602cc2358727016f01dc337407b83f61162031c07b09161bb40314033809603c40d4803300b101ee03d8459091a06f407e80f101761a0c17686e7056a02dc06b846a81770d54080846080c701ec22c8451011612340de80fd0206121c364823706d60c1405d848708b21234076806301aa11aa081c103044a122a081c45100f611642468103090e08640ca86c881af03f417680d70435040e22880ef00f61164045848d01fa040c176821b01ae11aa081c2e506aa07940298315005a085c0b2872d08f50406347848881ff0db401d82f50dcd01ee246846101d2122403d846a80af012c347835f05ae015c0f2832305c5025e01686fc809703fc025839d022a025c1cd829d030e06b40b1839081ff045402580970206070414e839b02b2063c1c5817705260afc07f810102260424087867a8207040c02583908207025c0d18105020606cc0c38183030a064c13082ef066207940e2802d0292101435983ee822b012c0cc83a081bb054c115404b81ba025c0db81a3020a040c0a0804b059e09841af8331062a07140b28115012e05441bc404b8282012c04b8409031a108a0a0c04b012e06dc0d1810502060b3c1af814104da0c54153804b0206041404b81a3036e0b3c1af814104da0c5420a81590846063c39e83f28283012c0a080e901e20f520a0c16d0206041404b81a3036e0b3c1af804b0282085c029810d02d60fcc0ac81850829050604b81a3036e040c082819305de01640168261066207140a4869c81bb012c04b81b70332068c0828103085603c40c982cf04c20bbc1af833100b20c5415281c5005a059410b81490d3a1032025c1a7009605640d680dd0382066a06ec04b035a069c04b8199084e063c36e83f68097069c04b81b703460414081819304c20bdc19881c5029206ec0a0804b01ba07b402d404b812e06dc0d1826106620714081810503260bbc02580588377069c1428199012e10340c5811307ed069e0d3841100aa0f7a0d3c097052a06b404b8187033209bc20b4199812e068c0828103036a1b7c1b381990522069c208822307ad069e0828103012e1b7c1b3819905e61b1c0da81a306620714373819d807608cc15c4199833206740d68097034e0e6c0c786dd0715069e1cd8097030e0e420cec1a7012e06d40d1810502061b7c19881c502920b3c1af82f306ce1b1c37382b3046600ec35682910552067420841a78332025c0da81a3020a040c167835f07360e740c783150e060e2a0cec29b0629066604b81b50346041408186df066207140a482f306ce0a5414e81458d8e1b9c119803b0d590476123811c8283025c1bc818d0705045638c8402812f0df416183ff012e1984207409785860ffc0d381a9083e106c0dd8421050e06741ca8347031200ec1f481530dc206640a081450426045404b41a7872a069c207805507b9069e081810503761084162831705ca064c17b82cf06da0b0c1ff8159072a03f40d386e70d9e0f1c01d83b50d4e06fc391817a858b06ec21081bd072906ee16281bb083e) (ReplayFast.packedGroup 6 0x75421c402b899a128c01584e6809b07e42568161094500ae101806b0cd50026004802100561c642b68021001201dc2b584b50762151c2b48187009901de112802b8012008425a844f036e159c0a8802b019a071419885470ad61a1434c8568805700240108567004200242278151096a06dc0d181c5065e06bc2b4802b0ada058c03b402b85da008400482230aa5008602880090215006e0a880a2801302ac08b802b0042089438c81b70dae1a8417282e705de05241b08009013a041400d8000813b18c43478632801306dc08c80ff0012173a010c0ab022e00ac0db80fb0042068c36b81d505de18ac31483610d31008613e80ab022e00ac0db8113023e1b5c08e802105c900ae055811708be068c240809d08fe08942418699030e0004092802a813b120422f809f090a09f4241809d0881027e0db848101fa061c020809f0169045e21881a3099e1b5c17382ef06620d8408b8127044a13c2093c4f3030e13b40df8151044e0902010c1050042186a092c1b706aa0d7c34182ed063a1b9c363819d038900ae38c802a823b0754350814d0bf5044e0ea862c81f707542e540ab823a049407d8127022601440cf81290156063436782e50e3200842f540ab81560d5a094c18d0bd1049e092812881f703ec0db811300a2075409340fb824a03ec02884d90d121352094c18300010496112811300a20494093c18d0bc5049608f818d09ad044e028818d08c901be0d881e100de044c01d86e8823b062c0c6811c824713ac03d84e4823f06dc0ea411d80a2170a08cc5bd031e173201ac513006a13f2088c173068d043e0c181870c51042e2a3818d0a9903b60c384f2801f003c126816a815b0d9c133404d84ae00a2012c0ad065e0cc417381a301da07fc34180fd009a0092084c6610c0d041e06a863d031e180206ac18701a90416176826681ff017c2e340f5805a0162077c58504561582070c187030a11d206ac1850c1901960c381850a22019427340d38caa061c31f40cf838a061c2c0815108a503360d0819f0ad501de0668077019d009601286e6819f03342b940bf817e0002066c183030e15a2065c661000102fe0c382dc817705440a58476815b052c0e24023804619d2052c1870a21027e0988153017d026e168825080ff068c03f405d85ce1a1402e4047843203bc023409582a20502042c58f08ae021429f8187003d02162c784bd036e02142c8818d0b121a840c781490456161a042c58f097a1b5c17282ed030e162c0d781630b260acc0c6828306361622041c1870001019e135806680bf061c02f407b836a0752037c15101c101b60f28053005a01b2032c1570455017e0c185cc80bb0d9405d405b85920c3c050405780e6042406680cb01a5013602e805f0435012613980eb03e5011e11b804c808b05fc0ed403781e2042a01ac1b909c100a634783550d06015c373402781fa1a0c17686e700761a9c35a823302de069415b4021822606fc0a3401f800e01ea00ec2130245006e1b382f30289002607e8113037e1a0c176805b00761c4417082330e560602003c0090cc2001c00e87190cc2007c00d8007003b068c05a80ff015a03ea00dc00703820afc08e8027016a044c0d1801d00421b4c022874b01f6052406a802d036e006c0e24027889206342204023810a19a200ec0f50105006e19882e700de01642334015893210ec364849e800f001c004c009021e05f400d820f03f60192004c0930d6a07dc0b7817d0012026c072400f835604440b44007801e08a400a8095004e1c640aa8215047e00740118007041605743694023837e07340ef8297006e04ba007c00f0582054c089811e801f0054330820d0d96003c37680230292074c0678083014a00a2011c1bf007600d4339813b00461b0c0248349013d00d60d1820d0232041c08282bf027619fa00ac047006a04b40df801f0e760052083c1a304820cc43428107024a05040934049834602a4024824101520cbc26384cb03d212fa032c17d00ca050a093c5250676146a092c53d0a760034291411f825204940ef834e806f065c0c04021822606fc094871f03de1a8a00ac0370042005208cc5190282128a082c2070282148c1008520805304140df817b0232026c014411789e61a6427a411581261304349410f827a04ca024c1a30092043c006818b09c9043e02884da820f12bc250800d095104160af80e4809309240e2832f0d06046c27b800d09e1001e0df8007020e045c0244103893a063c23c40d5832e057415580d5055901260aa813e806b19cc0248662805712140288468802b00ac01a8014815306dc05440ff893a063424240fb8862063421c402b8056005207ac019024d01960ae82968057019401540ad822602b206ac22d050102fe07f82ae815b06fc0be8283068e051c01d832f0e4a052412040ab84f209c426b407b8dda000203bc18d0ac501c60a881a30281000600080710aea010431c80770dae0b9417687190c8e190c11185f080ef000431c804100e2035427f4071800218e403880770126175c27f80610c8e02fc172823d005a068c02cc0e900b101de03880010c7201042d384ff036e046c07c82f506da01dc32382b50466085203bc71900e3000431c80410c7e05440d180710126175c07484ff036e190c0e2833106660b9c16a805900a200b430f86930156)))) (q (q (ReplayFast.packedGroup 6 0x1c00f80210e9a0d1419881c5029208ac27340218c2600ac17281050a21007e0338183030e0024005800d0c5e1d34076400780ce061c0d1818503660024003800b004a02f430a865904560d140a481ca801b019c0c381b3001600241128007004a00340d182310d2600b402c82e505da041401a400d8016009432b849d034605440e2833105ce0164016828a801700340058009003e0084017829f00c900be004801f030e001c06340218012001c00f800d001603640f580a4801b0084006800b0012007c017803300da01ba017c03d0012007c010800d036e002c07c811b007e0bcc17a836d030a010c1a382b500f20a3c1468239008e06840b882cd0d0a0b9c07881e5062a014c0bc802e808f002411482bb0c25010e08d818505e6002402e80250c2e08a415d403d8012007c010800d001600f4036806a807b002400f8229004a0aec0c284788043002400681eb0015003600680090042007a006c00d001600f40d1814102360bcc173804305ea0db40db80f9056a08cc0a4800904520972017c02f03b2018a021c0250dae15b400380bc807b060c033400d8012003400f4021830e060c2d1400d830e0154238400b801600340048095003d00360338021001a002c03f8187098d0086012800b030e144a006c067009e002e005800d00ce01542cc400d80ce0034010800b0346054407e8085036e071407980a905fe0cbc198803d046a05d418b812b01d205e40394021801600340db80250b66008400f81d50a8900ce01281870b690086005802500aa167a005c1a3001a046c17a836d00421b1c01f83470e5e0bcc0a0814d0066052411c823b0016002400f828d008e08c43708042808f052434280470bca170407880de808f052434282e701f2011c07582a300a605e402540478c1e03d435940338e5e0024087801e8043003401280330bce068c08d82f305ce00940a0814d0c220134012862d0042060c00f403380e20036006807b00cd00360068067002b061c232400d80ce01f402a8077001a11bc0d080eb01f206dc35d804706ce05e4019400d804a126400a836705ce060c24181a3001a016404b80ba80ef01dc0d181b70d760d9c173800d029200240d7823101ea04d203ec02500fa127c0338025030612140c280dd08f101f60338009046200940c184850576040a025c27700960842019c03302210096012807d0011019e00f8008804b00940048067000e00040c384c700aa166a03dc18708b9019e03d80670012001c0008719010602540d98151043a085c0c3818301da0aec0c284e6812b061c28540838342059c0a0814901aa08ac087407b80ce0024003800101c2037405f4077830e125a033c009000e000403384c900df01542ce4067801201ac003800100ce068c037809509b101be0a88007000206cc0d18095038a0cc4173805900a200b427a86fd09d20624288406b8012001c00081870935019e38c81870ca9013e0c38438806f091401d80c2805300b411e40258dda002200ec0850b19002e04c800a8037013c0334009801200740658025005206dc00e803703460024005806b0e3201bc37e8153005a08ac2a7858300360162037c1870ab901ae0128029003a00dc0d18009001601ac37e8153005a08ac077854f00b20414172406b836e068c2b0855f00d607140a8855b00db0174056406b820a0cba015c10d00b200b401586f303c604da012c029036e007401b81a3001206ac0058455089a08ac0868149038a0cc41738685004900a600e80370012002c25d80dd0965007601b81a3001206ac0058225039219841378029096e01042b885590aee0aac1568151021a054c07e827b043e00740548741017100a600481ab04de19840f08225006e068c00580cf065e0cc417682e700d600a403c8551009a1582014c00b001206ac13781a3044a19840f080cf066200dc173802900d712c4259804d812e016201bc1850012002c330818f0ae500a602a800b0aad004e3a1802880170024009800b044a075c110802b8de61cf40ad827e801700ac0048013036e002c36a8153000208ac069818703aa126a005c009035600ac0d18013036e09bc36a86fd057600b410b81ff05ca0bac131803703aa01340c385d3001614c2026c657020a18f201bc041030e041424e402580da00da009c02b036e0024009802503aa1b5c1728043009a1c640358105019501ae30a8187021101360048013005606dc01281d5044a010e3308106804b11d40c3802480270024009829f00ed004e01581b700860024009806b0935004e112802b036e010c009818f093500963308040802700240d6802b036e010c0f3804d04de00ac0db8043004a02c421f84470026112a012c18f036e010c0d18497004a1272026c18f08c900ae015804d00121984032800080d71984041404d844a00ae004802b009a01ac21b850d0182085c15d406b80120134015806b0366032a035c1d508760404090404d80560024026850b030e1b5427d404d801206b41378009005601ac03781d5030e0132037c06f03b9013636a804080570024015804d09ca01de0c280ca809b00ac026818f09d21a24217404d88721a24288402b80560314004402b80ee00ac21b850f029a073a015c077005601340a582050136145403d843a80ef048c217402b801206b410681e70056063c035c513036a) (ReplayFast.packedGroup 4 0x7c14480f7019200f404e8085014a028402d830f06260224047809106120be401280690e2d00960748329010e09d40fe8056802301cc03e804d0e32007c14480f7019200f402380e700220214045805a80231c6400f807d00e600940268011008d00b6023802d014602ba040c00d007e002a03fc03100fd01260d48048800f001c0404031800e00c2054c00701a1029600387148147001c352409f800e0f6a04ec0070839026e003846c812f001c22d4095800e1312042c0070b5d020e00383c480ff001c247407d800e193a03dc0070b2d01e600385b880ef001c2fa4073800e17da038c0070bf101be003847c80db001c312406b800e189a033c0070c6d0196003863a80c7001c26f405f800e134a02ec0070a090166003843480a7001c231404f800e1772026c0070bbd012e00385e0808f001c2be4043800e15ea01ec0070a6d00d600385348067001c248402f800e124a015c0070b59009600385068043001c284401f800e194a00ac0070ca1003600384948017001c2d84009800e174426980550b71001e00a8007001600240338225001a007c3a6806500bd007e00381870bd100560d1800d002a002c0048067000e061c2f180d709ad00560338007002900360338007004a136c02a85ba800f0034005800900ce06cc0c381850346)) (q (ReplayFast.packedGroup 3 0xa2407b80c905da0c34046821b0562036c04a808900e90006003800100e2027c03c80110011000600087350096015402880650cc201aa000c00700020026002824f0061000601f803b0062002414f803100760d541768055065600040e8808080131a3c00e81d10011001e00980330136014c028806f02b20164003802f0e8600340e082bd00a60144007806e800f089400340138082016402a809a80230124009400580fe089403f807300fa013438c801f0512004404c8025012600b4028806d012600f400b8693022a196c00280a6802f006400b803901ca006c12c403d81261c5a012c04d002203a4039807d0e32) (q (ReplayFast.packedGroup 2 0x2604280090039002e02286ce801300ac04b80310e32025400580830021000e00380310e32000c0048001049e001402e802b002a06f402a8067004e0b9401481e4801301ec030800100ed000e38c800100ee000c38c80010069000e05980b7000607c40114001800e000402f802100c60024074868f06aa) (ReplayFast.packedGroup 1 0x1c018824f000a0a7c38c8003000203c40d4805d009e010c00a807701521b3c0de80c905ca0b5c00580e30d06002404480370dcd)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12118 : (runProg 5 (evenMask 217) (s12118,get4 s12118 0) p12118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h64 h76 h80 h92 h96 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u76 Z1445 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1451 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1456 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1458 76) 92) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u92 (R u80 Z1638 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1644 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1649 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1651 80) 92) 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u4 := (R (R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88) u128 128)
  have u10 := (R (R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88) u128 128)
  have u11 := (R (R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88) u128 128)
  have u44 := (R (R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108) u128 128)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s12118 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z2645,(R Z4656 u112 112),Z5775⟩,⟨(R u4 Z992 4),(R (R Z2996 u90 90) u124 124),(R (R Z4886 u72 72) u124 124),(R u4 Z992 4)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3536,(R Z5302 u79 79),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2241 u75 75),(R Z4036 u72 72),(R Z5503 u124 124),(R Z2241 u75 75)⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),(R u102 Z2772 102),(R Z4707 u112 112),Z5842⟩,⟨(R Z1119 u24 24),(R (R Z3180 u61 61) u64 64),(R (R Z5194 u79 79) u84 84),(R Z1119 u24 24)⟩,⟨(R u44 (R u4 Z1833 4) 44),Z3668,(R Z5336 u84 84),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u45 Z2332 45),(R Z4251 u79 79),(R Z5546 u112 112),(R u45 Z2332 45)⟩⟩,⟨⟨Z314,(R u103 Z2821 103),(R (R Z4792 u72 72) u84 84),Z5859⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R Z3263 u95 95) u125 125),(R Z5225 u79 79),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z3823,Z5425,(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u109 Z2420 109),Z4384,(R Z5613 u90 90),(R u109 Z2420 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z2916 u61 61),(R (R Z4832 u72 72) u90 90),(R (R Z7112 u24 24) u88 88)⟩,⟨(R u29 Z1477 29),Z3417,(R (R (R Z5255 u79 79) u91 91) u124 124),(R u29 Z1477 29)⟩,⟨Z2136,Z3879,Z5472,Z2136⟩,⟨(R u113 Z2552 113),(R (R Z4504 u91 91) u124 124),(R (R Z5646 u90 90) u112 112),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2676 u84 84) u124 124),Z4667,(R Z5781 u112 112)⟩,⟨Z1042,Z3006,(R (R Z4891 u72 72) u124 124),Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3564,(R (R Z5306 u79 79) u112 112),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u44 Z2250 44),(R Z4200 u79 79),(R Z5514 u90 90),(R u44 Z2250 44)⟩⟩,⟨⟨(R u65 Z232 65),(R u102 Z2776 102),(R Z4728 u124 124),(R Z5847 u124 124)⟩,⟨Z1140,(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z5204 u79 79) u84 84),Z1140⟩,⟨(R (R Z1869 u68 68) u108 108),Z3739,(R (R (R Z5358 u84 84) u91 91) u112 112),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z4294 u84 84) u112 112),Z5576,(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R u4 Z360 4),(R u103 Z2830 103),(R (R (R Z4796 u72 72) u84 84) u124 124),(R (R Z5863 u112 112) u124 124)⟩,⟨(R u29 Z1255 29),Z3321,(R Z5233 u79 79),(R u29 Z1255 29)⟩,⟨Z2030,Z3835,(R Z5437 u90 90),Z2030⟩,⟨(R u113 Z2506 113),Z4408,(R (R Z5633 u90 90) u112 112),(R u113 Z2506 113)⟩⟩,⟨⟨Z883,(R u113 Z2934 113),(R (R Z4837 u72 72) u90 90),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z3454,(R Z5275 u79 79),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2184 u74 74) u108 108),Z3883,(R Z5491 u124 124),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2558 113),(R Z4571 u112 112),(R (R Z5650 u90 90) u124 124),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u49 Z2682 49),(R Z4683 u124 124),Z5785⟩,⟨(R u29 Z1057 29),Z3018,(R (R (R Z4895 u72 72) u112 112) u124 124),(R u29 Z1057 29)⟩,⟨(R u102 Z1755 102),Z3575,(R (R Z5310 u79 79) u124 124),(R u102 Z1755 102)⟩,⟨(R u45 Z2298 45),(R Z4231 u79 79),(R Z5519 u90 90),(R u45 Z2298 45)⟩⟩,⟨⟨(R u14 Z261 14),(R u102 Z2780 102),(R (R Z4777 u72 72) u79 79),(R Z5851 u124 124)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z5209 u79 79) u90 90),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z3759,(R Z5404 u84 84),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2382,Z4341,(R Z5580 u112 112),Z2382⟩⟩,⟨⟨(R u14 (R u10 Z478 10) 14),Z2843,(R Z4807 u72 72),(R (R Z5867 u112 112) u124 124)⟩,⟨(R u10 Z1317 10),Z3331,(R (R Z5241 u79 79) u90 90),(R u10 Z1317 10)⟩,⟨Z2050,Z3861,(R Z5442 u90 90),Z2050⟩,⟨(R u113 Z2513 113),(R (R Z4451 u90 90) u112 112),(R (R Z5638 u90 90) u112 112),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z2958,(R (R (R Z4846 u72 72) u91 91) u124 124),(R (R Z7622 u64 64) u128 128)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3460,(R Z5294 u79 79),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u44 Z2192 44),(R (R Z3984 u72 72) u79 79),Z5495,(R u44 Z2192 44)⟩,⟨(R u113 Z2605 113),(R Z4580 u124 124),(R Z5696 u91 91),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2749,Z4692,(R Z5838 u112 112)⟩,⟨Z1095,(R (R Z3049 u91 91) u124 124),(R Z4899 u72 72),Z1095⟩,⟨(R u103 Z1809 103),Z3595,(R Z5330 u84 84),(R u103 Z1809 103)⟩,⟨(R u109 Z2318 109),(R Z4240 u79 79),(R Z5528 u91 91),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z2802,(R (R (R Z4781 u72 72) u79 79) u124 124),(R Z5855 u112 112)⟩,⟨Z1167,(R (R Z3258 u125 125) u128 128),(R (R Z5217 u79 79) u112 112),Z1167⟩,⟨(R u103 Z2011 103),Z3769,(R (R Z5411 u84 84) u112 112),(R u103 Z2011 103)⟩,⟨(R u45 Z2394 45),Z4356,(R (R (R Z5593 u90 90) u91 91) u112 112),(R u45 Z2394 45)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z2888 u88 88) u128 128),(R Z4820 u72 72),(R Z5872 u124 124)⟩,⟨(R u11 Z1380 11),Z3341,(R (R Z5245 u79 79) u90 90),(R u11 Z1380 11)⟩,⟨(R u109 Z2110 109),Z3875,Z5467,(R u109 Z2110 109)⟩,⟨(R u49 Z2527 49),(R Z4492 u91 91),(R Z5642 u90 90),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z2965,(R Z4867 u72 72),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 Z1567 29),Z3512,(R (R Z5298 u79 79) u112 112),(R u29 Z1567 29)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z4023 u72 72),(R Z5499 u112 112),(R (R Z2237 u75 75) u108 108)⟩,⟨(R u113 Z2616 113),Z4588,(R (R Z5701 u91 91) u112 112),(R u113 Z2616 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2646,Z4659,(R Z5776 u124 124)⟩,⟨(R u4 Z999 4),Z2999,(R Z4887 u72 72),(R u4 Z999 4)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3538,(R (R Z5303 u79 79) u112 112),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2243 44),(R (R Z4039 u72 72) u124 124),Z5504,(R u44 Z2243 44)⟩⟩,⟨⟨(R u4 Z160 4),Z2773,(R Z4723 u124 124),(R (R Z5844 u112 112) u124 124)⟩,⟨(R Z1121 u24 24),(R (R Z3181 u61 61) u64 64),(R (R Z5198 u79 79) u84 84),(R Z1121 u24 24)⟩,⟨(R Z1865 u108 108),Z3670,(R (R Z5337 u84 84) u124 124),(R Z1865 u108 108)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z4252 u79 79),(R Z5569 u124 124),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨(R (R Z323 u3 3) u39 39),Z2822,(R (R Z4793 u72 72) u84 84),(R Z5860 u124 124)⟩,⟨(R (R Z1198 u88 88) u95 95),Z3317,(R Z5229 u79 79),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z3827,(R Z5426 u112 112),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z4397,(R (R Z5614 u90 90) u124 124),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2921 113),(R (R (R Z4833 u72 72) u90 90) u112 112),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3424,(R Z5271 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u44 (R u10 Z2151 10) 44),Z3880,Z5488,(R u44 (R u10 Z2151 10) 44)⟩,⟨(R u113 Z2553 113),(R Z4512 u91 91),(R (R Z5647 u90 90) u124 124),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2678 u84 84) u124 124),Z4668,(R Z5782 u112 112)⟩,⟨(R u29 Z1044 29),Z3009,(R Z4892 u72 72),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3566,(R (R Z5307 u79 79) u124 124),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u44 Z2253 44),(R Z4215 u79 79),(R Z5515 u90 90),(R u44 Z2253 44)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R u102 Z2777 102),Z4731,Z5848⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R (R Z5205 u79 79) u84 84) u124 124),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R Z1894 u38 38) u39 39),Z3741,(R Z5378 u84 84),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z4295 u84 84) u112 112),(R Z5577 u112 112),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u4 Z366 4),(R u103 Z2833 103),(R (R Z4798 u72 72) u84 84),(R Z5864 u112 112)⟩,⟨(R u29 Z1261 29),Z3323,(R Z5234 u79 79),(R u29 Z1261 29)⟩,⟨Z2047,Z3854,(R (R Z5438 u90 90) u112 112),Z2047⟩,⟨(R u113 Z2507 113),Z4416,(R Z5634 u90 90),(R u113 Z2507 113)⟩⟩,⟨⟨Z894,(R u113 Z2939 113),(R (R Z4843 u72 72) u91 91),(R (R Z7556 u64 64) u128 128)⟩,⟨(R u29 Z1507 29),Z3455,(R Z5276 u79 79),(R u29 Z1507 29)⟩,⟨(R (R Z2185 u74 74) u108 108),Z3884,Z5492,(R (R Z2185 u74 74) u108 108)⟩,⟨Z2575,(R Z4572 u112 112),(R (R Z5651 u90 90) u124 124),Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2708 113),(R Z4684 u124 124),(R Z5786 u124 124)⟩,⟨(R u93 Z1070 93),Z3037,(R (R Z4896 u72 72) u112 112),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z3577,(R (R Z5311 u79 79) u124 124),(R u103 Z1796 103)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z4234 u79 79) u112 112),(R Z5520 u90 90),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨(R (R Z270 u2 2) u38 38),Z2787,(R (R Z4778 u72 72) u79 79),Z5852⟩,⟨Z1148,(R (R Z3234 u61 61) u64 64),(R Z5212 u79 79),Z1148⟩,⟨(R u102 (R Z1973 u101 101) 102),Z3761,(R (R Z5408 u84 84) u112 112),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u45 Z2383 45),(R Z4350 u112 112),Z5583,(R u45 Z2383 45)⟩⟩,⟨⟨(R (R u10 (R (R Z483 u2 2) u9 9) 10) u12 12),(R (R Z2862 u24 24) u64 64),(R (R Z4810 u72 72) u124 124),(R Z5868 u112 112)⟩,⟨(R Z1329 u28 28),Z3333,(R (R (R Z5242 u79 79) u90 90) u112 112),(R Z1329 u28 28)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z3866,(R Z5447 u91 91),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u113 Z2516 113),(R (R Z4452 u90 90) u112 112),(R Z5639 u90 90),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z934 u90 90),Z2959,(R Z4861 u72 72),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 Z1564 29),Z3462,(R (R Z5295 u79 79) u124 124),(R u29 Z1564 29)⟩,⟨(R u44 (R u11 Z2199 11) 44),(R (R Z3988 u72 72) u84 84),(R Z5496 u124 124),(R u44 (R u11 Z2199 11) 44)⟩,⟨(R u113 Z2612 113),Z4583,(R (R Z5698 u91 91) u112 112),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2757 u38 38),(R (R Z4699 u112 112) u124 124),Z5839⟩,⟨(R Z1116 u24 24),(R u44 Z3055 44),(R (R Z4901 u72 72) u124 124),(R Z1116 u24 24)⟩,⟨(R u44 Z1823 44),Z3596,(R Z5333 u84 84),(R u44 Z1823 44)⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R (R Z4243 u79 79) u124 124),(R (R Z5529 u91 91) u124 124),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125)⟩⟩,⟨⟨Z300,Z2805,(R (R Z4782 u72 72) u79 79),(R Z5856 u112 112)⟩,⟨(R Z1170 u24 24),(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z5220 u79 79),(R Z1170 u24 24)⟩,⟨(R u103 Z2013 103),Z3773,(R (R Z5412 u84 84) u124 124),(R u103 Z2013 103)⟩,⟨(R u45 Z2395 45),(R Z4360 u124 124),(R (R Z5597 u90 90) u91 91),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z2889 u88 88),(R (R Z4821 u72 72) u112 112),(R (R Z6980 u24 24) u88 88)⟩,⟨(R Z1382 u28 28),Z3372,(R (R Z5246 u79 79) u90 90),(R Z1382 u28 28)⟩,⟨(R u109 Z2115 109),Z3876,Z5469,(R u109 Z2115 109)⟩,⟨(R u113 Z2549 113),(R (R Z4493 u91 91) u112 112),(R (R Z5643 u90 90) u112 112),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z2978,(R Z4883 u72 72),(R (R Z7740 u64 64) u128 128)⟩,⟨(R u29 Z1568 29),Z3527,(R Z5299 u79 79),(R u29 Z1568 29)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R Z4030 u72 72) u112 112),(R (R Z5500 u112 112) u124 124),(R (R Z2238 u75 75) u108 108)⟩,⟨(R u113 Z2617 113),Z4651,Z5770,(R u113 Z2617 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2647,(R Z4663 u124 124),Z5777⟩,⟨(R u4 Z1005 4),Z3000,(R Z4888 u72 72),(R u4 Z1005 4)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3540,(R (R (R Z5304 u79 79) u112 112) u124 124),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u44 Z2247 44),(R (R Z4040 u72 72) u124 124),Z5508,(R u44 Z2247 44)⟩⟩,⟨⟨(R u1 Z195 1),(R u102 Z2774 102),(R Z4724 u124 124),(R Z5845 u112 112)⟩,⟨Z1127,(R (R Z3182 u61 61) u64 64),(R (R Z5202 u79 79) u84 84),Z1127⟩,⟨(R (R Z1866 u68 68) u108 108),Z3733,(R Z5338 u84 84),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u45 Z2335 45),(R Z4256 u84 84),(R Z5574 u124 124),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u103 Z2823 103),(R (R (R Z4794 u72 72) u84 84) u112 112),(R Z5861 u124 124)⟩,⟨(R (R Z1199 u88 88) u95 95),Z3319,(R (R Z5230 u79 79) u112 112),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u103 (R Z2027 u101 101) 103),Z3829,Z5430,(R u103 (R Z2027 u101 101) 103)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z4401 u112 112),(R Z5616 u90 90),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2927 113),(R (R (R Z4835 u72 72) u90 90) u124 124),(R (R Z7489 u24 24) u88 88)⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),Z3451,(R Z5273 u79 79),(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125)⟩,⟨(R u44 (R u10 Z2152 10) 44),Z3881,(R Z5489 u112 112),(R u44 (R u10 Z2152 10) 44)⟩,⟨(R u113 Z2555 113),Z4564,(R Z5648 u90 90),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2679 u84 84) u124 124),Z4671,(R Z5783 u124 124)⟩,⟨(R u29 Z1051 29),Z3011,(R Z4893 u72 72),(R u29 Z1051 29)⟩,⟨(R u102 Z1749 102),Z3572,(R Z5308 u79 79),(R u102 Z1749 102)⟩,⟨(R u44 Z2254 44),(R Z4216 u79 79),(R (R Z5516 u90 90) u112 112),(R u44 Z2254 44)⟩⟩,⟨⟨Z247,Z2778,Z4732,Z5849⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z5206 u79 79) u84 84),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u102 Z1965 102),Z3756,(R (R Z5398 u84 84) u112 112),(R u102 Z1965 102)⟩,⟨(R u109 Z2361 109),(R (R Z4296 u84 84) u112 112),(R (R Z5578 u112 112) u124 124),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z2835,(R Z4803 u72 72),(R Z5865 u112 112)⟩,⟨(R (R Z1304 u90 90) u91 91),Z3325,(R (R Z5237 u79 79) u90 90),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2048,Z3859,(R (R Z5440 u90 90) u124 124),Z2048⟩,⟨(R u113 Z2508 113),Z4420,(R (R Z5635 u90 90) u124 124),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z2946,(R (R (R Z4844 u72 72) u91 91) u112 112),(R (R Z7572 u24 24) u88 88)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3456,(R Z5292 u79 79),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R (R Z2186 u74 74) u108 108),Z3885,Z5493,(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2602 113),Z4576,(R (R Z5688 u91 91) u112 112),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2731 u101 101) u125 125),Z4687,(R Z5787 u124 124)⟩,⟨(R u93 Z1076 93),Z3042,(R (R Z4897 u72 72) u112 112),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),Z3589,(R Z5312 u79 79),(R u103 Z1797 103)⟩,⟨(R u109 Z2313 109),(R (R Z4235 u79 79) u112 112),(R Z5526 u91 91),(R u109 Z2313 109)⟩⟩,⟨⟨(R u102 Z283 102),Z2789,(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z5853 u112 112)⟩,⟨Z1161,(R (R Z3235 u61 61) u64 64),(R Z5215 u79 79),Z1161⟩,⟨(R u102 (R Z1974 u101 101) 102),Z3762,(R (R (R Z5409 u84 84) u112 112) u124 124),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u45 Z2385 45),(R Z4351 u112 112),(R Z5585 u124 124),(R u45 Z2385 45)⟩⟩,⟨⟨(R u11 Z531 11),(R (R Z2866 u24 24) u64 64),(R Z4811 u72 72),(R Z5869 u124 124)⟩,⟨(R u11 Z1374 11),Z3335,(R (R Z5243 u79 79) u90 90),(R u11 Z1374 11)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z3873,(R (R Z5449 u91 91) u112 112),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u113 Z2518 113),(R Z4463 u90 90),(R (R Z5640 u90 90) u124 124),(R u113 Z2518 113)⟩⟩,⟨⟨Z936,Z2961,(R (R Z4865 u72 72) u124 124),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 Z1565 29),Z3465,(R Z5296 u79 79),(R u29 Z1565 29)⟩,⟨(R u11 Z2205 11),(R Z3996 u72 72),Z5497,(R u11 Z2205 11)⟩,⟨(R u113 Z2613 113),Z4584,(R (R (R Z5699 u91 91) u112 112) u124 124),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2764,(R Z4701 u112 112),(R Z5840 u124 124)⟩,⟨(R Z1117 u24 24),(R (R Z3074 u28 28) u64 64),(R (R Z4902 u72 72) u124 124),(R Z1117 u24 24)⟩,⟨(R u44 (R u4 Z1827 4) 44),Z3613,(R Z5334 u84 84),(R u44 (R u4 Z1827 4) 44)⟩,⟨Z2329,(R Z4247 u79 79),(R Z5530 u91 91),Z2329⟩⟩,⟨⟨Z302,(R u103 Z2816 103),(R (R Z4783 u72 72) u79 79),(R Z5857 u124 124)⟩,⟨(R Z1172 u24 24),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z5222 u79 79) u90 90),(R Z1172 u24 24)⟩,⟨(R u103 Z2022 103),Z3774,(R (R Z5416 u84 84) u124 124),(R u103 Z2022 103)⟩,⟨(R u45 Z2398 45),Z4364,(R Z5610 u90 90),(R u45 Z2398 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z2890 u88 88) u128 128),(R (R Z4823 u72 72) u124 124),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 Z1468 29),Z3385,(R (R Z5252 u79 79) u91 91),(R u29 Z1468 29)⟩,⟨(R u109 Z2121 109),Z3877,(R Z5470 u124 124),(R u109 Z2121 109)⟩,⟨(R u113 Z2550 113),(R (R Z4495 u91 91) u112 112),(R (R (R Z5644 u90 90) u112 112) u124 124),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z2989,(R (R Z4884 u72 72) u112 112),(R (R Z7747 u64 64) u128 128)⟩,⟨(R u29 Z1569 29),Z3528,(R (R Z5300 u79 79) u124 124),(R u29 Z1569 29)⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z4031 u72 72) u112 112),(R Z5501 u112 112),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2637,Z4652,Z5773,Z2637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2648,(R Z4664 u124 124),Z5778⟩,⟨(R (R Z1011 u24 24) u28 28),Z3005,(R Z4890 u72 72),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3542,(R (R Z5305 u79 79) u112 112),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u44 Z2248 44),(R Z4044 u72 72),(R Z5511 u90 90),(R u44 Z2248 44)⟩⟩,⟨⟨(R u65 Z221 65),Z2775,(R Z4727 u124 124),(R Z5846 u112 112)⟩,⟨Z1128,(R Z3183 u61 61),(R (R (R Z5203 u79 79) u84 84) u112 112),Z1128⟩,⟨(R (R Z1868 u68 68) u108 108),Z3735,(R (R (R Z5347 u84 84) u90 90) u112 112),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z4293 u84 84) u112 112),Z5575,(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u4 Z354 4),(R u103 Z2827 103),(R (R Z4795 u72 72) u84 84),Z5862⟩,⟨Z1254,Z3320,(R (R Z5232 u79 79) u124 124),Z1254⟩,⟨(R u103 (R Z2029 u101 101) 103),Z3830,(R Z5436 u90 90),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u49 Z2505 49),(R Z4403 u112 112),(R Z5632 u90 90),(R u49 Z2505 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2928 113),(R (R Z4836 u72 72) u90 90),(R (R Z7506 u24 24) u88 88)⟩,⟨(R u29 Z1505 29),Z3452,(R (R Z5274 u79 79) u124 124),(R u29 Z1505 29)⟩,⟨(R Z2183 u108 108),Z3882,Z5490,(R Z2183 u108 108)⟩,⟨(R u113 Z2557 113),Z4568,(R Z5649 u90 90),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2680 u84 84) u124 124),(R Z4675 u112 112),Z5784⟩,⟨(R u29 Z1056 29),Z3016,(R (R Z4894 u72 72) u112 112),(R u29 Z1056 29)⟩,⟨Z1752,Z3574,(R Z5309 u79 79),Z1752⟩,⟨(R u44 Z2259 44),(R Z4227 u79 79),(R (R Z5518 u90 90) u124 124),(R u44 Z2259 44)⟩⟩,⟨⟨(R u14 Z249 14),(R u102 Z2779 102),(R (R Z4774 u72 72) u79 79),(R Z5850 u124 124)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z3209 u94 94) u125 125),(R (R Z5207 u79 79) u84 84),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z3758,(R (R Z5403 u84 84) u112 112),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z4316,(R Z5579 u112 112),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨(R u65 Z452 65),Z2840,(R Z4806 u72 72),(R (R Z5866 u112 112) u124 124)⟩,⟨(R u10 Z1315 10),Z3327,(R (R Z5240 u79 79) u90 90),(R u10 Z1315 10)⟩,⟨Z2049,Z3860,(R Z5441 u90 90),Z2049⟩,⟨(R u113 Z2509 113),(R (R Z4450 u90 90) u112 112),(R Z5637 u90 90),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z2950,(R (R Z4845 u72 72) u91 91),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 Z1509 29),Z3458,(R (R Z5293 u79 79) u112 112),(R u29 Z1509 29)⟩,⟨(R (R Z2188 u74 74) u108 108),Z3886,(R Z5494 u112 112),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u113 Z2603 113),(R Z4579 u124 124),(R (R Z5693 u91 91) u112 112),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2734,Z4691,Z5788⟩,⟨(R u93 Z1077 93),(R (R Z3047 u91 91) u124 124),(R (R Z4898 u72 72) u124 124),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z3591,(R (R Z5322 u84 84) u112 112),(R u103 Z1808 103)⟩,⟨(R u109 Z2314 109),(R (R Z4236 u79 79) u112 112),(R (R Z5527 u91 91) u112 112),(R u109 Z2314 109)⟩⟩,⟨⟨(R u102 Z292 102),Z2796,(R (R Z4780 u72 72) u79 79),(R (R Z5854 u112 112) u124 124)⟩,⟨Z1164,(R Z3237 u61 61),(R Z5216 u79 79),Z1164⟩,⟨(R u102 (R Z1975 u101 101) 102),Z3763,(R (R Z5410 u84 84) u112 112),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u45 Z2386 45),(R Z4352 u112 112),(R (R Z5592 u90 90) u91 91),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R u11 (R (R Z536 u3 3) u9 9) 11) u12 12),Z2867,(R (R Z4813 u72 72) u90 90),(R Z5870 u124 124)⟩,⟨(R u11 Z1376 11),Z3337,(R (R (R Z5244 u79 79) u90 90) u124 124),(R u11 Z1376 11)⟩,⟨(R u102 Z2068 102),Z3874,(R (R Z5451 u91 91) u124 124),(R u102 Z2068 102)⟩,⟨(R u113 Z2521 113),(R Z4491 u91 91),(R Z5641 u90 90),(R u113 Z2521 113)⟩⟩,⟨⟨Z941,Z2964,(R Z4866 u72 72),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128)⟩,⟨(R u29 Z1566 29),Z3467,(R Z5297 u79 79),(R u29 Z1566 29)⟩,⟨(R Z2236 u108 108),(R Z4012 u72 72),Z5498,(R Z2236 u108 108)⟩,⟨(R u113 Z2614 113),Z4587,(R (R Z5700 u91 91) u112 112),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u102 Z2768 102),(R Z4703 u112 112),Z5841⟩,⟨(R Z1118 u24 24),Z3158,(R Z4903 u72 72),(R Z1118 u24 24)⟩,⟨(R u44 Z1829 44),Z3620,(R (R Z5335 u84 84) u112 112),(R u44 Z1829 44)⟩,⟨(R u45 Z2330 45),(R Z4248 u79 79),(R Z5531 u91 91),(R u45 Z2330 45)⟩⟩,⟨⟨Z308,(R u103 Z2819 103),(R (R (R Z4787 u72 72) u84 84) u91 91),Z5858⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5223 u79 79) u91 91),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z3813,(R Z5418 u90 90),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z4368,(R (R Z5612 u90 90) u112 112),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z2892 u88 88) u128 128),(R (R Z4831 u72 72) u90 90),(R (R Z7095 u24 24) u88 88)⟩,⟨(R u29 Z1470 29),Z3393,(R (R (R Z5253 u79 79) u91 91) u112 112),(R u29 Z1470 29)⟩,⟨(R u109 Z2122 109),Z3878,Z5471,(R u109 Z2122 109)⟩,⟨(R u113 Z2551 113),(R (R Z4503 u91 91) u124 124),(R (R Z5645 u90 90) u112 112),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z988 u91 91),(R (R Z2994 u90 90) u124 124),(R Z4885 u72 72),(R (R Z7807 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3531,(R Z5301 u79 79),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R Z4032 u72 72) u112 112),(R Z5502 u112 112),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2639,(R Z4655 u112 112),(R Z5774 u112 112),Z2639⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12118 ok12118)
