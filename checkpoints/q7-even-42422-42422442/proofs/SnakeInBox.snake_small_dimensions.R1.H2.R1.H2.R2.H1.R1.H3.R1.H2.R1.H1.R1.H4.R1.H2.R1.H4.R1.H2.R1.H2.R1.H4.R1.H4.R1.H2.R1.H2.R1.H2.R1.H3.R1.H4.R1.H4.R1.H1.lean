import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s28802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 891820483057057824) (lf 57349)) (node (lf 31337759285257) (lf 7822122127965194256400) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515701) (lf 1144024268192415790) (lf 1515701) (lf 1515701)) (node (lf 9224371956932425629850) (lf 1071984265065775208) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7305658333200028598407) (lf 3178857) (lf 129753513033766) (lf 7305658333200028598407)) (node (lf 15369347237) (lf 1008923973939544080) (lf 15369347237) (lf 15369347237)) (node (lf 614467) (lf 1130494775062216712) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1062926485121400844) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 139648916717592) (lf 135255768875116) (lf 81604190059559036492267526)) (node (lf 97318390292645) (lf 6346391615862070296604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 1044920335634071572) (lf 1925323) (lf 1925323)) (node (lf 17114718439) (lf 101164599672846) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 954862087988478004) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 7822230222052832739358) (lf 12148170899) (lf 12148170899)) (node (lf 7718232147) (lf 891809493645049904) (lf 7718232147) (lf 7718232147)) (node (lf 16510779624) (lf 6125057705276382412822) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1204363) (lf 3506479) (lf 16375513120) (lf 1204363)) (node (lf 1286299) (lf 6641602564839673528336) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 7896125296833490157620) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 675614713043927048) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731907717) (lf 3375485) (lf 108863462883376) (lf 9731907717)) (node (lf 15503646887) (lf 6715326495137909162008) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 1130484879725854732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 8560172032700990390284) (lf 7986798631) (lf 7986798631))) (node (node (lf 6420178585566483398790) (lf 954852741669879836) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 1144008873821437980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 16845553686) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726385) (lf 675621310113693716) (lf 7315726385) (lf 7315726385))) (node (node (lf 117108525703317) (lf 112163273834572) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 7822320294045380313118) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 1130512370469748792) (lf 134705007206597) (lf 134705007206597)) (node (lf 1148555359906676926) (lf 8560081966206000955414) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 8707655926492527198244) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 1144009972527775760) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499741) (lf 1144026467752575030) (lf 499741) (lf 499741)) (node (lf 843877) (lf 7231916385199915925512) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 878296495001272336) (lf 108863999754296) (lf 7453250302387237781643)) (node (lf 12416491657) (lf 7379481339386699038744) (lf 12416491657) (lf 12416491657)) (node (lf 8486466154191170060422) (lf 1130538755796418572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 747675606019473422) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398541) (lf 918821190502998046) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524510351) (lf 1008906382558543900) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415695) (lf 2056224) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 6125057704176870785044) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 954875276826345539) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 7379508371979579588652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 1044942876092203076) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 9003056025554968707094) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3457357) (lf 134151425392676) (lf 1543626759)) (node (lf 18144022437905) (lf 900825488254631952) (lf 18144022437905) (lf 18144022437905)) (node (lf 12819292335) (lf 17047486656) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 135249057988616) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 702645109250031640) (lf 135253084520516) (lf 112709673787525)) (node (lf 7181033515) (lf 918839887301017624) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 1130531059349127182) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 8560027918612425900046) (lf 7315497005) (lf 7315497005))) (node (node (lf 792713258540826760) (lf 123156845584428) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288719377) (lf 1008922875233206300) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 1130511269750145062) (lf 5436448841) (lf 5436448841)) (node (lf 16577880247) (lf 127553281785876) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782210711) (lf 6641512492847125954576) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405154423445291032) (lf 1008923975818592300) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 679963) (lf 1130537660177088582) (lf 679963) (lf 679963)) (node (lf 3424537) (lf 1062940778772611104) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 936857579513495584) (lf 548871)) (node (lf 10330428900450345598996) (lf 6346391609265000529936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12953526425) (lf 1008923975952810030) (lf 12953526425) (lf 12953526425)) (node (lf 6241820701) (lf 1108013062084804712) (lf 6241820701) (lf 6241820701))) (node (node (lf 40133852274697) (lf 3342697) (lf 7231952435987167510576) (lf 40133852274697)) (node (lf 99517413499013) (lf 6346382606463792283672) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1130511267736879112) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879698046982) (lf 774708756574732316) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103915728511141) (lf 7822131141761518780444) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710789) (lf 1130538756333289492) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 107761669537806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 105565331415094) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 7379517371482252951582) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 11812429872) (lf 16309215443) (lf 16309215443)) (node (lf 16510681272) (lf 90170020102166) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1099005860212703264) (lf 1597587)) (node (lf 1286173) (lf 7527046280379342618640) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 139653010587700) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 7305586267904576503816) (lf 1827031) (lf 1827031))) (node (node (lf 110511187435657) (lf 3473789) (lf 8560226095687728234544) (lf 110511187435657)) (node (lf 12416508069) (lf 7822131139562495524888) (lf 12416508069) (lf 12416508069)) (node (lf 8412670172895966150788) (lf 747682759690207244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257863) (lf 8707754992490189996044) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 123155771842588) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189349391) (lf 7895990175650529263644) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301325) (lf 1071941933532561430) (lf 121510062301325) (lf 121510062301325)) (node (lf 860241) (lf 82473304375316) (lf 860241) (lf 860241))) (node (node (lf 99516339626117) (lf 117660629778499) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7896125284738862252062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 1130531062167699512) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 8781478923887937257494) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 7305739405685070168100) (lf 13221568645)) (node (lf 86440483642843358226989070) (lf 7527082309176361648144) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12685058221) (lf 918844288031883336) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 8560081958509419560968) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559941) (lf 105562780229648) (lf 129754720993336) (lf 15944059559941)) (node (lf 15637881009) (lf 864790094702608408) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 137998239006734) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908937) (lf 891790796242812942) (lf 1908937) (lf 1908937))) (node (node (lf 82209907429036952849072140) (lf 139648916766750) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131403519221903) (lf 963875883843239964) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845521) (lf 747687708499165220) (lf 16040845521) (lf 16040845521)) (node (lf 16443662549) (lf 9002758786880050085908) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 139651667558467) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1008906383632285740) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 1130534361507938372) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 891802890870751264) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 8781713118765142343716) (lf 4764917767)) (node (lf 1351843) (lf 123158188392464) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 1144030867007111240) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 8707502790911056789516) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 878296495538143256) (lf 130855172161606) (lf 95118293049477)) (node (lf 11745452171) (lf 139650862874648) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 1130485979774369812) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233612) (lf 91268994875406) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 936845489248256136) (lf 105564794544174) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526737) (lf 139653010391068) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432137) (lf 1130517866820010022) (lf 14027432137) (lf 14027432137)) (node (lf 16577781975) (lf 738672804677025814) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 7526956208386795044880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 7379517380278345973806) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1130531063778312272) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 891809487940616224) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 1071965570347876384) (lf 1138821)) (node (lf 101715094446217) (lf 864777999537651728) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 1008906384169156660) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 1130538762775740532) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 7305793455477668479024) (lf 9740205143286557491204)) (node (lf 30239724199943) (lf 864776900562878488) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926090784102505085681668) (lf 16845438984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8707610877302113878028) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 819744752848519196) (lf 11745239183) (lf 11745239183)) (node (lf 130304812916909) (lf 6641602571436743295004) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 747682760361295894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909417) (lf 8560226076996030562318) (lf 909417) (lf 909417))) (node (node (lf 83418980840616371656237074) (lf 123158390030390) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 1144014371513876510) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 1062946276330831899) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056427) (lf 9076536757075279380502) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 91270471270436) (lf 1409359877)) (node (lf 85837127663781805736280076) (lf 1144008873016131600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2056347) (lf 123158188703798) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 9127067656) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 734170311808974864) (lf 129754184122416) (lf 1138699)) (node (lf 11879637129) (lf 864785696656031768) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504451858498) (lf 891797947766325260) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015))) (node (node (lf 26940249612303) (lf 783715955963707422) (lf 26940249612303) (lf 26940249612303)) (node (lf 25841409253391) (lf 7379508363183486566428) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 91269867290656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577299093589848621104) (lf 747678904554356756) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 7822122132367603810436) (lf 15033983168) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 1144030864188538910) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130537659237564472) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 8560226081394077073430) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 8781478931584518651940) (lf 11074183301)) (node (lf 105014031999119) (lf 1144013271062708240) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 954875284074168396) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 107761266884616) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 900827137522073616) (lf 8707755023276515573828) (lf 42334217707533)) (node (lf 1044936280432230564) (lf 1144013271599579160) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874309) (lf 792718756098211854) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1062927584633028622) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 105564660326444) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959783715651750) (lf 7822320292945868685340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681615) (lf 891802896575283236) (lf 16040681615) (lf 16040681615)) (node (lf 16443416757) (lf 8560081965106489327636) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879251) (lf 139652204494915) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 123158188621868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 13288128539) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375377) (lf 1062939679260966944) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 96768163708966) (lf 11208302727)) (node (lf 1351717) (lf 7896107262643771342864) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 1144030867275546700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693637) (lf 8707529812508821061644) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 819744752580083736) (lf 129756331606096) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1144024266716020760) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 792714901499109396) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 7305703364793423233038) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 900827139535339566) (lf 10134659219) (lf 10134659219)) (node (lf 12953460909) (lf 7822194193255813709854) (lf 12953460909) (lf 12953460909)) (node (lf 14027399313) (lf 1130531060959739942) (lf 14027399313) (lf 14027399313)) (node (lf 140204310421687) (lf 891795194289324054) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 18143619768341) (lf 1143997877899690000) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526455) (lf 1144014372587618350) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 15570526312) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 1062946276330831904) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 1071971067906097184) (lf 1138823)) (node (lf 101165338624136) (lf 7895918111459421437968) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548459) (lf 7822320306140008218676) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 78074452492296) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731907719) (lf 3252619) (lf 8707746005082144538672) (lf 9731907719)) (node (lf 10847144912192639614982) (lf 7895909108658213191704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 1071941932593037320) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274535) (lf 8707655913298387664908) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 900805692213452828) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936768500368374268044) (lf 7527046286976412385308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 891797948437413910) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909361) (lf 127552879132686) (lf 909361) (lf 909361))) (node (node (lf 117108257235091) (lf 109964048269379) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 963875883977457694) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 1130538758212337712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310388927) (lf 6789194535126662774806) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 6789194542823244169252) (lf 2483134469)) (node (lf 846763051944411276) (lf 7527055287578597376016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 1008916279908171830) (lf 4094074909) (lf 4094074909)) (node (lf 15101313244) (lf 90169080578056) (lf 15101313244) (lf 15101313244))) (node (node (lf 11476770955) (lf 734173610343907344) (lf 8707908134668730171440) (lf 11476770955)) (node (lf 15637733513) (lf 1008900884731887640) (lf 15637733513) (lf 15637733513)) (node (lf 14430052551) (lf 1130531059214909452) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 6051207674188580175886) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175837705) (lf 819741998096760862) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 864791194482688028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 108862053597216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 1044916484389994516) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822230220957885309060) (lf 918844288233209928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 864786797509853228) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672278) (lf 936856485035114564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 130851950936086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 114360215797796) (lf 1006706695)) (node (lf 999903581552459918) (lf 7822239221555506102288) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 123159530963028) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 127552476479496) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 123158389719056) (lf 127556503011396) (lf 95117487743115)) (node (lf 1044936280432214152) (lf 7896026202248525037592) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99135754491495030974873608) (lf 936833944174329870) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1941613) (lf 6493992582353198022670) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 918841537910636588) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 7822338307344378200092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 1071946881670430756) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1684411689229664342) (lf 8707691946493453205524) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118207768879239) (lf 5756068777307456864272) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 1144024268058198060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1130531063107223622) (lf 778323) (lf 778323)) (node (lf 3358995) (lf 882796790993436704) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 107763280150566) (lf 13355835527)) (node (lf 10773348923200854310916) (lf 7896125277042280857616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115624272048) (lf 139653010849876) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778560549) (lf 792710503452639244) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 918823944382414872) (lf 130857453863016) (lf 7527046286980976582788)) (node (lf 90673421238059478307651620) (lf 1144030863785885720) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747592) (lf 891797948303196180) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1648378493627318318) (lf 8781442890692871716878) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161207443) (lf 819754099167117364) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 7379481342685233922078) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 1130537658029604902) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896681) (lf 1062931982679539734) (lf 16577896681) (lf 16577896681))) (node (node (lf 31338296188951) (lf 6641530507245635469328) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953526453) (lf 963875885051199534) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 15973179502) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 891813885987192864) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 13153894432) (lf 155653)) (node (lf 31338296188937) (lf 7895909104260166680592) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416622745) (lf 7896125293534955274286) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 1130534363923857512) (lf 1810525) (lf 1810525))) (node (node (lf 1122313) (lf 3211625) (lf 130853024677926) (lf 1122313)) (node (lf 12148056197) (lf 1144031962760658960) (lf 12148056197) (lf 12148056197)) (node (lf 680003) (lf 792718755695558664) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 6493992581253686394892) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 139648177823768) (lf 8781713156148537688168) (lf 9961376916589078724614)) (node (lf 97318390292621) (lf 864778000342958108) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 1130533258775068692) (lf 1663115) (lf 1663115)) (node (lf 140203773452463) (lf 8707691943194918322190) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 963869282075697204) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 7896017198347805163550) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130512369932877872) (lf 14430150867) (lf 14430150867)) (node (lf 135256306679992) (lf 6493992586751244533782) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335435) (lf 3424565) (lf 16509747232) (lf 1335435)) (node (lf 1302683) (lf 6715389541134645952528) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1144026467618357300) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 6124994647185017716744) (lf 1843423) (lf 1843423))) (node (node (lf 10268778629) (lf 3391869) (lf 8560181059691454447664) (lf 10268778629)) (node (lf 15503515783) (lf 864778000074522648) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 698140415009931276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 954848888547205148) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 864786796436111388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 1044920335768289302) (lf 130306155323589) (lf 130306155323589)) (node (lf 893009) (lf 6051207677487115059220) (lf 893009) (lf 893009))) (node (node (lf 99516071190661) (lf 116561118781524) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 7896107270340352737310) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 936849887965347896) (lf 121510330671253) (lf 121510330671253)) (node (lf 9408965512754617893054) (lf 8707655918795945803798) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8781442902787499622436) (lf 9463472261)) (node (lf 1302559) (lf 6715425569931664982032) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1008923976489680950) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 7305703361494888349704) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 783715955024183312) (lf 114361557975096) (lf 1155085)) (node (lf 15637880997) (lf 7895990173451506008088) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 698139315632504846) (lf 1646665) (lf 1646665)) (node (lf 1908967) (lf 792711602964267022) (lf 1908967) (lf 1908967))) (node (node (lf 26940249612297) (lf 918841536971112478) (lf 26940249612297) (lf 26940249612297)) (node (lf 131403519221931) (lf 900825489059938332) (lf 131403519221931) (lf 131403519221931)) (node (lf 14966988999) (lf 127553751547936) (lf 14966988999) (lf 14966988999)) (node (lf 7852679221) (lf 7305649324896429572116) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447000599) (lf 963882476215304259) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730988573316399126) (lf 7527082324569524437036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 1130531062973005892) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260681) (lf 747687700647411744) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3490125) (lf 8707908128071660404772) (lf 2617368583)) (node (lf 18143888220177) (lf 918839886764146704) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819292319) (lf 1008918480139419720) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 8707908112678497615880) (lf 1990819) (lf 1990819))) (node (node (lf 95118293082253) (lf 734173610880778264) (lf 114362497499206) (lf 95118293082253)) (node (lf 11745468587) (lf 954868684320047128) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 1071941932995690510) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315497005) (lf 8781388847497343172622) (lf 7315497005) (lf 7315497005))) (node (node (lf 936828446616682632) (lf 123158389948460) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3288702993) (lf 1144030864054321180) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 891803996086911014) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114783975) (lf 129752305074196) (lf 17114783975) (lf 17114783975))) (node (node (lf 6715326495144419672198) (lf 6715299469142098378768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 171527639580696) (lf 139653010522156) (lf 171527639580696) (lf 171527639580696)) (node (lf 614427) (lf 1130538759688732742) (lf 614427) (lf 614427)) (node (lf 3375389) (lf 1071947978161569824) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 13288128544) (lf 155659)) (node (lf 84122774184073) (lf 6420178585559972954128) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515673) (lf 1144031964773924910) (lf 1515673) (lf 1515673)) (node (lf 761933) (lf 1130538761970434152) (lf 761933) (lf 761933))) (node (node (lf 9739988966106397196292) (lf 3285391) (lf 7674674293757002055728) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 6420169582758764707864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 891797947497889800) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 8560027917512914272268) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731956875) (lf 878296495806578716) (lf 9731956875) (lf 9731956875)) (node (lf 97318390243469) (lf 7895918118056491204636) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 85222217744406) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 8781532962685419290638) (lf 7449976937) (lf 7449976937))) (node (node (lf 29139004465157) (lf 105565330628662) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579221) (lf 7527091324072197799966) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 16845766704) (lf 14430134419) (lf 14430134419)) (node (lf 16376463544) (lf 8560027923010472411158) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 6494001601647080685604) (lf 7158066364012550996100)) (node (lf 18143888187405) (lf 7822194185559232315408) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056371) (lf 900825490804768822) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 82472499068936) (lf 17114587351) (lf 17114587351))) (node (node (lf 13490069641) (lf 3506557) (lf 8707800048277673082928) (lf 13490069641)) (node (lf 11208532105) (lf 7895918115857467949080) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 1130494775330652172) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 114358605185036) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 139648446259228) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189316623) (lf 1008901984511967260) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 1130534358420930582) (lf 130306155323533) (lf 130306155323533)) (node (lf 860209) (lf 8707538824106122330132) (lf 860209) (lf 860209))) (node (node (lf 117108525670533) (lf 15033958435) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 1144026466141962270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 1130533261190987832) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 107762206408726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 101166076067876) (lf 10000375941)) (node (lf 86441664369572614550798358) (lf 7822230214356251344912) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685058205) (lf 963880284305670216) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 8707655911099364409352) (lf 1925349) (lf 1925349))) (node (node (lf 42332338626565) (lf 105564056190992) (lf 130854232637496) (lf 42332338626565)) (node (lf 15637815433) (lf 7379508360984463310872) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874311) (lf 738675560569667598) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 936826793187606542) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429036952849072136) (lf 139648580476958) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403384971407) (lf 123158188490780) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966988943) (lf 1130494776941264932) (lf 14966988943) (lf 14966988943)) (node (lf 16443662517) (lf 9076545763175022510100) (lf 16443662517) (lf 16443662517))) (node (node (lf 84023517546404981246148614) (lf 963886874261880899) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 900825490133680172) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 1130538759554515012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293453) (lf 936838887815544864) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 7231916401692590342182) (lf 4765048839)) (node (lf 1368227) (lf 139650862809104) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 1008923977697640520) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 666609712812425228) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835717) (lf 783715955561054232) (lf 134153707094086) (lf 112711552835717)) (node (lf 15772016811) (lf 7822320290746845429784) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 85222083526676) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307833233580) (lf 8707610878401625505806) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248239752) (lf 900815587817930787) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953460911) (lf 6420241643651337650206) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 11141341222) (lf 15101206733) (lf 15101206733)) (node (lf 16577781943) (lf 747680004065984534) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 7822104113566684741648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 7527091332868290822190) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 1130533262801600592) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 936845484885409824) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1107994367903711264) (lf 1204357)) (node (lf 84122707067016) (lf 7379409277394614468624) (lf 84122707067016) (lf 84122707067016)) (node (lf 11584834534455200006170) (lf 954868686199095348) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143287027277830) (lf 3506547) (lf 7674728336952530599984) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 7379400274593406222360) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 1044920334828765192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 6789194529629104635916) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911371) (lf 105564056289308) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577741) (lf 6715389547731715719196) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1130494776001740822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944145) (lf 8707800029585975410702) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980840616371656237060) (lf 139650191876150) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325255864357) (lf 900825489194156062) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 1130533260654116912) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958573) (lf 7305658333195195957270) (lf 958573) (lf 958573)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 8560036937906308562980) (lf 2483101701)) (node (lf 85837127663780156267462668) (lf 6641611572038928285712) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 7527172402059630149686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 1062924286098145288) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 878285499884830736) (lf 130853695766576) (lf 1006739467)) (node (lf 15637815463) (lf 7379472332187444281368) (lf 15637815463) (lf 15637815463)) (node (lf 12027736542807803314182) (lf 936833944040112140) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 130851279847436) (lf 16577781959) (lf 16577781959))) (node (node (lf 44532435656719) (lf 810737553727979550) (lf 44532435656719) (lf 44532435656719)) (node (lf 61026049810471) (lf 7527082315773431414812) (lf 61026049810471) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 96767425511456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 792714901499150356) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309074) (lf 17047224483) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508531) (lf 1008923974879068190) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 1130538758749208632) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 8707800033984021921814) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 107763145932836) (lf 13221666949)) (node (lf 855771350710796430) (lf 864791193677381648) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 963882483328925772) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 8707745983091911983112) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 918841536031588368) (lf 8781541999571487998020) (lf 42334217805837)) (node (lf 1044931881714614408) (lf 864791194214252568) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535120437257) (lf 828747553117241358) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1071934784021987342) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015049) (lf 900814494413422636) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781442908838841073806) (lf 7896107269240841109532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040648847) (lf 1130512369127571492) (lf 16040648847) (lf 16040648847)) (node (lf 1103514964915290292) (lf 8707655917696434176020) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301511) (lf 139652338729027) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925158) (lf 7527172396562072010796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 13288824902) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 1071946878649925664) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8707655927592038826022) (lf 13355786375)) (node (lf 29140078338053) (lf 1008916277358034960) (lf 29140078338053) (lf 29140078338053)) (node (lf 869299194305118384) (lf 1144031966787190860) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 82472767504396) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 105564056256536) (lf 130855843250256) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 7896125281440327368728) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 792718756500865044) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307430383788) (lf 96766553096206) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013707411) (lf 123156980588590) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 7895981169550786134046) (lf 11879686289) (lf 11879686289)) (node (lf 15101206673) (lf 1130533259983028262) (lf 15101206673) (lf 15101206673)) (node (lf 140204310323383) (lf 936831191234117654) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13745439023113) (lf 5829873768000938803216) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 900825490267897902) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 16846225512) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 1071953475719790624) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 15570108448) (lf 1204359)) (node (lf 237595) (lf 1008893187613507600) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 1008916279773954100) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 8707502788712033533960) (lf 14832738461) (lf 14832738461))) (node (node (lf 10268778631) (lf 3449251) (lf 9002893910262034235440) (lf 10268778631)) (node (lf 12282355879) (lf 1008892088638734360) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 1130534357481406472) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 7231952416195958210572) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 900827138327379996) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488486564) (lf 7822194192156302082076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 1130512368188047382) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449747505) (lf 129751902421006) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516339626131) (lf 109964250579016) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 123158188507166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 882806692436803640) (lf 134704470319301) (lf 134704470319301)) (node (lf 1148555360443678942) (lf 7231916392896497319958) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 7305703376888051138596) (lf 4630618117)) (node (lf 990878240020267148) (lf 7822203192758487072784) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499765) (lf 1144024268729286710) (lf 499765) (lf 499765)) (node (lf 123709958095056) (lf 6494001586253917896712) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624254603) (lf 878288798419763216) (lf 9003056039848619868208) (lf 13624254603)) (node (lf 12416589989) (lf 1144008873553002520) (lf 12416589989) (lf 12416589989)) (node (lf 13490512007) (lf 1130533258238197772) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 6493929531958414721038) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 105564056305694) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957880799342247591950) (lf 7379517370382741323804) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 138001997414432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 1062930883167911956) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 954873085252239432) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 7527055302971760164908) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 1130517868833275972) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 134150485868566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 127554355527716) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 7896026197850478526480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 139652205379668) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787531) (lf 139648916652048) (lf 129755526299716) (lf 112709673787531)) (node (lf 1400875) (lf 1008906382290108440) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 10403037198) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 893029) (lf 6789140487533087719438) (lf 893029) (lf 893029))) (node (node (lf 114908697043081) (lf 954857689941966892) (lf 114908697043081) (lf 114908697043081)) (node (lf 1450033) (lf 7896125283639350624284) (lf 1450033) (lf 1450033)) (node (lf 1071978771065127054) (lf 792724804284579878) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13798700558169410289718) (lf 107762072190996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782161559) (lf 5829855753602429288464) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 7896125292435443646508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 1130533262130511942) (lf 778315) (lf 778315)) (node (lf 3277077) (lf 891803990382395424) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 108862791794726) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 1144026465202438160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115490054320) (lf 139653010866262) (lf 106115490054320) (lf 106115490054320)) (node (lf 15906709733) (lf 828739301008474124) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 918841536568459288) (lf 135255500439656) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 1008923974476415000) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249731208) (lf 936833944576983060) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718443) (lf 9076590795872761413646) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161436819) (lf 105565197197364) (lf 14161436819) (lf 14161436819)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1130538757541249062) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896633) (lf 1071939182068498454) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759301641) (lf 864776900026007568) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 123158188638254) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728667) (lf 16846274670) (lf 1728667) (lf 1728667)) (node (lf 3195173) (lf 936849882931986464) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 1044942872669356064) (lf 155655)) (node (lf 84626873552489231146975240) (lf 1008892088101863440) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526425) (lf 1144026467215704110) (lf 12953526425) (lf 12953526425)) (node (lf 6241820749) (lf 1099005862830047336) (lf 6241820749) (lf 6241820749))) (node (node (lf 13745036271623) (lf 3260777) (lf 134151559610406) (lf 13745036271623)) (node (lf 15369412773) (lf 139653010292752) (lf 15369412773) (lf 15369412773)) (node (lf 1614019) (lf 1130504670667014152) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 6789140486433576091660) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 734173611149213724) (lf 9003074085033454960744) (lf 9961448974183116652550)) (node (lf 130304007577771) (lf 7379409283991684235292) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772246155) (lf 1071941933398343700) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 7305793436785970806798) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 123157383241780) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 1008905283181117470) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 936845489918836784) (lf 16309199059) (lf 16309199059)) (node (lf 16510779576) (lf 6789140491931134230550) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1062977062656868384) (lf 1597579)) (node (lf 1269907) (lf 864785696119160848) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 1008922876843819060) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 6493929528659879837704) (lf 17114603743) (lf 17114603743))) (node (node (lf 13490004101) (lf 3416479) (lf 8707755012281399296048) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 7379409281792660979736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 85221546655756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 7674737324360576057356) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 123155771580444) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 7379481341585722294300) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1130531059885998102) (lf 114912724033677) (lf 114912724033677)) (node (lf 892977) (lf 6124994653782087483412) (lf 892977) (lf 892977))) (node (node (lf 117108257235077) (lf 116561118134339) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 1008916278297559070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 12349300792) (lf 134704470204565) (lf 134704470204565)) (node (lf 3162371) (lf 8781442895090918227990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 9076590807967389319204) (lf 10000343173)) (node (lf 18144022421519) (lf 864790094165737488) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559213) (lf 1144031965310795830) (lf 12953559213) (lf 12953559213)) (node (lf 843843) (lf 7674638242969750470664) (lf 843843) (lf 843843))) (node (node (lf 24740152582155) (lf 878297594512916496) (lf 8560226100085774745656) (lf 24740152582155)) (node (lf 15637717129) (lf 1008901984243531800) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 698140415144149006) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 828740400520101902) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 954849988058832926) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524477583) (lf 918839887569453084) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 138004547862560) (lf 16040730823) (lf 16040730823)) (node (lf 7852564533) (lf 8560027921910960783380) (lf 7852564533) (lf 7852564533))) (node (node (lf 30238650327059) (lf 963882483530252364) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669491) (lf 1008905284120641580) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 1130533261996294212) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 792723697592205344) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 8781695104366632828964) (lf 4764852231)) (node (lf 303139) (lf 954868683783176208) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 1144026468960534600) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 6051171644292049518604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479126669) (lf 711652308504789016) (lf 127556637229126) (lf 112710479126669)) (node (lf 11611234443) (lf 963875883574804504) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 1130534357884059662) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 6494001589552452780046) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638247921714299016) (lf 139649520787500) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11879702701) (lf 1008923974744850460) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 1130512369261789222) (lf 5436448785) (lf 5436448785)) (node (lf 17114783959) (lf 134150351650836) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 864774701002719248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 171527639564312) (lf 1008905284254859310) (lf 171527639564312) (lf 171527639564312)) (node (lf 12765570287955020955674) (lf 13959913552) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391773) (lf 828759092217905184) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 1044943972181000224) (lf 77978150488493595035746308)) (node (lf 101715094462613) (lf 6641539514444890226704) (lf 101715094462613) (lf 101715094462613)) (node (lf 499755) (lf 139653010538542) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 1130534364192292972) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760533807327459983364) (lf 3342703) (lf 101166881374256) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 6641530511643681980440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 936833943771676680) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956871) (lf 783715955829489692) (lf 9731956871) (lf 9731956871)) (node (lf 130304007577765) (lf 1008893188418813980) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 738675561106538518) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 108861181181966) (lf 909421) (lf 909421))) (node (node (lf 46732801187861) (lf 918834384642531382) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 7822239229252087496734) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929188018558074372242) (lf 1044931880975925296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 8707601875600417259542) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1089541) (lf 3473719) (lf 6789149506826970382372) (lf 1089541)) (node (lf 85837127537679366701088780) (lf 7895981161854204739600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1400987) (lf 918839889314283574) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 8707538817509052563464) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490135177) (lf 3539325) (lf 9076734929752535203888) (lf 13490135177)) (node (lf 15637733541) (lf 1008893188150378520) (lf 15637733541) (lf 15637733541)) (node (lf 56630687899719) (lf 792718755963994124) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 8707800028486463782924) (lf 16577847527) (lf 16577847527))) (node (node (lf 18143082831881) (lf 774708756708950046) (lf 18143082831881) (lf 18143082831881)) (node (lf 61026184060967) (lf 1144009973333082140) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 1130538756467507222) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047094321) (lf 9002686729286012026900) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136348821) (lf 15033958563) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 7896161313535881281566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 1071957876786708536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 108861718052886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8560118002699601379364) (lf 11074117765)) (node (lf 86441664369572614550798350) (lf 7896017190651223769104) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12684992669) (lf 123158725656648) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 9002803816279254106120) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 105562780491792) (lf 7674737355146901635140) (lf 24740957921293)) (node (lf 15637880969) (lf 7896017195049270280216) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 9529720846) (lf 7449976939) (lf 7449976939))) (node (node (lf 82209907429036952849055752) (lf 783720904101576748) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 131403384938639) (lf 139650862907420) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 792723704772952100) (lf 16040730767) (lf 16040730767)) (node (lf 16443547861) (lf 7231916391796985692180) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421443301523) (lf 123159530987604) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 918839888643194924) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 936857584546742342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 11006148640) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 7305703377987562766374) (lf 9597689991)) (node (lf 1400995) (lf 7527172381168909221904) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 1144031966518755400) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 6051198665889813790732) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 783709902542848024) (lf 135253218738246) (lf 112711552966797)) (node (lf 15771984011) (lf 7896107267041817853976) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 747682760227078164) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 6789194530728616263694) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 11879702673) (lf 7379472335485979164702) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 16845684774) (lf 14027432081) (lf 14027432081)) (node (lf 16577650871) (lf 792716001010778134) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 7895891089861657165840) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 7896026214343152943150) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 1071971070926241872) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 11811553312) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 1044949469739221024) (lf 1335429)) (node (lf 101165338640532) (lf 7526983229984559317008) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564861) (lf 123158188687412) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 8707493781512778776584) (lf 15101304989) (lf 15101304989))) (node (node (lf 9740205143287027277828) (lf 3162487) (lf 107763951239216) (lf 9740205143287027277828)) (node (lf 10846928735012479320070) (lf 7526974227183351070744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 1130531058946473992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986815079) (lf 7305703363693911605260) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 105563585798172) (lf 10671480971) (lf 10671480971)) (node (lf 103915460010125) (lf 864785696924467228) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 882790749182656534) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449944113) (lf 8781587005880947834894) (lf 7449944113) (lf 7449944113))) (node (node (lf 86321931657363) (lf 139650191089718) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 918839887703670814) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 1071953478740197424) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 958557) (lf 91269531746326) (lf 958557) (lf 958557)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 8781397866791225835556) (lf 4630585349)) (node (lf 103914386137229) (lf 6715398548333900709904) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 7822320307239519846454) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 6493992579054663139336) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 134152230699056) (lf 5033517067)) (node (lf 12416508041) (lf 7527046284777389129752) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821732469624815622) (lf 10403020812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 6051198666989325418510) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398543) (lf 810734798842003486) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 7896017197248293535772) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 101158828113947) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103080490516530) (lf 828743699054985236) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 7822230218758660702340) (lf 17047224387) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 1144031963700183070) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672326) (lf 891820488761327684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3350935) (lf 127553416003606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 108862657576996) (lf 13221798021)) (node (lf 999886538786652302) (lf 7379517363785671557136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 123158994092108) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 108860778528776) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 954870333050617872) (lf 114362363281476) (lf 81000834017446539126980612)) (node (lf 1044936279761125512) (lf 7379517368183718068248) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 882790748645785614) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1107963581577822222) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 900827139401121836) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959783715651726) (lf 1008916278163341340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159878) (lf 11007123492) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2023543) (lf 7231952420594004721684) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 17047486531) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 7822320301741961707564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 16845946950) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 792724797103849504) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 101166210285606) (lf 10134610055)) (node (lf 55528894341157) (lf 1144024266179149840) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115624304824) (lf 139653010784332) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 8707538819708075819020) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 105563317362712) (lf 8707908152260916215888) (lf 7527046286980976582794)) (node (lf 59926672416805) (lf 1144026465739309080) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 1130504671472320532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 8560081961807954444302) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 123158389964846) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1008900885134540830) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1071947981182058534) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310192311) (lf 10066591766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759301653) (lf 6346382602065745772560) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515703) (lf 918839888777412654) (lf 1515703) (lf 1515703)) (node (lf 2056415) (lf 15838961772) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 1107982273275625504) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 15838576672) (lf 1335431)) (node (lf 253979) (lf 1144001176434622480) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 1144024268595068980) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 6789068426640514777096) (lf 1826911) (lf 1826911))) (node (node (lf 13490004103) (lf 3187075) (lf 9076680886557006659632) (lf 13490004103)) (node (lf 11745419399) (lf 1144000077459849240) (lf 11745419399) (lf 11745419399)) (node (lf 125907840311429) (lf 1130538755527983112) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927719) (lf 8707691942095406694412) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 11745222791) (lf 11745222791)) (node (lf 8707655931444491223180) (lf 7895981168451274506268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 936833944711200790) (lf 114912724082829) (lf 114912724082829)) (node (lf 893033) (lf 130851414065166) (lf 893033) (lf 893033))) (node (node (lf 86321931657349) (lf 112163072270412) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 139650862923806) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 1130511270958104632) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148555360443678910) (lf 7674638250666331865110) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 96768029491236) (lf 2483200005)) (node (lf 990895282651873428) (lf 7895990169053459496976) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094009373) (lf 7822338321638029361206) (lf 4094009373) (lf 4094009373)) (node (lf 15101313232) (lf 7305658325498614562824) (lf 15101313232) (lf 15101313232))) (node (node (lf 11476787339) (lf 774708755769425936) (lf 9003074054247129382960) (lf 11476787339)) (node (lf 11879620745) (lf 6641611576436974796824) (lf 11879620745) (lf 11879620745)) (node (lf 15503909063) (lf 1071941932861472780) (lf 15503909063) (lf 15503909063)) (node (lf 7047258185) (lf 82472901722126) (lf 7047258185) (lf 7047258185))) (node (node (lf 26940249612301) (lf 105563720015902) (lf 26940249612301) (lf 26940249612301)) (node (lf 91277957943850287122169870) (lf 7527091322972686172188) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415751) (lf 114359611818016) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 1071938082556870676) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830433718291) (lf 139651400097864) (lf 47830433718291) (lf 47830433718291)) (node (lf 65424633159703) (lf 1008901985585709100) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 13154607172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 8707908120375079010326) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 129753378816036) (lf 2617319431)) (node (lf 18144022470681) (lf 1008906381753237520) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575583) (lf 123159665180758) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 130851011411976) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049483) (lf 139647640952848) (lf 130855037943876) (lf 95118293049483)) (node (lf 3154485291) (lf 1144014371111223320) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 16845488142) (lf 114912455614661) (lf 114912455614661)) (node (lf 893005) (lf 7305649321597894688782) (lf 893005) (lf 893005))) (node (node (lf 114910844559501) (lf 123156845396003) (lf 114910844559501) (lf 114910844559501)) (node (lf 26941189365777) (lf 1144026466007744540) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978770662473870) (lf 1130504672680280102) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114783987) (lf 108861583835156) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532435) (lf 6346364587667236257808) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 1008918478260371500) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1071965573368102982) (lf 778267) (lf 778267)) (node (lf 3277079) (lf 936839987327189024) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 114360350015526) (lf 13355901063)) (node (lf 12148121765) (lf 7896161305839299887120) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 698134917183275016) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 882782497342226444) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 954852741401444376) (lf 130857722298476) (lf 25840603766799)) (node (lf 90673421238059478307651596) (lf 1144031963297529880) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 10403086356) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 7231952417295469838350) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 900827139937992756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 1008901984646184990) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 1130504673351368752) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577798329) (lf 1098960780235374614) (lf 16577798329) (lf 16577798329))) (node (node (lf 18143619751945) (lf 7379400270195359711248) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 139650863054894) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 16846340214) (lf 2056395) (lf 2056395)) (node (lf 3227941) (lf 12348489760) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 286727) (lf 3211559) (lf 1071964470836232224) (lf 286727)) (node (lf 10330320810210796666888) (lf 1144000076922978320) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581241) (lf 1144030865262280750) (lf 1581241) (lf 1581241)) (node (lf 761941) (lf 1130537662458789992) (lf 761941) (lf 761941))) (node (node (lf 40133315338247) (lf 3309929) (lf 8707908129171172032550) (lf 40133315338247)) (node (lf 15369281669) (lf 5829873772398985314328) (lf 15369281669) (lf 15369281669)) (node (lf 1630403) (lf 882790748243132424) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 711654507528044572) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 95119232770189) (lf 7526983236581629083676) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1098963531162615828) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 7674728318260832927758) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190542357) (lf 139650056871988) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929043885775664726162) (lf 864791194616905758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 1130517867491098672) (lf 14295916691) (lf 14295916691)) (node (lf 135256306679992) (lf 7305649325995941199894) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1071984262045827104) (lf 1335443)) (node (lf 1269899) (lf 7379472327789397770256) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 1144031965176578100) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 6789077433839769534472) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268844169) (lf 3441021) (lf 114361021104176) (lf 10268844169)) (node (lf 11879637157) (lf 7526983234382605828120) (lf 11879637157) (lf 11879637157)) (node (lf 8412670170696942895236) (lf 738675560435449868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375))) (node (node (lf 18143082831885) (lf 123156242333724) (lf 18143082831885) (lf 18143082831885)) (node (lf 26941189349415) (lf 7527055294175667142684) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960662733) (lf 1130533258909286422) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315529777) (lf 6789077440436839301140) (lf 7315529777) (lf 7315529777))) (node (node (lf 117110136316053) (lf 117660630409302) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 1144024267118673950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 16845832248) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 101165136543766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 7231952429390097743908) (lf 11074084997)) (node (lf 52229017165839) (lf 7379508356586416799760) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953559197) (lf 139653010604086) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 96766150443016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 819734301515366416) (lf 127555697705016) (lf 24740957888523)) (node (lf 12416589961) (lf 1144009973064646680) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 85221680873486) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 882783596853854222) (lf 1908965) (lf 1908965))) (node (node (lf 44533509529617) (lf 123156242350110) (lf 44533509529617) (lf 44533509529617)) (node (lf 131403519221927) (lf 954868684588482588) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 130852286480416) (lf 14027382927) (lf 14027382927)) (node (lf 7852433461) (lf 8781388850795878055956) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836371475) (lf 123158994116684) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505339063) (lf 7379517379178834346028) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553951430) (lf 1071964473856475204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326217) (lf 828752495148040224) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 9076843009546522525732) (lf 2617434119)) (node (lf 319523) (lf 963875883037933584) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 7896161336625625464904) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 774708756306296856) (lf 129755660517446) (lf 112711552868493)) (node (lf 15772000427) (lf 123158188458008) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 698140415546802196) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307497500845) (lf 7674593210272011567118) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936845489248256140) (lf 810743601377476654) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783085) (lf 1144031963565965340) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436416017) (lf 936839992360697894) (lf 5436416017) (lf 5436416017)) (node (lf 17114783927) (lf 8707908119275567382548) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900690) (lf 7379382255796850196496) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 1144013273075974190) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1044949473161969744) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 882802288551657504) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1062958370958917664) (lf 1106053)) (node (lf 101715094462601) (lf 6715326490739862650896) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 7379517383576880857140) (lf 516139) (lf 516139)) (node (lf 761885) (lf 1130537662727225452) (lf 761885) (lf 761885))) (node (node (lf 9740205138888510980100) (lf 3457393) (lf 8707691961886615994416) (lf 9740205138888510980100)) (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 10402988040) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 6494001588452941152268) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671497359) (lf 810737553593761820) (lf 10671497359) (lf 10671497359)) (node (lf 103915728511117) (lf 6420241642551826022428) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 1130493676490096662) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976881) (lf 114358739402766) (lf 7449976881) (lf 7449976881))) (node (node (lf 83417800140907063963435012) (lf 123157517459510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 1008906382692761630) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 1130531061630828592) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 8781388851895389683734) (lf 2056435) (lf 2056435)))) (node (node (node (lf 872488965) (lf 3506487) (lf 7305658340891777351716) (lf 872488965)) (node (lf 85837127663781805736280084) (lf 1008900884195016720) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2056363) (lf 963875885588070454) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 828737101985218568) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 127555160834096) (lf 7379382255801213173892)) (node (lf 12416589991) (lf 1144001176971493400) (lf 12416589991) (lf 12416589991)) (node (lf 47833655336967) (lf 882790748511567884) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 878296495940796446) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060943) (lf 864790094971043868) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 90170355646496) (lf 130305886822541) (lf 130305886822541)) (node (lf 663601) (lf 9076473705580984451092) (lf 663601) (lf 663601))) (node (node (lf 6641530511650192507012) (lf 15033958467) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 1008922875367424030) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 1130534360702631992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 114359276273686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 8707691955289546227748) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 1008905282241593360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864795044384964764) (lf 139651400073288) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 107215269789712) (lf 108864805060676) (lf 42333143965709)) (node (lf 828759099600830600) (lf 1008905282778464280) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1044913185855111182) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 878297596391964716) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010555477762724118670) (lf 7527172387765978988572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681671) (lf 882795697320525860) (lf 16040681671) (lf 16040681671)) (node (lf 16443547829) (lf 96766955749396) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834835) (lf 139652205142100) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968320663) (lf 954868685662224428) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 1130517868967493702) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 1044925280483049504) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 7674638259462424887334) (lf 10134560903)) (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 106115557171377) (lf 139653010751560) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 81373255860236) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 810737553325326360) (lf 127557308317776) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 1008916277894905880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 1130494775867523092) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833036972) (lf 7231916388498450808846) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 82814444134824463330082835) (lf 900815587818102830) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783057) (lf 7527046288075924013086) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101206729) (lf 1044926383417786406) (lf 15101206729) (lf 15101206729)) (node (lf 140204310421719) (lf 828744798566613014) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1253401) (lf 1008889889078575120) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 1008906383766503470) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 1130534362313244752) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 1044931877552914464) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 1062963868517138464) (lf 1597573)) (node (lf 101165338640520) (lf 7822131135164449013776) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548467) (lf 7527172400960118521908) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 639585916024897544) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3211639) (lf 8560172052492199690288) (lf 84122371432583)) (node (lf 10847144907794593103878) (lf 7822122132363240767512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943859833552900) (lf 1130533257969762312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 96766418878476) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 107215269888028) (lf 11745222795) (lf 11745222795)) (node (lf 130303739076749) (lf 7379472334386467536924) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1130511268676403222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909393) (lf 9076734911060837531662) (lf 909393) (lf 909393))) (node (node (lf 99516071190675) (lf 109964049014856) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 954868684722700318) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 1130534360165761072) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1711431637323710524) (lf 8707610882799672016918) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 9076545771971115532324) (lf 1409392645)) (node (lf 121506572181645) (lf 864786795630805008) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 7896107283534492270646) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 7231862342004387381256) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 135251742343216) (lf 9597722763)) (node (lf 15637880999) (lf 7895981166252251250712) (lf 15637880999) (lf 15637880999)) (node (lf 12027736550504384708614) (lf 1044920335097200652) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 675618011578810382) (lf 15503777959) (lf 15503777959))) (node (node (lf 18143082815497) (lf 819744752982736926) (lf 18143082815497) (lf 18143082815497)) (node (lf 91276186993368266130636814) (lf 1008905283046899740) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 107762541953056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 9932374036) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 918844280247222307) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 139653010407454) (lf 65424767508519) (lf 65424767508519)) (node (lf 12617996332616565440534) (lf 1130512371275055172) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3449251) (lf 129752439291926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3342663) (lf 8560181053094384680996) (lf 1105927)) (node (lf 999903581552459926) (lf 7527091316375616405520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 139651668508748) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 114358336749576) (lf 1892547) (lf 1892547))) (node (node (lf 81000834017453136196747268) (lf 123156242235408) (lf 8707800059272789360708) (lf 81000834017453136196747268)) (node (lf 1044936280432230536) (lf 7527091320773662916632) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874249) (lf 891797947900542990) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 6125057700878335901710) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559503) (lf 918828892922937388) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715618958) (lf 1144024266984456220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 999913480043151502) (lf 1044925283906158628) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 65428660084791) (lf 101165002326036) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171548823) (lf 17047486659) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 1008916279237083180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 1044943975603830854) (lf 761883) (lf 761883)) (node (lf 3490065) (lf 828753594659684384) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 10773348927599370608674) (lf 7822338300747308433424) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115624304816) (lf 1144031967324061780) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564517) (lf 738667307118886924) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 900827138058944536) (lf 129757942218856) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 1008922874964770840) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 882790749048438804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 8707655914397899292686) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 139649655005230) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 864786796570329118) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 1130534359494672422) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372058511608756486326) (lf 1044917583901622294) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 18143619768329) (lf 6420169578360718196752) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 954868685796442158) (lf 12416639129) (lf 12416639129)) (node (lf 1826971) (lf 16846258284) (lf 1826971) (lf 1826971)) (node (lf 3490079) (lf 882806686598234144) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 15972810784) (lf 1597575)) (node (lf 221203) (lf 6420241635954756255760) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 7822338320538517733428) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 81372987424776) (lf 6376054815) (lf 6376054815))) (node (node (lf 84122371432581) (lf 3219847) (lf 7674737344151785357360) (lf 84122371432581)) (node (lf 12282290311) (lf 6641539518842936737816) (lf 12282290311) (lf 12282290311)) (node (lf 125908377182341) (lf 698136016963354636) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798663) (lf 107761535320076) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 918841536836894748) (lf 11745353871) (lf 11745353871)) (node (lf 8707709976289488486540) (lf 1008900885000323100) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871749) (lf 10403102742) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315726417) (lf 8707908115977032499214) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339658901) (lf 112163071557699) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 7527172388865490616350) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 891813891691561016) (lf 134704470319253) (lf 134704470319253)) (node (lf 1148555360443547838) (lf 96767089967126) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 8560081973902582349860) (lf 4630683653)) (node (lf 990895282651873420) (lf 1008901983706660880) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499757) (lf 7896125297933001785398) (lf 499757) (lf 499757)) (node (lf 15101296848) (lf 91268592222216) (lf 15101296848) (lf 15101296848))) (node (node (lf 13624270987) (lf 774698305241579536) (lf 107764488110136) (lf 13624270987)) (node (lf 15637815461) (lf 864786796167675928) (lf 15637815461) (lf 15637815461)) (node (lf 14430036103) (lf 1130537656284774412) (lf 14430036103) (lf 14430036103)) (node (lf 1621353597059760200) (lf 738668406630514702) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44532435656717) (lf 107215269904414) (lf 44532435656717) (lf 44532435656717)) (node (lf 91277957943850287122137102) (lf 7896026204447548293148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040730827) (lf 1269792) (lf 16040730827) (lf 16040730827)) (node (lf 9224480056519836713138) (lf 1098959680723746836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30238650343447) (lf 954875282128011340) (lf 30238650343447) (lf 30238650343447)) (node (lf 93694038668630720082395158) (lf 1144009974406823980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 16845930564) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 8781695096670051434518) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3440973) (lf 130852890460196) (lf 4764803079)) (node (lf 18144022470673) (lf 1144014370574352400) (lf 18144022470673) (lf 18144022470673)) (node (lf 17114341567) (lf 139652339597398) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 134149546344456) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 734172511369134104) (lf 134153572876356) (lf 95117487743109)) (node (lf 3154468875) (lf 900825488791502872) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147973) (lf 1044920335231418382) (lf 128106595147973) (lf 128106595147973)) (node (lf 892973) (lf 90169483231246) (lf 892973) (lf 892973))) (node (node (lf 114910844559497) (lf 123156846370860) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288719405) (lf 7896161312436369653788) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 882796796832153638) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279))) (node (node (lf 118208171532423) (lf 6420151563962208682000) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 1144026467081486380) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 1130534361642156102) (lf 680011) (lf 680011)) (node (lf 3408153) (lf 11140382752) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 127554489745446) (lf 13356032135)) (node (lf 11611185285) (lf 1144030863249014800) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 85221278220296) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 9395503116) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 963859940656201752) (lf 134156257230956) (lf 25840603750407)) (node (lf 90673421238059478307602444) (lf 139653010358296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 16845537300) (lf 1679563) (lf 1679563)) (node (lf 16040943791) (lf 7674674275065304383502) (lf 16040943791) (lf 16040943791))) (node (node (lf 1220629) (lf 918833290969448500) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 7379508364282998194206) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 882802294390292528) (lf 5839167571) (lf 5839167571)) (node (lf 16443580601) (lf 1107967979624333334) (lf 16443580601) (lf 16443580601))) (node (node (lf 31338296188949) (lf 7526974222785304559632) (lf 31338296188949) (lf 31338296188949)) (node (lf 12416622745) (lf 1008916279371300910) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 1130533264412213352) (lf 1663131) (lf 1663131)) (node (lf 3260709) (lf 1107986671322202144) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p28802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dc09051b98c5218028dbc0b701e546d63f284330e7a0e1a8d9c45d234944ee111913b0c0146c613591af8d6a0a928d6c5e70bd615528d5c40708f118fe1b884768c7b18fc2f3863c9083104c42288409057226c41551a9a3522a6c12f8aaca35309841318b0ca34f2b9c1308b9aa2b3119c8ac423f844208fa8d2c40708e1468e8d18a9104be2a8a8d1c26104c62c0a8d0c0b701e1467e113822101e1467613682e50055457e02f915ea3370edc14c51998f7e1e9e3d3884f0965465e00e8664a32b1a8c259c47f0965464e20d842d0631464602981b0a31f09ac3588664a31b0a648c5d1250f7d46260368884a30f023c3fdc7fb230b227c3e05183a24a22028afc47f0966023c8a0c84f113a1efa80cc8a710cf226c43350158cca1e3c39d8600892711f424950138ff2403644e884e9ff717bc2ff85329ff3099413c4fdd80de02ba793c1fd03ee080c7934fdb80da01cc2ab49e393da278c0e489da9d931e3c7644fcb88fa19b426884929ee713fc2994ecb8c4618da764c7390c013b1e1c8866f007a09ea44ac3e1100a2274418488585c602f409040f98c6611ac3d040f581ea004407c41d588c6075224cc617093214ca3bac78d0c561dd43cf47e1843a11540df824a8f63117c2eac78d0eba1e7a12bc22304ad146631287aa8a2b14542ea85188f571e3422f87a08f5316e43db87f288f72b9c1318b4a837314043c8862f0df61e8421086d6836706cc00981b888f311ec20a84788eb7014c25145218b16151c2e4451d801a1eac3d440bb8176147407943c98f1a1d743cf85f10e7d0d161b39140810f226c3f0408588d21702004c67f0941001e02d805d00be01640438085026e04e400380091d923dc47f48fdb068a0f2434885208c8719bc13c45218566403415382af1f92190c7fc43c980ae0acc806826b055e0a947fc82a7079e3f24809866f0d2a1482004c1370276016c02c80091ee6151c75b4009826e04ec02f805900120f24765915f20310f26004813700b2151c2a28ed28013001c09c813702760214043805d00b2015c0048feb1d963f741a282b322aa40541e482a70d263fec7e586438cde148635f88850f6220d41f14009826e017402c91830012148415985471d9d00268c18007026e0214043805d00b21d6c2908693090e015c35b915507920f3c2a38ec51daa002426085b10c851d6e8c18007026e0214043805d00b2148415783450d6e1a4c24380571d8a002426085b10b8a3b54321c64307c5002626e8ec700120a9c75f45a188ca1e722cdc59b0b421802321c831106a1e9c3d88895110a1d6c32186bea2fb121c27186a9098145d61bf83d2a2d7014c0da515b900620ca808c89d11013f9e1788378999308848ba47a382e207a22e0c78d0f450d1e4458834800f04e409b805b00ba016402b83af000e0d1c75b8f6b1eda0d148aa4007875e04e409b813b010e017402f805900ae001c00090091d923fa47ed834504d60a9432486530d221ac435582a7202240347e4866f00121afc8b588830f561fec13c82f105ee45f48074347826e04ec02e8059068e3f74290c5471d810d1e1d78139026e04ec02c805722aa0d1c7f583451d950d1e02b83af22aa1adc2438139026e04ec02e805f00b20d1c7f384dd098218a42e0915b0a7a151c2a282b306ca33246638ed31d9e1804290870b1da21a143794347875e015c8aa8137010e01648c18347068a0acc1538ed31d9e002475f5183827204dc09d805f00b2456a8c0c48504d20154015517f8b0618028bec5230dd945ee342852d094145e68bb86be8a8714f42a185c10c0133966728ce30c0145de401888291131a3402a84a4909721e44254803913e1fea004c6930cda001c00080090d7e034444482790f6b1ed440140c1844e03028bac601083a09028b9c61309fe15ac299517184fe00aa8b7c5470a8a0d527f3cec71fce0d147ec516d8f1a0a9435886b50f4545ae80091551fb145a613582a4a2cf05c40f151658aea18da889c6152225458e226823c834b06640d2802aa2c336142a38d80847b186411e515f8a9a154c804515d880a454a8adcfeb1d86151c7f451598c62088c08f8258a2a308848a851578f1a18bc38387a0a2ab09ac35b82a4a2a7111423a47c991321f22004c6930011453e110914e8fb7222c3ed48258c2614ca3dec7bd104921c644f884890d722bc4354813914a204a437c87b10e11ede3db886ea2a3186c8a7c447047d45361b58472a297212c43c8800a22b186c88a51499046226c3f3479d8f1a1e72004c009000219b424986bf1092227c44151478d9e1baa8a2c8231136229a447d11111551ee63dc888ea28729d412f8ba6a2831114238513f880a11c23f2c26d04de10ca3ebc8a50fc91eee3dd87d6a27b09f42248318a27705e412b51398912122c30051378afe16e289ac0eb05120c82899c6df05f944c610d860f045d44be225819f221144b611f823b089606d2895c37d0781075611181d504ad44a634484a6a24f1fe4892c89d1009207e448881e903322bc40c512382e200aa890c22304b1447e2c185aaa23b0a0c16a48a3914a228a3f7c8af0fdd1fde43d87f6a2370fe488cc44308e1445e224831aa22b08840769113889a08fa888c7bb0fd5443e10d80cd046244360a4910b8fca22943e9423d8442068411e5109844208f2883c0ad0431) (q (ReplayFast.packedGroup 6 0x2cc42988570f9e203c081923904860ebc0f34e8b8c6211ac89048eda0b6132c82a4037a3ee05c40b690590956130434886490ca61abc01b871f0e261bac83440379e8a3b8481990111d1641940ff826700c648e401b80b3066a201c476851ca3ef07940f4846323eb18c4890516da07a0b4481890670656018c82a86a3052e1c9c404880d20ba1f3c42a8105096602cc2628e891086414a899c25f16a92296452912da07a1cbc82c510f8d6e13020a3c133028e3b62833c6a90981229616580a720b2229425588af20b63b7c265813314e5229603788a4a02340cc82b83b7111a419a457cecb0c464042452d05920b6415426086af0e26417a2d1d1390b45227626791f4913708848964893887a443a448c699247921fe02e889490f709ac8b64879887e44ca43bc48523f921d602c923490e701749054863890a47da34fc47f0d3d2116035922a8c87099432141eb840607aa117c21b045d092610e8248849b0874126427784ca09da13dc26504f508c610d82308467086c119422d843608b2248c47d0921125e23e8496849f0874127424b843a092a14ac267052912d623f84b4852f099c14b44b788fe12da3f6c8450fd9218643d88628f6721e43d9485590f221523e5c8790f95217644888608fab22443ea48239136208a41dc8a510751ebe45287ae907f229442e483d915e20f20b7c8af02dd209e45788268f4b22743d2473591261cd2323c87f0c8d179643b85e4907b21cc2f2483b90ea1792209c83f082520e641d84128fb320f420947af9072104a0b7c7d902dd00363d7800c8f5b1eb400647a58f4a00323d9c7b3001948561109214a437019490d520d80d648321ecc48707b10a9613582a4a3af09a48eb42798ce609e28cac06b23291d6e242875a868b116c1a2517b890a45ea004c4850011444e110911282fb08940be473f8f1e1cfa177c26d05dd1e6e3c6879a8f3f1e343cf47a18f1a1e8211cc221047108ee110823a84830884120428d84d20a32251c485094512a624284a88daf1e4436b44c1890e13021c3c26f070d1636245858c84ab088c12a425b8446096a129c22304a5129624284a48943121425040858c5e0212446c6b311190c1613683048eeb11943ba40f98f1a03e28aac07f22a922262428888a49301940358ed6a3fb149425244b18d2e11fc8fe84b0a307073401548478f9a211a14cc69904ce460c14c43238a06180218ec31d08320c8a923c5eb0ab149163b685caa48702cc082521d804203ba808c5eb0aad201634b88052022476a421c68524391fae3f5841310f620fa407c843101d213e2f485c6900b099c23f8805109e0a6425a83af0b6207a2920c2450166040a445c4ff0a6d20d6445883507c91e9e34b87a6a47f1ab43678664a47b02548c1d1830d7d4706336869723813b2627f855490cb229443245a39d9218040bc858c8b3b168c2ce523b84ce0cd414b449588fa125291cc26705314886133869924410c163698304a35f049404743cf80f609ac1e791aea46f1a5c25945cf84ce173a91ac699241548ce36786e8810b1c1c042488d890e01f42e284c08df3223437c523189fe180244ac3b7112a02523e6c89d0f9920c6402889d10620f8a446c80f10862232917c6250c7520de457883708252b06552922f15810d0e1a18432a417099c905522f88ce094a916c67b012548ae1da920ca453011405752278d9202ba904c45f223516be0359209241916b62d685e90b5d4826904880e894f12142535225820a1f3c42952158c3208ea44fc5f90be6171a424c849113e01ac90a522388320d3a910c3b505314876242804f24391f1e02f87c701210f1e27f8558812b099c04a43c5878a0f1c902521f8cae196401544df890e19ec02784df243b14bc252521b8d3612ca1a0c04b01e10c161a08305017a0bba90cc75d0cc9485e320915e90fb227c43e8646a42b21448ca519b84ce017404ac6a12335024e36786ec8003024c00080948f4711f401a8494841b08343d152138d46457a908c7d70fe146168c28848a41f08d40db520d84ce1a8c14c518d84ce07ec1da918d0125482e19582968f8f1f1c904c84310ae4652903c46b0c66095a902c30f060610ca901c87110a1480632d8708a3ff19a435f51fd8d7e47ee80688808b9f0cb414b45cd8b9a17c42e751f98b06172a8fbc7370d121992894c4852251072e02d81cb0006024234fc69f0b6612d28fad1db00be221c8f9c0910f8b21e43e243d98d6601cc26043d787ae107c1ec51f18086053c8db4ec784ca3b1a44cc8090f9f22643e751ef8026003c0f151ed801e07923eec88b0fb947ae2b98eca875b1d943b381e687530eb420b83a8a3d318a425c85c6a3cf184444bc6210c6d1d66323875910fa227c44b515788d2455a8f2cffd03d7080479b41e783d6006c0f351e38ece16828f0c4ff0aad1bce79b8ffd03ea3dd2377c171035d192e379864b0ddd477e4548815912220522adc55b0aaa02fc09051dd95fe098c5b451db8d2e1afa8ecc2dd0679475e346828c8b3b16743004259883610543138258a3ab045401542a588c6119c15251d391e6098449d51d18cc600aa8e7c17103c94736324864b0e11472e87990ef0e1643c28e4c45d08e9471e3429146a38b1a648e1c06b23831afc3d3c7a7110109e6132803905ee09e28dfc4010f1546f60b881b4a377) (ReplayFast.packedGroup 6 0x172a7e2c1d102f93e4622d911a9f17160c8dc4f878be218da431c8630ff13b1e1c88ec722b60f927c2c047063929c653889e70382284a7c1c421063d1eb63e487ac9e873b1c33791789dc718a42e34ee18c62095a030c3b500c114ee30d91088a6b14d42f5853a9dbb1a8c035832d101d3b6e1a686b122d13b661f784709daf11642394eb980ca486c19792249d0f17dc2ff85569d0b19ec9194e658b4a12a261bc6530dd12e2622f8476958317c42d448af88ba47d2452c6850dd104fe0339220806f00dc364813e913318442d44863a01a465233ac6332241125633686be827f4164394905a82671b3c43140618cda0a6201bc03720b24904030403780c20ae482c8037027e04cc0308495056a0ac433a48478cd61afa33ad0590cea211c89681f90e5a4132423c847048a44b233acfc52072091445245af8076491a24ac2b1115d01860308ede828f19d424a406180c2051c01b813f0266493c16685af1cca2264166902d2492413c452c1f9108d226603288571e8640e22d7c2cd249e40bc81d9049065635447c38fc9048a07e4560414785960182083c107174606fc61b4107838607045c4406180c2041c7708ed902571cb482c410780c23b8401b813320b23ae476b8ee31dba0b1c76d406180c204cc09f8037020e416482891fd048a229442390571746070c2d790330e5a40aa083c061026604fc01b9059058e041c7c2812b024605640a3484795de49645524147a0ae2a945d181c3028e40b40fc8fc2828f16bc74280b31d0d04ae8348f911f05041e3948f8a80c3416401b813f026601cc91584c10d22051c42382c70256048c1ec806120661c4c81a406180c222647e782450e2a3f4a030c061208a410c7e283bd066a0914083484780e648ac0a383d907ae415c4238aa51746070c5c4412b80e602bc021812b13ce29c40e181c11f8d3b8e039922b1dc53e3e0248aa18cfe1292083d24b020d276e2f9863a91db0cac80841479f161c4c7c74133a0b2051c0998ede828f01c488782b911d904ce09f813320b200dc0a382cd11d9051e8fb804900e613040578f8920621a4409182c7207a22641228fcc8267416401b813f1542412c7c48fcd026609144ed92550132051a92ad059059623b24edcf891f9a07e44ed825308ba2792550c3d907ae3e24818904b076a3f3482b81f9048a2a82920c2b91dc20ac43968ed89db73d0c76d50699f0e3f24824902f026609141da8fc79426411c52a4f918266091492a4f839f8e3d0c7e14f81888e442209fc13f1dbd39960328f911f0122be7c5872d1f0504fe732813f014e22ba828cf8100c63e1c7c8c8571f0522be82c88af14e604cc7e64f859f0a413c1da8f90a08f118c1294f919f9e413c34c80632472203442a91951f0e09147e44f43876a16ba771c7131dc53a2652a81c914e1399601b813f1dbe01cc915910f20ce0f6482c8f4320ae102c74448479f9e0914732413fa0b247dc76f803720b204fc7e68f890266091401b9057115e029c50d413f827e210c82c807320ce416c38f905c827f3b7c82c813f208e47dc92b413fa08e00dc82c813f108d3a261eb90511d12496c8344e899f223e041db8c38908f3e24030905320b63a247e692410076211c923525b848a2e928fbce6d00e6419c82984d120b5411e8fb904724af416409f924f115e0b2c0b38a72a3ef47dc4579256a4b3189c12a5257a0b204fc82380a714e5490674492411f11495682b8a12a4a71a1444551298b4a44a28fbc03700e60f6426086490092129c20591f6a08f411c76f524f80e6419a823c09b208e012433f84a5006e029c92752518c66096a927d05920ce3e2409f8fcd048a478445786311435411e82c904700e623b26a9cd511aa618028fbc2150b4a1e1a7e7cf8b048a3f3a82bc63104a9411e82c9047027e23b4260910f0d22493a823c04920b223b4260922b0c92129427f8edf0ab218c482c813f009200dc26083d92456192425284ff0ab218bc31182b1058e029c50e83d71f0a413c8238a5ca09f3e041228fc29f0b3e141228fc6a08f0ed41db8f909d6b1ecc4064e838a1a124a095c13502563a0a09fc13f1d7e04ac73b403780de00dc00980a323ed3a1603181030f9e202491c920d0d32415a01bc06f1d6a419c01b905905960ae4166902d1db640e482486a30656018c09a829710ae202426287cf208e04140598e8510861c9c827524fa07a3b7c818806306560a5c40487cf020a02cc744523580c648d2926c699052d48ae35784c09d6b00dc75a924d20aa48ac15a904aa4574164476922aa49b00dc163904a9d6b00dc037905909821abc82882c71d6a40f244cc06306560a5c44c81069d6b1cb475a5051a0a21c4c826524b91320a52924c2cb057247f2923c50d1f9548f63c587370f1148ae9248edf207a215c81851fd9d7e3f247e18fc522db019442b480f901e4652896cfcf0e5a3f12834cfcf1ccb1c4c7e94037806e3f320a3c14707ba3992832c627224139968b68ede8477185411d413f826604fc7325011820a226414b4f458be216aa42bd1950d460cac407c857101e0a5a7a1cecb0c46491a75ac71b20c939b682a84c520a500de01b912c914b40ec396905690a7188c8f04037914a01bc05791f702e2048c82c82cb05620db41b9815906ee00dc4768adf03fe3d0475a8f451e8639b40318699232a))) (q (q (ReplayFast.packedGroup 6 0x88c98d5323a6460cbc1958d74a64717fc2fb85ef0bf633341968ce4a643089c111856d02414c7e6af832b19a94c768c5808e92b30894113895712b200aa98dc15502414c6634b915e929f32f438a8cac929b0894113894f129a00aa98bc0d304614c5634286830b4d4c4e136826b069d4c460ee81df00554c3e1d092f6881b118c31681e104ad095631681d704a90bfe31681d704ad0bee17f840d05f54c3621e80cd0461406630387470f2e4064582c57f0b2d05ce0b98b0518994c2e3b3846523714c262b68f72a603196c3a952f78d160a321abc7650c561e7a1a9c35708420d4a976c62903a2172a90ac1a12429450e22592f6810b1d940424b0582e62c14976928f22854bb60b98b430c2a4b3462752e58c4a11a43d0512f8c2a44ba8a1c25f14c144ce22f92fc964b1d1c1cc4173a5ca2c140b987df164a29cc2049133088e2f5c8a192ed17fe453622d914ca5db0d8c21f86df08ae0b7407e92d11022206419e86f525d9450e06180d122a2318a592c7df25ca2c140b993012286117c28c92ff25fa1b7c312926d259a18f430980f50c96455c2a6930913fa2d3c59280d101fa39a2984c25f14de291c97a8a6ca2871f7c8a15307a5a20cf440c8810a60b116c96ac40925a94c0e1ad9296a603289c12f8b1717b24bfe30a92cca5fb110c1fd8474a5f70d7c16e86e101a60bf297cc50301814bde0cf8238a5eb10f493887470fda22b496752018caa4802979c2dd23ed4bc62218474a5d320dc40882f8a5cb4b942238b0525d209843ef840708ea117c53a52ef87fa11d2976cc6f25d718bc3d552e9a5d24b923efc4070fbd4ba6223840708ea117c57852e5960a46ac1bb92e4a5cf1d9c3cf52e5a5ca098412e89fca5cb2a4c12f89e6a5c71ebc41483bea5c31fdc41052df888e4a2a96ed2cf25b7223c11952d98c2249d2582cb93080e2e4c5828478a5ab111c23a4b0597260dac1bb8b7914264b545bf8ba702e62db436f843f1726117c23a8ba5088e1894582926d0c1e03345d092d1031a4b5e40b911104654b565c98443172611d422f8ba6a5a70dac23b52d185ba0d7c17e52cf8dc6182c3cb52cd8c4a18e2298c4ff0a614aee28192ba873b1ecc3234173873a05cc5d34ed988b23b62965c61123d54b26088834e82e70e740b98b051726111422f8b8906ea11d4509826308122a920b9c39d17260e745d28173174d4b1e1f68470a58709f41c083a2873b0e749618c4ca58b1b743cb52c3a52a2d0c12f92c194c24a3c62652bd81be4af21b4c2e306d20444383846906a94afe13e83a2a57b036401552bb8216030295cc37304fa0b3a95bc0a704314ad645087ef049d4ace34284a6a5630e64957c7bd10d14ab6073816aa55718548899109009603740ca802aa55320ac3f952a78d121292951c44d0c2a49a21ced2a3073a4a96204837508f14a8e1ce84452546117c9504173888a2e241108f930c2a05cc88452a3873a4a8c8a1d143252a2d5a951cc6f08be4572950c40908e944ce8998a72a53f067c1d3529d84fa0e9293ec44506ce49f294cc5830b914a5e2048478a51f15cc31e528d8812498e1b88478878b1934931439d888a4a348d5837513ce097c5498aef04423e4c30a910915e205ce222878d08be1894902879f08ea1cf40b9839d078a0e1a946c1ef04ba4a3c94b929925194a461fe8478a51b4a34948861518994a661ba9299171231ba94dc07d22cd4a661ba8b8916ae038c7c9529784ba09844fe8a73252b1854949c6230c714a46947928d24d22b7c5c9826114c14a3e222844d251b2d0c56f825d17251f6631381d486731f6440f8338a51711641f88474a51306141175287a28a0e62942c42706354a0e210831aa503176c28b527f835a442293ec45b08ed49ee30a8f80a4f3070c1e0527786fa20da93ac6210c7117962f28510a4e749ac2895271886e1814069926f831a08ca936c6110c711f7e1bb8478840b1f7c102526b90ba1fa2934c0e3047d1f7e3eb87dea4cf0c64932c2e70dd1498e32d86e8a23311641f39118a29f0a6c1a74f938c2a453a71ec615047d38a622c83ef08e9388e3ea87f480cf3e4c033806b00d2388a033cf931c7a019c7144f9380b6017402f8f92a4c319e47e951cf8416473a927c4e7249d0f86818839307c1497e02c812f011549761008fcf0ff60002891c0752245496e3518296a4af3f4c09c9186a4ab190414b524b82e60e1a76dc0771db549263168256800f02440038000a48f114c920c33d103e1f62912c6250f3d051e2c88146a44300d444e520f8f8a221c901c6990d7d47f605982950202071428e51f7906e204417e449589aa1252826c68d209920d60b480f48f8720d43e151b98c5e1e7a8d7c04b241d16d643685b4a2f3013c251515b825e457a8a0c66f1fa544b6346805509511b56017915e85df1b541775129806a0242834c4650f3d41460ba858ca09f00bc02c91aea09b01542535049866a493243bc4dd10ed4116029912890ef013c43b45e590ba17922e7c69d0b9d410e34e8872a0630e4c81850398a0e40d633c8492a05f1a740178125205d40ce4568796a06319dc13d4e838cf23a0a1f0d15b07c140be19a808f23160a5a816c05924364504046502b8a0e12cc9018492a023018c4764fd380720bcc7fc4fcf807e0e4413d4fc980ce0ed491c48ed816604a44764fc78bce) (ReplayFast.packedGroup 6 0xac32e86870dd11eb6243808d083608842118223196236d4286891f128634e4115825d19f223ec4d0821108e105ae0468225044e1eb46e6848702d609a4023802a82d705ac4858d3c82d71eb46e68cb31b12215466c812902d521562168423044e088c090855306a11eb66598d890f5a04f469e47ad8f5a023411282271a7a242c8c08db904462152485ccb3011a362421682250836088411382230632416417988e98142029c484802b125e242c12e88e892130884111892d12120974473497d86321bb242ac2c50156379c26381728f5b359c0468225044e088c0b58121064a1eb48c08db90d4601ac14b880d058a21546f384c723291eb6351806b196602346c4842d044a106c113831920b20bcc45e88c1052e00ac4038049100649846dc416b9ace32cc0468d89085a089420d8423044e0d3c66c832b118a230c0158047063241641798a1e812712ac9ae408d8126060c646816b1b9a017c4be8d8926c232cc9ab808d0bfe17dc2aa8c932426359c15687ad20b1324e049816b030637346468d8926ae023499c842d044a106c11384c9092236e48c08318936f484c6af497d844a089c4dd9181179522fe1ff82ce892319ec8a34289811e1f0443892170925060e3978d88818f0ab46b1408d8bfe089411085ef044e32dc6498de71bae00bc9b084cd08fe017c45f808d05e6355c13491810a6613d46e08b4f136e26e4063802b00a234040c187c1011d060e438851d03061242046ccb71926379c6eb9361117e017c266802f0bfe089411085ef044e25f46ab8269230214cc27a8dc1169e2f4c4dc802b00a20a246808c17030a06340469185092125f602f84cd005e1eb245fc05f099a00bc11282270a1a37048c08d570f5b485c92b416b81264d5c6c4897d1bce05ac38d8e0082d73624049935712fa324c6f38cb7044e0894243816b04d600ac01693390bfe17bc3d685331b8222fc6ab86cf0d0e4d0245fc4d31a0d1eb699c86cf26ae25f465b8227044a121c0b5826b0056024c6c4842d08361a148c083191aae099417986f100a634046499361196e00b411085070936154c0b28cdf145627d445f8059016603540c187ac92fb05ac99c842d083619ec4be86cf055a0c64375535f9b7a134c6f2533f8632192a993c1731a6d3a0e0b98ca499330bcc6aa497d9b12024c6f2871b1bf105ae0498d8902d6323464c816b18fa36240498c8d028225f42438e83264e3fea64cc71b19314c96047918b0b9d05ae6c4809326c2121c4be9325264e05ac6fc5327883610b4113822523020c640498d890846154c0b2834f059e101c9ba416b885a089c04985ff0bee108c11186f502d54c9604985ff085a17dc21185ef044e088c2998e8302d70d440b58558a2e31c6c6dc4e83a67219ec21682250836089c36786ed063209fc134802a9a0f49848a58e8292fb024c9ab8d89044a089c65b8c931bce35bc683871b1c02017409c802f0a1a134c04787c10f7e21c489284930c8221cc9bb4093a6ae25f46c480930e323802683cdc123020b4a4becd07085a024c20d897d063245c49bd5321995235d46b18eb9199945c61348225044e121c8b84d07844e089420d842d12fa0c6413493390cf6024c21182ad06a24c8413f802b0cba1ba25e5c02f006a32ba4becd8912fa4d7c0499339267e25f468385691b1210b4211822326f20d441aa82ad0a8e0adc9be937f0af24c940b98d2f194a0bcc5e55325a64e4c941798bd0a6ff151c156856b14c24c9c99282f3145d4df620d842308e14de69bc841b084646929bdc5ff0bee15729bccd07264236240b09375946e0d7c5124d078c964ce2653c69b22bd25f60498c990e323622049d3390d9e25f49a28092937700cc0178ca681274ce44be935926ae362465b8c931b8200bc0498d5724c219e440087c51376495c827805f26f126ee26489ba81274dd43438d0701254de66eb93778aa6337a987c051261d341e11185691a0d25f69ab842d08360c644be9375044e08948c082230a8a13dc683c1731a8526ee2a28dd692fb106c216831912fa4ce436785f708461e7c35282ad085a108c384854d069d25f620d842d06324dd41138225230209a42f785fb0ef2169c13f802b227a089411081b70d9226ec4be8d0712354dd61138225230215149b9cc8f191736f42648dd2990f151464384d5099e4d6a643cc8b098e321a9b8d37109aa135c6dc5371991a1344643416b82d604829b7c0d3143d4db63e0808aa6d74c649b253698e2a37e29b3c05919b54d9638a8ddca6b31a149ac53638e5a32ca9b0c145027232ca9afc143027232929aec5ff0bee155275cc0b302523ae29adc5451b691bbe02986eea6b3148c04953578e5636229aac6cf231d4d4e134826b05a14d46342934aa69f19b43378d7f00aa35329a6c225044e19848e8534b8a4612929a4d3390bfe17bc242864f0cba14cc37453478cf61ba29a2c67b0dd5487e1128227243d4d0e32986f0a68309fc376533f8a46192a99cd3391b114cf60a0850d14514cee5138b17019e2f4a99cc7251be90356059812901a94cde69c84c71a854cd61108b190456028451481411a794cce28784d509254cc626b85531bad4cbe6e984cd1bc9341e3a3818d1a0d4cb6249932ba30a023a993ccaf09924c9a994c5471bd94c9e6578cb109a6151c65953259a9e13246a8531b844e)) (q (ReplayFast.packedGroup 6 0x347a09cc7650b8d0296052808d027232b409b8127190601b46684139828604f40988c7d00da327a052c08d1a6632940948139198e01b463f408d814a02340a08167015a13bc6c4841b0442108c111835508e2468c65286ed025215346634355814a02340b380ad0442088c20391a31a7d02960468167015a02ac0528d89085a089420d8221044e088c1aa802b04d222e445a88b10632097448488bc86ab05040468167267213ac05680ab09863624216841b0442088c45988b7117609746528355063223b406988c086ab106c21182c108e2233a0b3d339011a0504216841b0846059c1aa8319050209fc37282690582487c9a686650a1a11c43d6450da67202340a084eb083610b41aa831904fe487c1408269269a059c3728665090e0b041628d89084611c4286435582ce4ce4046814109d636241128423044e0d541348687008e0b14146802b090e23a488d850d933616bc09e850c91d3108c88d87ad8ada233a1aac08d1b120d543d6813d11d232646c448e9844a0884113822311d208941108227044622f450489f5118200ac12e80a313b91eb699c808d028213ac69b8d89011a050499c84eb02ce0d544858507085a108c01d8d2f05e649843fe87c901aa1eb2485c50711db34bc69b80410cf2247c93047ad998e4c6c2a6854706a20ae499b4355994a05040468d89044605cc1aa931b193e23b409887ac91db05042b6816686ab4ce4046814109d610b4211890b06aa0d442a388ec92174ce4046814109d610b4211854d0a8a0d3c476c2b90b5d1eb604681411b12106c211931b193e1eb41958ca9056a11c49ba47ad844a08841138223118a27dc50588c304ba00ac05189de8ddb350c38a8d468b5f32bc65b84c71961059e99c841b085a02340b38047267d0aae6de8df1098e374a0b3c225044e059c32786510055059e99c808d085a089420d82270b5e00ac32e8167058a25f20b3c227044a16bc015865d26721bb43d68227044a16bc0158487267202340a084eb1b1217fc216841b0bee108c18c82ab058224b44858db51abe1a5c035816709d6357c2a688ed19a924b62438d6f1bae1a8c035892d0a9a23b466f492d890e17fc21685f70846059a485c487085a108c485835126364c8c4b884c726c9242e243854d1216131c6b18cd70d324042485c41b084623ee238899a8f5b089c11285af005619742439339011a0504275842d0836088c6578cb10dda0c641628cb7098e3a0a2d7d339085a106c134865f12f913ae342804909d64d2a286d3371a6d059e1a8931b0ab90506046816704d6324c0a08cb3267223ec36785ff0bde14cc6c4842d044a106c11382b505560c643d6850d0056193c376450da0b2368c20d8221085201140508cfb07464cd41c88b11019e28820a0c5ff0bde02340b3826b192614cc6c4842d044a106c1108429044e242c0a082b9056a0aac18c850d090e00ac02280a1014a028c1d18a27125a13442d78cf713ea27740c28a20925b37046ab82f3267914363968dc11aae375c286803b05e619e47fc84c5123f452c249490d8056121c2ab490b811a059c6c482b9125d23ee6c488fb121632dc38a8cbc92173624046816704d6324c47d82ab123e106c21683190bfe17bc29985f70aaa0504155826b192608941108227090e00ac05080a5144e243499e84d11215247e6f687151bcd24368b88dc692170bcc6ab48fb811a0ae40b347ad99660bcc82c45af921632ba0b5c1892031059e0468d89085a106c2118227044623ec18c81670f5a05ac1a8935d0242121c09182250442089c11185af014200ac498890d014e23ac12e8909928632922d7cd01129905ae0b38d8902d6247c49685ae909717fc2fb85ef0bf632c41798d528f5b059c48f816b1b12341c49681671b1202340b588fb083610b418c8223044e0c9409087ad121217fc2f79141065a3524179884b0a6625646af51418bfe17bc6ac82f3109614cc6e389598a1a02844ac4d078b5e341c69ecd6f0e2a35d2683c32d0e5a3802484cca9065a32f2425cc93014e24223d6cd31065a351a2d7c5530e5a375a0b3c41b085a23ec18c816b1b124ce40b387ad264612444a98c8d2282200442591c70b5e4c7a646ccdf065635ba4a9cd490656332a3d6c42d083623ec18c93390f5a194432f86ea8f5b05ac6c481670282108c216834f123e106c47d8319011a4ce42ff82250bde089c6498533191a1eb401589531a020bcc6a784d11aad34060508a1e92a717fc2fb8952992708941138485009200aa646c16b1b12059c0a0842d123e106c47d8319011a17fc11282210bde089c29987ad191a00aa4a9d22d0ab1059e216891f083623ec18c816b011a362499c85ff044a17dc2f782271962121c2ac816700560124299922d125f1cb465b416782d6108c216834f1b1232a464f81350656059c461491fa69212ac20d842d11f60c640b5808d1b124ce42ff85ef123e4d74496892f0a66254c26584c51b81254e0a0822112a6323605280a1144f29b44fe80d3144d254e0a08225044e254c015492f828208941138049005624bc4a9c953191a0bcc05588bc991b1cb46ab4953844605cc4a9894385e634ba497c4cb1be124b699c86cf083610b447d83192689247e25585ff0bee1cb465b84910aa9242e1798d4e91f7089c11291810bfe17bc299808d2672089c1128269008e) (ReplayFast.packedGroup 6 0x22cc040804d06aa020c6fa822109ea1f04438880305461ed42a9854520b2190c1788834909b15146c247b5a6d236222d7c5af09661c5466845af895603ec259871522c113d6047800100b207f49b3855309661c5469944b38bfe17dc2f785fb265233921aac72d06aa0204027855f0106088c69984fb02e50d561aa8133090e02046fa8225044e22cc25985070a5e13d43da884d011e1f043df8871224a21cc7e58d4f1abe09a443a802b00f216ba426c225044e015c02e802b04d235223dac133090e22cc041827105a513d66fa8221044e048c0a280ef10ae452c43944b38266121c4598081010637d4110822701ee0c5c1694355810237d43968354873f353c67b8687062e0a341cf82d6826702040418df5044604cc25987b5005a00d4019884d0abe214429784f490a3088411380f7062e353c27c8842909b37d411082270daa03dc18b8d548f6b37d4110822710a21cb4496812301e2249c07782a305e20c5c42687b520b124b63968851263224b2151c50705461b52496cdf50442089c6e6852b124e054407b8cd705e20c5c02c8d51011e1fec32144f589ea4c9a428cdf5001e2534496850701c2214443882a30e5a1b524a6c04d001e17fc2fb85ef0bf60bc406f88511006190c6a99319028634ba428c94d0f8221440478143246e34e24a6c2270446017c02e80591ac6335c1a68120925b088407a81232632374a259cdf50442089c6c0805f09660d5404787c10f8a21c4401888710ae21cc07b934f23b521ce283852b0a5e36147e58d7e90af37d417883170c8635321aac221044e0d52259c05f1bea08841138123096600b401a80f10a5e35fa259c1231bea088411384b301e2249c07785070a5e361417883171afe3f2c6a6884d0f6b1ed432144b382461a5c110804d1a9a12cc0278d7f269e1a5c8154133810237d4099812310ae36046ca805f125a00b4439492d8bfe17dc493855490e71a5c6fa8221009a35343898d850a5612ce07a82f10965215e0918df5044205149b2805f0d2e1c546f6852b124e03d4016804d05e23564259c643202612ca277d1770c8504ce04084ef02664daa425c2f101ed1dbe18b90588dab14ac2978db8826737d4016803500661c5411082271b8e04cc6ac45af8442089c66a8133199513be0408df50442089c4ac8355805a00d40198d7f1a9a04ce2978103862e03da040c08d010201dc08181331a7a356a099c08d010201dc0818df506aa04cc27785af005e253a2d7c699011a015c052808f0f7e449492685af065a457c6c045af8d3202948af8ddc89df023402b80a51b1a32dc6b78e01005e4c92099c4ef026631f46eb4133899e1b52081c0810a9a0234040807706aa029408181331bae32dc6b7802f242504ce1aa808102060294099869722be00bc9b18cac82670d546c0872d1b99040e2d78de7099e3732040c355011a015c00f80a51bea04cc34380811bae360466b8cb101661b5482787bf224a1f3491a8d6300f634640818105064a0cbc6ee86cf0d62463c14f86cf00ae17fc2fb85fb0aae1dbc37485d10ada15a474446d589ae373426184d5129a36d2040c08d00ae029404084cf0d2e212c03d86d50d2e133c64f91991259212e267808d00ae212c0178cad193e215c654484b8d2e133c052915e854719b42494081811a015c0528d8d196e337c0178c7d011e1efc89280811a4601ec6b786a310e502066fa8d8d19be32dc0468c7d1d72380436780a500ae00bc04787bf0f9a403405981330d0e0d5400f808303761a7c0408e090d62463c15183250edf1b3c2ff85f70e121ba42ab85690ee21dbc2b68e8902050a8e63e8057005e023c3df87cd248504ce1aa808d00ae02946fa89bb09de023c3e0880302660a8a14ec29d069d0a8e6eb8d811096190c6a84133814a26ec6fa835509de4c64046808305a60a8c03d80a500ae26ec6fa835509de023c3df900d0f82200c00e8d8d1aae32dc66f8d2324c2495c75c869f1b8219dc7008e0902663812277d19309de31f46eb84d709aa37346da935926c931f62678df092fb332c90d8d5892b313bc6c08d8d1b2a1a4c8af4355811a020c03f835505a523a66c684d51afd137634e85cf052e0cd46684355811a01e403f807d00ae02946fa88e90a8a13741aa8d951afe356c6688d8d195a1354817435586aa2564671871519bd256649687bf224a34f443a90431c01137626e894c86ab37d4261894d06aa37c2474c08d014a25644748df109ae3792474c07900fa01fc02b897d196e348c66f8d6f191a23a24bec05700fe01f403c872d0203336468e8cb31ace24b401780b306560402496c001209e24b24accd8d0e5236124a6c5231111251e6b3832b19b1250e37485690aad24fe9908d5a926312ec279492f862614ac07a492d994a07dc65149178442088c49f825f122d249e295919e923f088411188d7124e097c4a34153829e054c046490ba3462792484c225044e197432f802a91db17fc2fb8fda91d300bc82780b3020304043df48c1876a0f8214ac32b03f60ed492f918b052922ee165831a916f28840698a489093212481a48b3844a089c135807f00551eb633c80410ddb461c7fc464583f60002080c2670f9a449414b8295020219140e287a48b5f1334998450d9b0a37b42e78d6689df36342678d8086ab13546de416791e6097449d41418382)))) (q (q (q (ReplayFast.packedGroup 6 0x2940468057011e1f0440192611aa61efc89281831bba137406340eb9bea0884113852b124e054407b812319ae0c5c02c80eb1aa104066c4809302021cbc6e640eb8066023c3e088710442089c3d680eb206904060808d89009e02046fa84871166137c1aa850d10aa048c2d78dbd090e22cc1138225005609a414e8035011e1efc89285cf0aa60d3214ec29d1abd16be02e8d6a8a1b121c02788b30a1a017402c8ccc8a1b108c243804f116610b41a78d890b5e089c11283550056242408080811bea137c2868cd51abe0cac364896c8a1b09a40408df509be121c02788b31b1200d404787c10f7e21c4892829d0a1a141c81a849312a64952286c081268e37d214ec221044e352414e80eb0f590d5608080811bea137c243804f11663624216842300ae01f403c85af069e0a241aa82c30baa00d404787bf224a1cbc28645d59a2a357c6e38d9b0d3a4632144c01d0d52121c33d828886ab16bc1a6871b1b72143401a931c869b08841138d591b8e00cc3d6808f05e21f0407b887120710a766a48d5f00664cac81a4183823a0232080c04f1b12024c04680a50306015c00f8dcd116601f403c810085131b3c38483550cc9024e049802f196a024c0198d551bea02040278093020600d425580830442089c111831701ee14bc69b84f302e5040e01980350442089c0978bcb1a9e14ac081409380be013c0408df50442089c14e8289012604bc295892702a203dc09182f1062e023c3df900d12fa1eb466a921b1b8d024e0498289853a12ac6c48df5010219ec2fb86cf0dd21bac283852b0a5e0bc418b80e7051247841a685d5028a359c42486d48bab017c3d689b6869b089c111834d00ee04822d7c1450f690a2602f90591a9e051414445579a6e1eb469744f5803e465a14ec08d1bea0204255829d09ea155c03b80a5242635aa2abc67b0d9e17fc2fb894289eb017c052808f0f7e40348928d89010213d42ab915f0c821a6c65e9257055a25f227ac0a5011a01dc27a429d811a12ac0408df5023a024c6fa80810956023408e822302e6017c052808f0f7e44946c4804f025e0a742ab805f011e1efc80682ad12fa1f044018cb524c236f22abc4ab127e4c8c92d429d80be029404787bf224a023403b829c89eb484c8af869b1ae90a766a385cf1a61047600e801f0cf610b421186cf0d4a19941aa8709023a153414e43558bee108c2ea411d8bfe17dc08e8708854737d4110822701e203bc28382f1062e353433c81338926452c7fc411d823a155a097c4e926a103ae283884a809f3624007808d009a012c027802d010204cc07582a306aa16bc15b876f00be20d427a8201025e024440787bf201a25f2097cdc719aa04bc81644f5801e0234025802d1a0a13d465348359b5a334c34d915a901f10a410091f310011dbe6da8cf91aa2335c6cf8679025e49722d7c00f011a04cc15183550b5e17fc2fb82230aaa106c2118d3f02e6050c2b7847714d116be2ff85f702a215521aac00f011a013c64542a39bea16bc04040eb86aa04cc007808d1bea0204075800f011a013c6af8d63099200b46ba82a30d36456c66645af801e03ac0464355801e02340278133191637d404080eb06a912ce351880e86ab0a3c016800f05460d5466b8edd19c50d5602e812f011e1efc892900d0b9e46546ee42a3885a108c1a8808d044e088c9ae8151024104ce007808d0102020c099828f0546013c6de804f26be0174026802d1bea0d543e087bf10e244942e78de5028a12cc2498d551bf2141c3d682f1245912ce0268df50cf203ac6ac43558b5e023a075c67b0d9e1ba407586ea82670204007808d009a013c0998d6b06aa138c2a382b70966088c0b9800f011a012c67544b3896604bc66d435586aa16be0a28de486ab0204007808d009a04cc6b5804f06aa0adc259cdbd1aaa369433c925c885319e47e7439f873e27840c389f8873f06340c489d886ab003c046804b19f90a8e007808d009a08942fb85fb044645f4167840b0efa0fd40f185ca826735ac040800f0986419c046804d0096013c216841b084610a49af85450a8e45bc8aa82b70eda0e8c1ea8cdb1aaa33f46fc8da503b60cbc1c88201157902060418df5010204cc261884311d237c426a9371190e16ba099cdf10102020c6fa8221044e04cc2438355054600b401a8033006222cc36a839f01ee20d43b742a386aa04cc04082a30966213424384ab1166013c9ad8db88967020409982a3090e12cc459804f1afe16be38a8dc6896702040998355054637d425988351bda1c546c244b39afe357c2d7805d1afe335409784b3011d20d63428876896735fc991883485470d5409980811bea088411382a30966003c02b807910a214ac2a2892701ee048c1788317011e1eb46a68953106921466c288511acd12ce1518355026612cc426c5451ace017442685450aa6214666c812f263a21d2259c2a306aa04cc2438081010612cc6ad8d8500ba214402682d290a337d429582250442089c493802b01ee048c13482f10f5a3532259c5af264612cc02c8835025e023a41ac7bf224a493469e45af81f612ce38a84b285470d5409982a30b5e36142a38cd1025a34ca2d7c835025e16ba41ac5530a8a36143dac12f19b113d6679812f19850a8e0408133090e22cc0258355054633cc67d87150a8a3412151c133090e) (ReplayFast.packedGroup 6 0x7045c74c8d8c0e1e5a645c3830e7d321e4af89630cc92f7636f8bdc9907140436b4c7d870200aa5e5c74f0f050eee19b83bb04911dce30d82408ee31dcc3b84abd8392092a538d109047e012c07949bba3f23172442c885237644f24dbc0b7227925f621987e505ce19924b7c62f0f3525b630d823f0a563faa4b5c1bb07812566319846b0b8106b60d682408e071c0c33247718ee219924a1c6e31285254e30f824c929f03f40df82488d3f112c34f494d8392187c12549478c1e4c323b5c6c90f151d863b0876b0cc9250e06882fc927f09f416c492f89721732496c4c7238114ce27f853286eb11741ba40eb8cee03aa0b5c43b02d5249e2c592ec923f112c94f491788724a22003c02f000d2436224929c92130174824421f80c6482a0b7c21f02dd23b621e884a869b188c1a6452d888214b228fc62f0a3d1436309850c91d3057449748c580d6496a0a3c03f028d230e03791ce916710fc9674877889a49a234fc61924fd01a6034869e90eb1174832423d888e08f23e0c6310f810506343814082571a24095487389da3e3a42bc07f221d215602a91d690a3117c3d5923f0f3d213622e82fe9097183498b48498c4e18e2421c88910860c620d5c1ab048120d63038187088208ba407c62520d11f36304930c852b183414a47c188ce047c12d4533a4a614ca3dfc44d25551ed61bf8449257d1ea63d4824a8edf108420a8373063517560b9846b0ba91b561268e23029511de30f81c104950dd61ba84768d3718c431bc10f224117fe230914e8bf718cc235879e8bab44840b945af884e105c13e831a8aaf11242ab45598892100413e8557a50a4a72296c60f0461147e38087630f35143627f856b0a6d137e26f845f259a3132273c5650291137e22f8c4d0c4a11a45f9846b1726298407e817308a217a430186150c262d0c62480cf088208c43f187ef049a092430f81bb18961d942e544dd8c4a12ce3b2879a885b01dc8d8441b8c4a0d36309856b0c7501e603c8558854b014c2ce92b28547186c11f429d8df6199214ac0cf046101e68dd80790aa90a263b19218830711ac928415387620cda0a0c04d062e0a32099c51f0a5a1802097c2a504ad04ae0298e64823b185c081c4ff1f1504060378171041607a2075c39704f5031e15d83a6813b0ed414c408d8a461ba2040c07503d9013e5a780cd17a500de0278c8f006e02040368152810337d401b80810132130c1a682250bee17bc113808d018e210c31b809d090e22cc0158423085a0d3c6c48cdb1ad60cac4b9409d9ba636f42628de4810300dc1a68df50bfe08942fb82270132023406380ab121a088c0b98d33198e108c135931312da0cac6984037869a37d4112822701020234063919f0a5e00dc135802b090e0ae40954037869a089c1108081011a03bc1788df5233e14bc28382a3006e130c111809d23762154192818302660a2204ec081011a0d346fa82a3006e130c8cf852f025e089c11080ef05e2141c063842d044a108c1a7809d01d6254c46188c5005503ae01b84c31bea0d34040808d018e0a8c8cf85070a5e089c11080ef05e204bc14e813309ce0a546e0409d820204cc0754081813a00de6c48037011a02942118071085a01b41a7811d010201cc2fb85fb00de17246fa8223191a040c0a0809b14e10506688832b1989040e15584eb0206132c6e9411d80e617dc2fd806f0b92088c51e8a0b013605044ef4081806e02340398df5023a01cc0404037869a37d42fb85fb018e0a8c421841b243e01cc038806d00de172401b829d05561a949bd429d844e088407782f1233e141c6fa82a3025e04cc14e441b9bea0d3442182a3018e106c25980af0256121c459840b05a104ae8cf8df5044e088407782f10a0e0a8c155812f0256355c6e081338cf204ca259c34d1bea031c476441b869a467c6fa8227044203bc37280c70966106c08e935c883737d41a680c7044e0b3411284dd0056106c21184731a7e245c46744dd8bee17bc31a891f1a7d12ce15c85ff085a17dc2118073098221541a785590e121d943cf435581ce1ba21a6c00f00860232151c221044e0c5c077429d9b6a357c8b68cd48257088411380f10a0e03bc17882950cda04cc09542958e5a36e2144cdb5026a357a0c1c5ff0bee17bc2fd8d531a9204d603584b282670104099412f9a9a35fc02082a28207251c6c241019b7204d466a40eba0b204d466540c782b6249a049c0410cf23fe2040c5ff0bee01b42ae404f9bea02040278093018e322c097932e818f013c0408df50bfe10b42fb8423090e22cc063808d00f20d3c1448559090e013c4598d6b01023624243804f1166031c052808d00fa01e46fa8423085a0d3c0818cdb00ae03ac16184072326192c2b6937481d7347c14a8da4818f024c2618df51086031c2a2935e818f362438c8df8812736240278df5010210b411282210846089c1118101025e040c04984871166138c2a3834f02e61514991896d0056015c03e80c70a56249c07b812305e20c5c2ab40c7884610b41a7932312d625bc052808f0f821efc89287cd0e3217fc2fb85ef0bf632f46ba8ce523fa34a2049cdf50102013c0808103025e024c6c48db501d602340528057011e1efc89280c700ee358c2e7854d1bb9031e2fb80930bde17fc2fd8df50102013c080812f1b6a03ac6588d890206)) (q (ReplayFast.packedGroup 6 0x6fc61840c7818e0eaa381c6fd0e053806368855c9bf3003c0d84dd7874e01441d24dad8032003c0794d91804a005c0774077880236448ab80769b23318403b844322990d0e111878d068603e26c2c36317a12ece0e181bf1765348e71182488a731b7c6ee44fd89fa14e266fc6830dd50ba617492f892db14047c548618d0e1baa1d8c64b0dad0bbe30b917e80ef100403b40bd817a0bba104c7f3010f021c104410188ca4b9a03bcdd700ee21846d68d8502462f441bc86df12da37e407c846b0c660de45e889ad1362112c30d8101228e1a0c34383a90352337a080c46b0dbe10fc5fd82dd1b22423c691907319fa0d5c6188453076a0ec47d192e923ee09c406182cf020209026fcc64b1fe125b6430807717a21b7c09183791bae36b46c2844b0c5e3fc4325861b09fe25b411f855f0ace1ca403c8c4d1fde1b148a34ded80fa07a26f3c83f10ca144c2ef85929bbb10fc17e91df0f2d375e4308c609b5b36b45fd4dcd916631d2430cd85089634444304dc78c164b12430cd85089647245db8dc700ee36142258be3181a11d48e48d5b08b2218407e82dd06ba08740f78123087e311c0df81531d8a3dbc03a91bb22ce08e26e3c47915fe3614225819f25fa107c1d182bd043137063fb84129b73030c8a84db5923e107c97e45d38ba61e5a4a7c2d105b201c48b44861929e311a2f1c2fd23ee205c2f188610a2d36b61ae8bd09b4703d47404d89994a0bf26c2cd851b122d2a6cfc28f07a5366e36382d49b0b01dc6c48d84873b0a4c148839c9b2b01d40f14d8980ee36242218d111ad536262218d111819321e31787a10df61c046434d8597f636066b38bd09ac70d7416e80cd1ac5081e3f38087040d359e06682dd06c2359a459c43f1166477c4a14d7f8c6207526bac0fb23e935be1d888369ad72f8c1b08b6905ba03346b3c9471ac71fa440a887882a71fc43fa87af103e054a658cb2b177a32c430784410dbe357e3f690329ab7115c5db4d5996d203345f14d5788a6086c3f542fb8fd2205417d47a98afe187c3d44d5585c60d9418d4d53a21605326a6c6091a9935468dd800f2341353e0e990569a9b061c1174d43830e2c122cbc41f08e901de03b859708b611a46304d3d88820a522cbc40100ee34f422f8bfb08d62e6c2328c31135a26c4228841f089209f448683a30e8205fc2cb8ae7129e1fc44328ccb0a3e1d2c3a8862f0cca316437d8607160a1e6c2ecc76518b9165e0bf80771a7a117c5fd846b173603f422881a71a8631643f187e70c0e1fbc433824d0bb2165a69ecd3d18c1351e08d90569a8705fc0cf8b4b1a7f11048984d3d87fa498a645c5890ebe1d2c6454d37876e3f5203bc07722ae31841fe834500ed347e1bf83d080ef100403b4cf78aca145a672ce4d0f26392a663c25700ea44824dbc449035203a411c48859faa3b0c19a8ff28e6f179c2f5855c8d5701bc0f145599a620f02150ce3b1dca0494747429f897218a42aa4253884e0c6203bcd1f089201dc2ac829f08e22fec4d689b10246094c5cd888501fa331c1504253889211c44d689b104460a8203bc27d0ab211242388bfb0e6e0b64355916900ee01ec1298b9b01fa0d847614737889211c4618827d0ab22fec4d689b1024601c439b8ae7136e2e6c44280fd037e3adc67281e2936f3b8467b827d0892339468c862d136e448267bc27d089201140218cf6936f4c448ce89b68e6f1564038844908e22fec09180a31a6e2e6c44280fd1d9915662248471135a26c413e82cf05a21564618837f07a60f4448683a30d4e339403787370cfa01140158665044e33322acc44908e215645fd4d39808602ba69bc9ad136233622acc27d05a2048c3648c4d06c2159c7f28fd51fd60edc2be8ff50ef2156464c852b2279347e2008d1e9a6b00440904d338dea4baa14ec62f0a3e0a743d04cdba402336a102c441040a44c2698c8270fc534be65785fa9a530b9c6414cd98c62095c66c91209a4731842fd876710f5347e1b889ad1362318431787a10f3e1bec1448d1d8e9e1b1c3c54d1980de07a268ac0430631344622f847485170a2c2ab4d07a16642bc38590b085430dfc486844919961d2c1504d0585b20b44680c07123611d8602283a885433334332876105420f4a67ec7670bf533ee372866499f306fc1e04cf7a27a109c1d141ad8c3206b266fc19b19bd222e30d888a99e703f40a5487b8c6611ac43d4ce5870205c41d14ce387020e9233ac0f90cea1bd407d833c99bf046c8904cdb8d5a1dda66cc1cd0235335e3a7828507512af65f0861f15790bae1758c8299ab140437d86d689e712e42794cd39a6a1eba37bc0cd1cf1064e17086f70679064607e83ba8007064c001819099a3107c1d14ccd8f220b9c2194ccb88920a2c3a783a4877708743f78819077620da662c1d323050be636f82dd05f11dce076877299872c3407e8b2a997b11ac65bc0fb0ce932d63a0890c8f7705243dd881699671b643cb4cb1977a251c5954ca399462f2208dc11b23a932be0dc8288995b174c307824d161932a622b824c88230cdc20883c2994f1aec39841138232044a4a9c0fd08ae254a652c8150fd1328e4a38b40993f18cc0ea487b90f601dc33a4afb8d921e1a55ecbc917c22af45ba4aad95f607245564c99884e10641d24113822600aa649c257227607a2621cadb1886) (ReplayFast.packedGroup 6 0x2e6c22b8077182a1dd462e89530fe21f5c48b838b15ce0fcc2e0461d994a0a4405280c5197a01dc60a8cfd18620df45fd84530cea187462c46db86c21d0a33ac60f0872086c3a3822f031a1f8c3f387ed106e208c45682db1791187667e861701f21bd45fd8c3108a601dc60a837d0c6611ac111843904361e341b08675248117061b08fe48b032fec5cd8c5501fa033c14a910b02050c7e011801d02410b86232862f0ee21bec2e04291994a2d2c6528077182a2f84652831f014a0a445fd429381fa09241268953037618744dd4291973603f461884550c1e11041ad80c904ea102c14887f10fae44c40bf86db0f110a4620580fd049206ec3c482cb042d09d65cd8c3108aa381457382492422245a064c0fd186211541be89af1356183c220821b0eaa1d9462e895303921fc43fa87f30fee1f5c45187af103e20ac296913105be0b842088275019206041ca829305221ecc2c04be1a616029218fcca51696329403b8c15014a3294658831e8ceb0b6c2198cd324610c7e21c821b08d60d6c03b8bfb1862114c1be831f05b61ebc40d8674863f17ec3ae846b0f1a088c3198433063e0e1a2acc37d17c22b9c12b891703761562658ccfd014918fe222863e995b0f7c1e04ca5814a031463dc44506e22e22604c45324ed1fae229837d0fd51dc631786650ee21c042e040a5814a31825f7c439045e45245924be18e462b9a1c2c38507a52f5e27280ae9097489c16748198cc200a41c345858042004c07844e7804203c218fc17704ad0296052927d0189040e1b084e6814b212c0628c6116d230345db840706e2356c5b08c4710320dc429680c3014a01dc6148439052a31d41178c790c2e183c898817f080e11146068bb708e61084212831f0db2040c3f888a30f2e1d0427f8f8b0b561e142c2878a8207185c4a9810318f5206603b8c2906c203f43f187e90fce1fb43f788190faa208c4568953049231ec5eb8c75019e139a5ebc44506fa183c21c84730846109408e8c790e8e2c943cb83b50e1a0cea5e4c7971d1e0e6a1c5c8a30872183c898838b072a32ca5b0c3f5088a0dc476b4abd83122d824b0c46300ee2d2c60a8c550872033c14a85650fd21f546ba81488717086c21d87d70a5a44c4061838b1f9525763b6878892530d845fd484b90963182492c04301e1212e3a280c48eaf117489f474586e2117422291a4832311fc0c8474388163f922c2c6c30b0a1dda39ac2d117ae0b5a36dc2cb04310d2607c83491d15191e0c28f32873b116c969434388b24b1a19fc6a90cc90bee67887ae84eb44ac61842738c62105489041c5809648748d74193a5a23294425419180d63ad446240c585f60cfc062915716d1031658f83630dbe01dc59b843b161a087449489251656330c16e84571ad64c2c5a0837d0322104c3d792e923ee22843fb881b04ea09cc0628cad0492064c19b8797038a0e7219fc33f17a232c417d833f06862ef45f18bd106c2117c5ba80fd00ee2f145e4837d08aa25844ae84410c1e086c6998357157a2f843f887f50fee1f5c45187af103e14b489882df05c20cec064818105260a443d985810e8a1d0c32345818f2e1b6c32387570b021cd21a1c33f26162f8a19fc2fb067e34bc03b8bef182a455c1a14befa2ae117c4a387e30fde0d5c5f78d67181225345be4d2f9ad631846068cb186d646aa19fd30b1ad6303463083ed067d021e04387e699471d043c5472387be30c21a1cc311cca2fea17dc723169601dc2278ca305f6102c65842fb85f60d0a669c5870b0a0e1a1a1c07718290bee6518cd300ee113c111812318c211ac07c85fb0eba0d0c6978d8517a2382417d8e789a5f1e343f28d851b022fec6188bd106fa110409180cd128e3a4c3f38d9110461c0c3638b2518b21d343c5434386860de2669c077089e32c66308ca784461e3423586331d1603e41ab8257198e07a40bb8433017b0d2c05e4ca399fa31824b5c3ed08f11c8e3918cfd080e0cfc4b58b6897af011c97b496b8e4625ac4a387e9102a033467e8c0d06ba0b7443c496b99fa2f8a391c40722b225ac5e48bbd08a601dc5e28b1f0872183c22e8361194611e45f1887b1a663ff43918439226205fc1c88219057a3f32391ce8b01f6257c4b187e90fda1f543dc88ad17ae1e5c36c871d0e46052c0418ca70d8e34ba653c2d520524c3c10c4bd78e821e4c3b58bd70ace329c3c54ca380ee2f141be8b1f15723ae41ef87e3104e2f8c2fd83570eaa49e45f0496ba2b201dc4b58be51ace2cda4b5c43f22b2101c22e8bef06fa11e41ad896b16562da416e84530dbe03e474586f501f60cf440d881311461ebc66982f90bae0e4c3cb496b86fa03344a38d570fc61fa46588c0d104e205431985fb10f20bec12b8755081e25aa5f7cbef1682358c651439d8e860e7219fc36b08f10bee1c982fa840b0614102433b867e103c19d4fcb863e0b6c3d74b25831a2c923a6c74d0e921c0a75cc60f1d713e3e3a6878a845f10e4304818d045d3ae648b894715713a3e13886d90635253622a894c8687119c1a180f90bf60d2439e8183039a0e1a744c6a70eed0bee06689470f260bea741c1c90c3e0f04954824a9cf31b7c6af4e6586fa355e16e843f1aae251a726c74d0cc9357e30784411abe14b271dc023002a03c2711c48b090a169a704cbd1019a2d2a702cb9b15ce))) (q (q (ReplayFast.packedGroup 6 0x1134110817702e2481411c44ef89de1afa0bdc44d0d5a1bd43aa822115ce30c462e81c317f6114c60a837d078220b440f833d05b610cc40c83210e7a2af436786e902f6186498a45dd83761d546188c5d17f6114c60a837d08760f04414882f0f5e21bc2ee85e10b712af660a8c5918aa26ee36e816a879b263c11e812310390c261e683088e471c8c60a498f847a029422391c907fa044e2fd8447239211ac31982570796331c74580f904421e341848433017a481411c835704190296052898f135a26c45be847b047a044c4c8c46b19b209fc0eac5fb0eba102c31981d501f23a2c76d846b19b20a740518d9a931f044c63d823c92e7008400d812089eb13d4012812090331f94219832110321b9c67d49639862079c5738bb31edd257e31785450f551cd620587350f1520761a48378861305dc39e424da61608f2089c309049a08f43c680a516fa088c2fd80f90c6611ac74581d504ae073405e895f022620745e84113814a2df4235863304ae07340ea80f91d163b6c1a48961136226b4089496187fe0a0c05182ce903b1b7c21f823d16fa03e474580fb0dea36145a580cd186220745fd495f889e46d239ec73d070d0c26126823d08be029497e8309178a2b1459b83630dbe10fc07c86331d16033437a81d501f61014608847906d62f9440ec2dd08a64c1a40dc349252d10de1be843904360b749234309847a02941848b750bf60934202847906d618cc0ea8e8b085a117c2fd875d12be258c4b08c8686130294126881b080a11e41b58abd05ba2e3c11e845f08ea105c1ad843b06ae10dc6618b65161a187c22b830915b60df40e4838d0fe2093a184c4570ece0c241ea81bb049d10de202847906d62af416e8b8f0dbe0d6c11e860f019a34cc6ee84370e822b6c3b387849037093405286df080a11e41b5835b047a117c2fd80f90c663a2c3aa86f503aa095c07d81bb10363a2c21686ad0eba25ca40dc6df08762cac5a082dd08a60df421b833d0bae206c40e8813114620ac17c879707260f024b9c21b12e525d6746839307224b6c18a49738dea1bec4c7843712ea25cc4dd443788a610da4c7c991131e26ee332896199b2208636380a3050e0b523fbc4551d050936126847b0149093612691a9014909360528961047a117c319825703763a2c07d8ab9137609344108349235509361b1843f01f21bd42fd875505ba33f43fb837d08a6490419e821b103a2a6c4158cac847b318411e928d049908f65b48be306c61b7c126823d18f2181c57f8bb705ba4c146064aff88122bfa5dbcdcd1b72377257fc23d18f21d043a38db5185109361268aff04c22edc1488b69849a2da412f8263176e2bfc22e915d049a2da41318aff04be2edc5f18d5906c645645f186df0c1e110460692d105ba205c6ee91110e8208cc0bf8409043211e4165878a979310e45e44bdda2b20de25e4c60924dd10de16e837d086e490409391f6971f086c10e8b0c96eb2c7c12f8b74970b1a0c3a94b7d9696097c5cd4adb9682097c5c74ac5970a097c59b4abd96fa097c5954ab987f24bc24ddcacf04c62cda4b0cab904c62c7a410cb2b04c62b123fbcb4104c62b6a3d0c44d0ee506ae30c844d01d206aa3b8c0cf1aa60a523a1c45d1dc119d607e86d48c8f061455e461d8eda07922f1c56718c5176694383148ba71d7c2c485c68b8318647c545a39b5a34e2193c327077d160608d8d4f0055156635990148a6b10bc2d1449d83122c121cec7f310560cda1c6c2dd086e1eba1c5c44723650cde1be83df19f10c5621d8796861f1924343894e85430f7c1cc424d814a0a84630840724c60294223839d17c60d8c5db8077181a30a421f82dd1ab603f418780c5049a4b7c6e68c750e2e311c3ca80d106fa178a187c0a5088e0e746068d5b17c60b7421f807718520d8c5db821d0dbe4b7c623837d1b7247da126c6df05ba10fc10e9241067a206c410881311461fdc17c824d071a174a184c7f10fea1ebc40f837b1b3e0cda150cc610523111c22e8275880e11d2062c6dd17b902960629157014903166528b4b194a01dc0628c14819315343d040c5994a031413a8415014a2f845cd8bfb06c218bc064879e818b329403b8c15061209d405280c5194a18cc20a879f04ae0f3c74580fb19fa0a4420a86330f421bd43cf821b086a2fec18a8c3106c231541be845305424902148cbfb06c20a42150c435052a1fa43ea80cf135a26c45fd83610aca040c0a680fb06621d74041830f05410c5643d84150c661e7c4d689b1082a1d7418783150dce0a7218ac75d135a26c418e828105390c3e2058415062a0b44363829c8613329403b8c1504ea03141888309061e0d6c20a8ca5014a2fec24e89610c1e0e2c61884530a69127613a80c506220c3c20a80a5194a2fec658860f1862114c24e85358c661e7c3aa8558893b26b44d886330f3e1d7474587a10a9a0a7466c849d0a690e2e62a80cf0dba357c746840b07263a7213acca504ea2d2a149c7111fdd0a46319846b198e095c1ab81e902e2191c5734275994a01dc60a843904ea16046528275014a01dc60a846b0872315414a87e90faa033c5fd8cb7020509d603b8ca5182a2fec14880a5018a18745cd80fd0b82183c13a874300ee305422b8c3106fa19d462c838b0fe2254c2ec829287171f5c1c547438db62fea2e0c60f17f6) (ReplayFast.packedGroup 6 0x4ba43f188a110560c541e08397048a44c2089c62f0202297452781d5073a044c1c541d591b2235c31787ab0df6117c3cf83df13de0754144439d949e2814317810114ba101c8ab8a3f11b2235c317845f0f3e1d543d586fb06ae0a24540839d13de07560ea828719b10e7610d845306fa070c1e08829071a454c517423d880e08f21cac63108ba18da11ec23d08f10cc63f78827106e092419883be85370a6c964423d86ee029454240e98d064c0437440bd8cf61a0c3c140a5817a0d6c052823d22ae03a4494417782ee310a1a5c45507390cf622f8ab883cb0c7c27a866482f701b469a80ae817b08f48ab80bc81bb01d40f240bf8d0e0a3205ec23d017e18bc3cd81010a3e02f405280dd01d205ec8d3840b0bae30c419e8eed1df60edc1dc8ee506963aea19ec40b1db6153416a86c902e6159c856906f076e422a05fc0bd047a029406e817b0ec61d943ae876701d2469c20589b117f6175c6188c5d08a602fc4d68b9b0392187c75d824f0fea207c19e86c90d8e2234332862f0df614042ae433d9dea0cf438891d917a102fe3b2875d0ece03a48d3840b0f1a048c21680810c5e085c09189730442026c05691bb024205cc90a80bf0ace1634300861b0afa41bc7ce83b521150d2e03d916882f708f405280dd01d202f42eb817b1d850936361878882f708f405e80dd014a03a42eb817b049a30c41a58bfb0c5e1e6c76d8ff51a6e1b6a1a5c1231fea3b0c31785af0f363db476d83bd1fa905ee05e823d014a037407485d702461d9c3b28c3102f6102c7618fe5085a02047ea83b51ed90cf63b1876726a63bd44a787110e3a0a0477c8ef70d9e0a220bdc1e702ee3db2074c4471711037611e9157049a0d2c05e80dd0bae03a405e91a70816048c1bc80a5222a08f44d88c31067a1b2415986c30d8e05cc2be8567072a0c7c0bd862f0f36154c37d85d30cc90e5678b83cd1dfd05ee62e8c31017a08f409180810c5e1e6c37d817a867b03a405e91a705ab102c3c4417b8dd22e6c62a81c90dba3eca074c0bd0bae08f43b280bd234e048c1bc80a5222a03a420581230d920b2c0b9857d042e159c0408f0e81d3048c1bc80a5136208f43b280bd234e458c88a82d502e615f42b380e902f63c4438e8c5918aa3c4c24786cf0dd21a14783417b8f1a113411087990fca1d74205855b053a067c66b40e9824603a40bd42d588161dac0569107042e065409581ed00fa13da0bdc12302e615f42b38f150e223c42074c765081610b431784ef086a0b5206ec34b017a175c11e80a50696048c1bc80bd0c5e0cf43cd89b10f3e108437d817b22c644542058077089a2fec1ca86c9057e0b2c36386e90bc20c843e880e901ba1fbc2ee89270f0a085c3a981d923a10e560bd840b0f120cf605e834b0bae08f43b2834b02460de4052817b081601dc226824d017a08843c68395136230c45fd85dd0dea1e642ad84530fea3b1440f833b067a0ed416d8eb7061210ca2f0c6e90642030c0a481030bc517765fd8c5d12a62e6a2adc78d0f321f943ae89731db613bc14e873d0d8e10cc8c482d489df09a4140830d195d10d604d80ad07b215f42ad408192e602021e6c3b71dcd0e5611e8765049a0d2c05e8c3118ba0e540e48b9a872b0d2c1268c3117f6114c11e876518ba1d540bd80bd014a0e540d08b9b0f5231621cac0a50696048c1bc844d0ee608f43b2875502f6102c03b824d017a30c45fd8c5d08a62e6c60a8c55043a254c1be843b0dba182c3f887f50fe61fdc3d788a3103e20ac3cb841119460e4c1ca8333057e3d1a0bdc34b049a02f4052823d086a0f3415782bb05920b1c091837900ee0bc457385d702f613bc2a985af1c0a3da47bb8e211efe3dac7b886950cde02248e144ef9daa3b0475f8ecf1c2e1a84019866f011213ba0bdcc3107ba1e343cc875d0eca0eb43bd817702f63df418987931ef10f3605e83cd024601dc2f08c311ffe175c7628edb0b5e3f5c1de8f6e8baf2fec07e8b9a8b5f25cc6ca4435847a18bc21a879b059202f411e8765075a30c40bb8f7b0e223dda21ac23d12de0f3605e8077047a1d942f089628697029411e8307888e117c13a417797662ab205ec23d08d618cc12b8e8b014a0f341c580f90bf608843c680bd1252361437e834b089a44543f28433061205dc4db85af02360be632786e885c7100466b40bd847a1e34052863301f20f341c589b11d16177476d846b04ae088417180bd2286112c4b080b70fca331205ec2e3014a0f341c5823d0bba18cc07c89b11d163b6c23582570bf6088418480bd089a1cd4363823d014a17ec3ae83cd071626c423589ad053902f6745846b01f21e343f28433132202f2171c23d08d60d5c3c680a50c6603e41e6838b13623a2c2ee8edb04ae331c2fd822103d2009c0bb817105f21134666843304720a2416d82e3060e1b1c16884010bad0be611e85dd22ae02941e6838b047a329c22585e1086a11ac319825706ae331c0f48171037617ec3aa82f91861177667e823c8baf17842ee42fb85ba490217ccbfb08a62f4460a86df05ba0df41e088291026228c1c682fb05f2175c1cb83148bc31c8c57343cd931e08f42358633014a08843c68123079a20747458257089a17843f289b102360676074819d04710f3611e846b0c6602943c683cd198e095c2f0881988d633f41ab81e88bc3)) (q (ReplayFast.packedGroup 6 0xb46d587a723fd019e6ae80671b4201a46d48c63190a0174496406998c632140338da10992357415f8d7d00d21a9414640699afa3574034828d9dba36ba034c7910f1a1c24192813480cf1e443c78269090e019c6d48681067d019e6ae8269000e318c642805d00ce36cc24386bb05ae01a4357813b9b5e1c2c0168daa80d319b43508c63190a11f402e82670f221e3c3c682690cca1a1c3458dab1b6212543998883110221f489286cd052e36bc192870880cf121c3c885fd0f1e10c42fa85ed0f1a22342e286b30ab2130c3bb86670d8e0ebc14c8da8800f001c6d34061805e19a49994007995e0afc63187910f1e09a403087550396001c6b88d2500ba466c0fd8807101a1f140348dc308fa00d4048808b1852134c2438de910fe0e2409d828d0502019c332428d8d42099c97b828d1c0e199c34387331bfe21f436685451c0504ee0268cb9024a151c6704069857e35c48cd880d0f8a07ec3aa8c7500ce21541c4887e80cf0afc6b8805d061632e4017808b024a04ec6708de90a8e153435c4007995e0184003802d00ce1c2c6b94067805a072c02e919b101a1f143858d2703f621fc1c48067013a3712033c02d10aa0c2c65d802f011604dc6a2400780c232bc0e58695005a001c6b98d131aee19a438f805b03f60c3435f8881110e40343e28069013a019a186c4d5099e019e25a8d64800f00b434a805d012a449444080071a56349c8ff871f09aa133c25a8d1a805b1e44033400780ba02548928881101a1f1434a81fb10fe0e2435688910122001c8ff8667005a0a34186830b19751ab60fd805d012a20343e2809d099e10aa25ac6af18ea328a215cdd51b7e37ec3578c748397318c6484067861a2182030ccaf057e318c0308c911ada019c3598dfc813b13548944067890e1e443c7826918ea199433380671be6017404e8d2080cf37cc26a8dbe80c332bc15f842b084a0f4463186ad18ea32a403384b50396325464080611911072e25a81cb193512d63c7878d1a4a34b468d8d1718861ddc2d884b523f620020e5c3b503f6072c422813f1bb1072e3c7878d101620343ee87c5039602442d880350eee372a64dcd711a2635946b081fb0cda4882356cd6d0d22318c0338caf057e326c3568e0b193a34b46f184cf027e07ec40691250f8a22040038091108e33040188e1106164c3c6844c9b98c6019c65782bf19360ed46584c9b8d2248e44058347057e318c64d8cb19a4a1c446954c9b996632c464d4cb38e223254658c1fb07c532be63182d70d8609a463182d70d021e443c78c750cca121c65486c90f1a26f2654cc911baa13246df4ca795ce32965cd825d1695328e2a28dba990f1da42e34c7d9baa131c6df4c798e56362a631c2bd1b161cac6314c758f221e3c13484850d1a1992631c2c51be5311e39088471c1d310e34b86991ac930a66ec8dc309923252608c6a3043e449c0494c0d85ea3fe25f2cea7098e3a7a5f1c68915b52f860d892fd036d200633684c723b51ac635286b105a5021e0c380871a991f2e22f879e8c83189c22e825685e706fc3f083df0411035601c82f301aa2f843e5864110023f4a5f0c21f01aa1f244044bc580da02ba047c033011d2ede3c9909a97671c948534b8f808240c25c4d05d0f2641825bec46b04ad2dd6309927496d3110c4c7847296cb1e4c85a4b418f264212595c01b1bf12c36221898f08e92bfe72d87931cbd17c630885a70be218e256dc611223d2b1669f921104952af648b921108ed2ab62b78eca94bb0dc42228ed8917f11a43ce46ff917e13542679090849f115412740eb8c22212201ec03d01d50dd6222837485d3045c17442eb8dfe0baa402c06b10090a2e33e828a89df39442688e58886b10d47748f1d065a3bca21ac4ef086a41c2118c43d04610e060cb8380949f1a242544a2f81fa32a2236c46d0865286e31485c8878317c41e04a0580fa130236bc6b70cc90bb617686d6917f425c26490a290df21bc72888bf1cb126de7248e41098e390a4c8c6490981263e20f84150749258e1348962835b112c0d6497d89aa4352437c86f21b21324872496384da0c6a460c86f1ca222fe2638e5490df133c26a90ce905f22343c343818b160e02416c88909421d6c34483a8905319fc25346b5969a315c0678a6a825f1ad41e7812e8e7b09a439e481d819e2c02070c0e100550e061c08fc4902719249a147f7809212923d5c8890b520e842d340118022003c09047738c5e2564235888d04ad1d26224897c8e7b09ac1674735a1c643bc2678e568db7406c34b900a8c6f1a14250463181a2033458345e39f9a3f7c73f90211ffa3dd401c88c08bc3082c12b45dd8346065c08d45d78702065c0be45af819e2c522adc44b04421f9463e843289eb0cbc1958fe289df0cbc1959082886b0cd485943cd84fa22fa151c0e505450f062fc855c877b186443b439da42225321c5c01b001e06da198c457043a0cc2127c61f0392093a183c7491c99043e0878e8a8327034c3708192847b115c23b41d5834a0862089c7df047a18bc22f9157014a293c51f810114ba0df42298113143608740ea83df13de4b54502863f145e0b741af82458872183c36f883725d222841c9831483ab040452e8a4f08be1e7c3d586f5060e286c3aa8a050c7e28bc1af82dd08720874229837d0c1e1b7c41b88392482) (ReplayFast.packedGroup 6 0x12147369058827704ec86a84c721dd04ee26584c521b100d601a820f0276101c4d8413b8276121c24290c1099242fa107c3dd006a0a9c107803506ee26c2107c479136104ee01a84c3090e121409d88c1041e39643bc830b05310aa631787ca853339842438e550cba195c327857d0dd20be472d82a90b6638ac14c870d1cba1c241b687251c8d0a66014801f0bf64c2c0f6413b806a0a64107813b055a0c2e2b682a6855b273424789c68277193c32e813b0dd22bfa14cc035090a0a641568e4106ee0a9a17cc48709163b8a156c35b23560a62154c6dd138904e63158138854f029446c4299806a26c2146c52b03950a1600b80252526185407841cb8cba0be20a3c52b062603ca01ac485090e32a432e864f0396083c1468285006a051c2bc87df13421ba436e90e6828f00d432e864f028e15ac3744147890e439c2b58487090a433c00b8025252618540788ea70a1e04dc4694035890a19743278017004a13240a386130c2a15cc0788e9f026e1ba401a90da851b121c2428287a006402c2648e30850b1214728820f050e0a142b5865d0c9e005c01292930c2a1ba40788e5b1c26049c70c870d0a9a3972143c573041d0a162b5862311a649b424788d4841f121c242820f1ca239542628e56841f121c242820f099a134c867420f890e121486a84c921c5072e243848526e5024624280908323449c8184143828634f20a3c623227105161b9827d063904e6243848b0271050e06792728277185c71140919b7e36f489c408d82fe34fa045c7e710ce1652001c22b03fe000a03ad0b70b663e7a034c1250115017e02f80330dd9019e1078d1880c31bfc4db405b8b524a9c2d540558ce6303201ac6dd11a500b623d8a68800f099c0c8400198c6001c1568001005a1adc63a8dbf1be61354648402d805a3752000c035000200b402a8dcf000e0a9c6c182ad1bb21e443c787210e2a376c6ef86870dd24d542b6856911a100d602a802d000e0a9c6c18035039501561348007011a1a1c00082a7055a01546c78d931b0e1c2c2a28d9680ab09a4003808d0d0e0004156806100b60152030cde90e4237aa02dc7210e2a15147064035828634ea000c02d000e0a9c156826900021a2c04680911bb100060e5800705520a9c1568c6304d2018400086b7011a31d433380670e3e363c6e18d25028a00d4285805b2659019e2af84fb105d000603086d900d2072c016800705520a9c1568da11bb2360c62381450001018603481cb005a001c15482a704d201d4030868d011a36846c18de1028a211c000c8870f8a00041018d3a80c301d403481cb000e0aa4153813b0d0e0a1c1428dab1b8a364c7078c47028a220c44388710f8a019c0a386450002163c68180611a4d04ee03a802d000e0a9c134808d01231cb46c1408d8f221e3c24386d680eb00b400382ad0f221e3c1348dd91bfe121c35b86870cc901a600382ad054e01a40168007054e1e442fe84310bea17b413480750e5a1a546c18d991b26121c343855880eb00b400382a7055a1e3c6c78dd91bfe1c6c243868726aa380a034c7270e3e363a016cc63192200b402ac007055a37ca016c007054e1e443c78697099e0154242868d231e00b43c891ff00d201d438a8def011a383203ac7911b2602346c340698e5a1c4c6cb405580be24b46df400780aa001c15d8c7880cf19b426a87a280ab001c1618df2800f001c02a8df280c307bc8de40558d8609a43408031057e318c3c8878f18ea1994654841d084a1b2447d40318f221e3c243833e800f072c0188c630d760b5c003805f125a133c34b8069005b133c02f87a6800f00c463186bb05ae019c003826900c235846db805d00aa466c892888100ea135c6dd85451b921c2c01640758d3201a68ff802d805a371202acdb70f1e1e346e580550b8a1acc44686670eee130c1d7829880c3318c35d82d70cda1354030887111061afc9018693188600b46bb8d730a8a1c7c6b4406189aa19b403087c5110e480c6b6406180ce018426a806900ea35e40a38cee80eb0174215809c80d319b426a87a30b1e001c033806904d201440b88d6d00ba02740f78203036a0a1469d87910bfa10c42fa85ed090e15646fe406989aa19b434a86bf110244948cd8d6c80c3135433680350f221e3c34580690d2a1afc4418881110e21c489287c50f46124c8cd858f0a0e1d4c141827d07421bc46778d730402018404880011956016409191b7199d01a634584d50cda1e442fe878f086217d42f682691baa121c33285590d221afc441888710e21f143d180690b1e0e843a940699af6342402e8201013901563c885fd086217d42f68dcb1b6e121c2ac403180ce318c35d82d700d2072c02a8007006205c46b6813b00ea19a4335802d1c1d01d601784cf2406227444381ef0f8a2014827807519b9015601885a500a904ee63186bb05ae04ec63a86690cd632fc707830b0a5e204a09dc069039635b426791c4806335b4215828d006233fa02ac4cf00be12ac34680550d76318c3c784a9209a1d4c27c83890742149409d830d0857080467f430d8f860242146c4cf0f8d04ee0178031194101a663186bb05ae00b4246842b0e1637da033cc6300ce367463a80691b421aa435782d7027636a2034c0671b3a31d403486c31b5101a60338d9d18ea318c6428d5d00ba1aec26782d70d22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14be00b88508a53005c98841a5802e0692293c0172579143e00b919c8a17005c332402b802e00aa142c443050912ce31584b289eb0fac8ba44b795be29841318b42896b012425144958dbe1b745e1408f80ba023a249c0730816122a048c58f0121122e0ad8d3889130114037820b015d121e2c185a6890b061c11642a58a6e0a947b9447b8882034c96e40e1884e10641d140db802e036c070447388e63dbc71781f31e6911ce7938e1d03e2389a218c01323d910ae2d9900a87cf219c42f43e58c4a1e6a186c0fb06190e8622283710ead0cfe1f39174861b13d4442430b86d6068217fd0a92126131c84f42f982fe030c1164193887a064a0d0c44708e1005e00b81a08403080479442f7837e03f475b42f588be4b52156c81916f90aae2358356854f1fbc4a6429988ae2af2146c4570ce90a16668847283971d1c79f41a1814a23643ef89b081530ddc948403588d60bfa014c0a90431009622c83d0803f11749774017803e00d432e864f0052005c012928f04f223441a689b9034205cc8ac89710dd20d8436e81cb0c2a184448d80f104c6033c47b899b1d32102422e82cb17c208620e5c03504f24b344de41a1806a09e41a689b90c46019413c803512364a3c4688017004a141c06780f10396068213cc56f0c7909de2fb8638846f049c0968e14826f386c09b8e68841f14640aac54d0c79007e01a8155003e266a0aac487090a15bc278401f880e193c330801f0c4e117431c84750c22110c090401f8c7a15bc00f41218ea61e2a00fc121080e11e431e801f041d04860aa863c803f03ec091835b0abe00d400f8025024205cc2b58367050a4a4c4aa8f930c06224c48d420f806a048c43a81730ad626e414281cb1f26246c06781a18dba3a020aac0350ade15cc468407580ea428209dc6210b9104e61658478820b0ed441840d588420c62048c507092d01ae31380658c2a18e201ac0d5090a00d4032813b00d64354165872f053101ae24280d500ca00d409d82cd01220b1410782cb0532131408290f1057241f416682cb0cba193c0aa86a300d6197432b8029003e024c3fc91250b9e0a5c906884521e60c941b083af1f5e1c2409c847903d2029c467415585e21baa082c0d500ca00d4242813b098a0b2c5d94091a17e1314861406581aa00d4242809100ca0b1415c82cd0342041485f90752192412c146823700d61fe478091250b9e09e2082c1a1006a01941628091020a1c9482e410583421c940d080d504ee01ac0aa803500ca0244261801f002e121486d8779220202541db88071016200c1a3926107c63ac40f7810484ef068401a806505720244392908082ab00d403282b9012205545a0908082ab068401a8065012209dc403815484ef0b34162848510062e2415382ab0cee0bd41468277072642fa155d0db171e43220aac0d50d46068410f806b0b9e00d403282cd02aa3c0413cc54d2195055606a86a30342087c03585cf006a019416280910986007c00b8485108a055405782791dbe153482f427983de09e41f2883310060a9c33b903104ee010417a90da854f437c14690fe84f30e441c98f6504163eea0aac1550e4a3c6a0d0c03500ca0b3415c82cb012203548469071216201ac0d087f9224a025485b877916c90686242803500ca0b2c84a82c5207a010404890b10ce20b3484684c30c9e007c00b8661012610a413c903104f60bc47a78e97216a0e240ad80af1b2206843a9428d85ea024a11bc2f5182104160ad80ae80cb019406a8091090a131c38e90da80cb08dc08282ad090a121c155809101aa00d432b8029003e198486c8f1921ee0194338828d215e0b1c15e82b1218e416c83f80410d460a9c7fc87f9224a40347e4920d012a12dc7da83af21f616c40f68e8b0eed0a9e35180170912122c01282f105ee3abc07985290c02152487c86cd066a1be4462428d81221c9487b42378122035401a848502b615b41538573046e436487b8eaf0a1e271a11bc0d5090a131c39090da820b041411b854d21f108de08280910e1a43da082c0d5098e1214082854d21b90416048848501aa131c38590da81230a3424481cb0a4e122c36c8237006a024408286010c5e188c4eb41058cba193c20e842f000237cc37582cb063102460e5852701aa00d42438485098e2f9404882f9212a0ac483c806b0a9243742a58f0901660cd446288090f9e0414093900285f3149c06a84c70122121438a854921b90ab6243848518fa37ca11bc035090e121415582cb006d035601a848701aa41ec15890a105721cac87240d5890e1214867803501aa438c26890e505961cbc85040d5890e00d411b90e50596428415690550e4a1c6487390e90a9a3c340e585070a5603547534237890e08dc2a6871121d108de00b84c3003e00d4243872b2142057c05782c72182121486782ad20aa01046ea8dd30912122c01282f90616201c401864308520bc47ae8d9101e608dc295860121ce1c2c2a490e8861707bc24382ad20aa00d409f8fad04163b1c7ae42f9890e3c34031801f0d320ab482a865d0cae00a417c8807027e0a5c91c80951f5a0c9419a83af21da43a43848e8b0f320d5c0f642f9890e3a9c24290cf0082197432788030c8609e417886eb21cd0ab62438035058a439415e872b21410a9e09d815f215e131c84a4299a14e131484a420f890e) (ReplayFast.packedGroup 6 0x1b7c45986a31bb907de00a801d080e1f7c3b580ae804b08dc0e580250ca2198c3668753002a009c0da840708f21e2c16581eb83d6393c0ff8e1e83d707ac0fe8f56817702ec0fb81fd1e5102ee70f81f11c5500960e587df004e08dc00a81cb0176111c0d782ad0cbe194433180250c4e1a0493686390c261bc41da88ef11be23f40c6858c876b1bbc4c08921030a1632012c1cb046e0ed41f88024876b0ab400a8023039602ec22380ef004e08dc0d7801d04d2078c1da846f0de623bc45886991cee39ac1c88e7a876b46ac0e540bb839608dc00a826d003a009c137928b017606bc94985ed0bde10cc22e81e3080e1bcc1da42ad855a4a8c05d42ad839611141368269055a18f4356837112c614ac18c46ad8cbe194413682691c761ba419042ad8fbe072e11b83b9055a232c96588f312f6194400a80270cc61d4c0da81cb1345163679d8f3f0e8e1ab4371895a855b0ab430a83b923d6232a156c6ed046e244c12e893b055a26ca0e5c18903950ee609183b90177188c30a9275044208dc00a80270cc649b431d81b511361634884841d089a02ec30043b9846e1be41dc88f30c3b098c48943b98c4e49b437689a30c3a0ee237cc23723461b340138237002a06bc37689a30ddf187479b46ed846e23ca156c01d004e189c15646d78cbe194488a844d0dd2258a366c62324d908de11b897b08161b341a6899d0dba1b5c30a92cd13651b5e489860f0876048c32f8651002a09a401186e9133a03c406789751d391ae64a88123002a008c48980ef0a7603347404237881619443319297046e0b2c3c586230d0108de20582190d724a4a09bc237026d1b3636b840b04321ae496688db0dae102c36646d7814e194433188cb08124a5c165878b0d02189446d46cd843247ac35cc015004e1ae235fc40b256d1ae63088615036d0f6e20580a70e790f4e30892cc804b09ac00e802704de11641e98024876b0ed447843d184d6005400e826910964d4a012c26b04de00921dcc58f03de25ec48983d10c121d1c3f38867160a269c1ed898907720df45f743db84d609bc23181e10eda0f6a357c3f515f519d630886348c3b061c0c4890e8a77244c12f88ca87a3244c11789a2876b14ec30e897b0a76187448788ef076a009c00a81af07a209b400e826f0cea10cc22e81e3126606fc12e8f6e8ceb23bc2fa8cf5030e260493689848c3b0ed430e86750d5e244c23a801d004e11740f18905037e3dba357c675122619d430e847508ba241413087df116919d630e83b5004e005429d81af07a21944136826f030a33d421986af04c6097435c845d135a232c313867524da12a44ce89a31eaa123c2bd89968d7324ec3ef88b88d5f18740c28027002a14ec0d783b51e69187647986cd07a21f943c68900876b009c29d83d1003a0ed40f183b908ba1f943c686af0c3a23bc0ff8d408d5f009c00a81af19fd18761ef8900877325ec1ef88f2876b009c00a853b035e0f44135826d04de1abc35c8433076a23bc487897b08ba24cc0df825d1e410ed60138015035e09ac13483df11be23cc22e88e3076a3c9479183b707263cbc796877926a60ddc458825f1e410ed61ef88f308ba238c22d826b04d20ed41dc8f411e960e4c7a4877926a60ddc458825f0c391ae667783b519d11abe29d83d104da09bc13486b90dae0ed435783df072223cc68786be8d5f0f4429d86b90dae0ed435746d784d609b413786d711de07d44bd8d130d7d1b5e135826d04de09a41ef839111e6352c35fc45d08651ae629d826b04d21ae41da83b903ea238c47781c9072223fc35f90368d730f44136826f04d21ae41ef839111e6343c21986cd88be240235cc53b0d5f23bc0ff8f7487a3005400e80270446088429d81af07a2078c35786b911de24cc48781bf04ba342a35cc027003a088c1e881e30d72369235fc76512011ae613582690d720e4468683b51a911ae667683b519cd1abe013822307a20054110853b035e23c449b891112f209740c28cea87a3108c11183d08a770054013826f04d20e941d1875103610f46135801d004e09bc1e840f3802a008c077853b01e51876091831f04d609a47eb8fc31d823cc41c8893301fa259a1e8c3d107a718741e946ad92fe1d1c4df46a381861a648a888f88d33237c06688e68d2f0df46564695814609fc167469381a2033c59046918dbe1b74514468d8032003c0784681a4da1d4a2efc607107512163068187090a123c3f487e710ba219c28985df0b2919d631385f68ce7119c83246658c4a1d9433092cd0c7a17a4332467188b60dac88d430b88b60c2a335c4470c2a38f433591088617101c18545cb8c4617342e585450bd218d2335c64100d221d2327cb050c9e11da334ce8b0a9a03e2332c5450b8d16ae31287ca8b4f16ac37785a68cc318ac3cd42098412092a32ec17b1d79195e2ef85b68af715ec31e464f90ce1fca322c7010df6142a30bc0a511ad027631787b080bb19b402e920f013901a605b804b002d01663b3880e805f016401780688bfb097c69e45f78c2615e431d45dd9e8a49b200bc0172245173e00b87488b4b005c2ee41d5802e07522adc0170ab50c1e00b83068b03005c2c0457d802e3312170c01705c115a600b8d468ab3005c381454b802e1d3214ec0170539152600b8cd88237005c08d4289802e0a2229bc0170f7d)) (q (ReplayFast.packedGroup 6 0x22e28586090916155c23e848308fe12042ad808b129616ac3aa834d12821b74288853710b61d1c43589350b7644cc0e188e48117122c2ab850b08ba1564045834d072a4bf44e488dd130e033c249926b179115662ab88750a1611fc32081bb0c4e182413c847d090614642d585590eaa16ec43688650b2a1534245850b0b1e09e423e847f0c7640248668613045645e4752455b8a16122c2ab858f04f211f423f855b10ea15a44ca85190ab20d341ca854d131a231c76590cd0dba033c8bd91791d5915a63ec8cfd0117155c2858903072a022c46e455b9296016449c444b8eaa112a2abc9b504f211fc2ab821d127a15646e8455784f2266423f8557127a3a2c2ac810f119a159c07c854d21c5155e2858607006a26a430f8529039201644c5450b8a1626d41e989a48a171b342854513869a2722225c48308fe112a285c9d1252a248c28c8625043600d44e5863d0abe18e430989c10286187c4a2854d10e911de12e847687cf181428983e70b29124e23e8481019e1834289414b88a606fc07e814a828711f424184810c16156a01ac493136a124c13c8999006a4b3430186150c2624544cf85610ad211f4240814289271884032848b0af20d542858507006a09e423e84810afa21342498143024611f423f891911c202242ab457d8a0e124c4a5892b08fa120406792730bf9142e31086390c260d544e440358c4201942be803506aa24ac285825f109a252a01ac915136a098c12f88f5006a24f22bec5690af34a3c1aa88dc8ad34a3c466455b8dba1792285c50b125514a6241847f0a51156674585530ee5052e691814a8aaf38c480185492015112e22585b48a97128c250800f132115260248073015d14de23e84830902181428883e70b2501a630a844d222601a4884452f8bd2286a294c44b10da16da045c60f08fa120c1318187011620d2293c6270c2a18ea285c2631205139e3b291e88927183c305891c8917157c31e4451922e34c434b444b8902120c41d43db8ad6214a1e8c98f1a3d06c602584e703610ee6361827d222e0a2c2ab82e70e9600921dac0d105ba0d743dd8336863f168418f43498c4615ac764431f92b219840f34307860e0c7c549818d15d50c7e0c2818916a10c1e5988acb030e306217bc6cf1c01009e0ad804300da4684013848a81b71a0c3688024802b005406d4069802a01a2170c0150c890b4600a866a802f005400b4031802a00c214ec0150b49075600a81d485130054183426f802a1602135c0150af909a600a82e0846f00542b441f7802a15620f2c0150a95078e00a829c839700542a4411b802a046a0d2c0150511059e00a852e81ef005429440f3802a0692015c0150a4d009e00a8536804b00542854023802a00aa00ec7fb0079005600e801501ee09bc012844b046e26ca00ec01501e6008c07b8573002a007407b8615245d008e137802700461b5c0fb402381ee09bc01180270cbe19441a686d70dd6072c7f840f784de26b2079c01504de009c1ed86d701e600944d64023a3a6232a00ec26f1365005601391ab02ce00744d68015004e0ed41e84015804e0bdc013865f0ca2254400a86eb0dbe15e47f8872f202d005632f8651002a008c4a880f703c61bc40f28e80803b244c0b38027002a008c1ed88cb003a0ee44a8416782ce09bc013826b04d2124c18f88f3135a189c1da82d1059e00941a487790bf626ca1a4c98f0bc20ea20b3c027069209bc1ed81668693009c8d58348877307dc07786f68693043c4d9426f804e46aa0f2c6e31339009e01381e506ee18f44d641e5804e15cc0f289ac84db15b4072888a83cb0ddc01341e392a2244c069899c833f0df43d7402783ca078c0cf801d802a09b400e80231366185c3c68025089208dc8ab826f225e156c8e9802684df0094224841b0d5907960f1819f002a09b400e802306f2079413789b30f1a11a42ad83b884df02940cf41e583c60de40cf86510cbe1bac4a886df0d7224ec1a489b283c7078c22180250c2d078e0cf865f0cb21944331826f04d202942c6847508a2116422f845d08b6264c4a4897703ca087407e8025074a1d043a889cf0c0e0dc432f865104d61bac4b2843f0dbe0b743cb8f031dd635bc450419f833e232c23781e28b1b0ff4012419f833e232a0f1c65f0ca20dc437588bd0dbe37d40f188da833f067c221847508be236a0cfc02511ad03ce225819f01e6450a2a7c5830c5212f4643453b8a8e0d4a272c6c71f1d07a6009800f03d108d61b992ac838b08d40e242ad8be60ab2249c61d119511ee272849288c3183423d401f8886007a14dc46105350cfe22c833e890f18442434245843609120a9c45302a510466638c9286db114c208429b86da0a6a187c67b061d126e2208b24866f10fc4a1428b8cf60a2a112c455066d036e2b6811d1d0e089c11284bf01b600ac24d8ffa86ab117c1ab431f8a7624ea17bc355089200920f1c26d04de1e3422f8432804f232c4798969003a009c23282371312078c18f82f712750d5632f865104da09a418c835512c50ed64d6840100490c3618688851da60cb4760416782ce244a156c5f90a9e171a13bc5ef04ed08de111878d08d61f920fbc8cb06c625420e5c6df0dba255a012c2370396194433186cd0ea607dc01288ef11fa1d1c30384070e7a1f7c1ad836b06e222c447588e705ba) (ReplayFast.packedGroup 6 0x1916933831c8c7f09f464c913c8c771a3469c4121a47a048230ed2b31ee5185e34581428bfb3d7c72b81f31f5d17e62f485a52536171a150c37d030a0a821c3c1dd070d17be22491348aeb15d417045e5a09a0c722f0cf4f0b2242522e7c0470d1d0e7e1cf8a0113d6061452544f3a09a4acc19044a98cfe12a21f3c4b9053e13cc1f384f881db03b43d045bb8ea61e1a2dbc3351fbd0a96226910881db088430d80ed09fe0a922dac75b22f208e22d2c5e91f8d16862c18a1a8b2b1b9c372802487570eac3bd83a28b27332c2e74589999a1ba22bac41f0802332a2b4c6c10d8a0092293c5890e7d07460ec81d08a3b01cc5eb41d183a2008a185c319063a19ec93242fb88be078a0dac01b001e06d20fbc75d03ed072e0e5835b06164a5c293844b05f6072a23ec4e503490bee1b08bf8839715a42c981ca850b01bc0f641cb83960d3423e41cb8ad211f431e855f05f6112c0e582850c1e302c6398bb50dba11fa142c1cb061608a4225845f0c4a44cc950926d088a03d428e864b0aea097c1428e808aeb2ea45d68b8325ea2dca0e5c30b0812110430782290896117443a801f239203ac222851d041e31cc2ba823302fe086405181ca8aeb1fb445685751b8d0bee2b482fb0b270c2c1b592968b03184c42442fb88fa0c2c2b4844b05f64a545b342fb8a324bfc8998b29166a10ec2498b0b043a115c07e92ff22662cd428c86f508be01649508b3f088a0df417d8b1c8ad3149c62f847d0b02112c5a4856904be18f43348b988ad32fe423e844b0ad2183c06786dd0aca11fc28b8cbd1731160662f92ff08f915f62b281488aeb309c3a38c76833b11340ce45298812117464f887b03c620840e5451d8a3a03440678b1c8a3b2f6c0668b5a850b1b7436f8bda82eb05d48b5403584fa0a12006c0350019143601a87a48a1700d43d94437806a14721ccc0350eb10c2e185839922ae2bf21ccc30b08fa2b941a68ac308960d841cc8a990c1e2bcc36e856508fe2aac313887501f62bf428c8101003e1d1437a8ad9159a10dc55b447f819e097c0a44399a5fe2bf2185c30b0a1611f41a6839888a314349599172873311441cc847f0a52455c63945298896455c1318d3d0fd221743f187ef019e183c36e858d176a176c3f08c4507e20d143258da288ff116c23e844b0c4e007c936927d0afa033c0668bda88a3112c1cc826308fa15d42288c73019e14a45da44518896098c307845f0c4a16ac08087550b02300c5d48c3f08ae03f40df824908a21fc461087d722360dc423f45818896098c69e87e910ba1f8c3f780cf0c4a04043078c7b0b022dec0c98b728b0316042ed858d8dba33da2c0ca2f0fc22fb22bac44b073211f4313845d003e49b42be80cf0aea31ca2bec1b304c618fc32580f51d0239ac0c284948aeb14dc23e45578c0e1d1c18a439988fa112c5b3862507322d6c30985750aae2c2a2bac51910ea153491743998c4a040459f8399161615d4130856501fa0ed463d8b1c8733007c9368b3516be10ec1ef818906fa1d1c1cc8579a28a371a2abd157165204042ab8b3f0a262d4a2bad15716510cde1ae82dd066d121606782630ac61212285c44b06162d2423e850b0ad30d34629455b88aa06fc2acc1871589155e3098575245d145e886852c8a17098c3078d3d019e159436e87e30fd21fbc3ea885d18be145c28a80590bb6123461791570fc22fe45cc836101f217ec0a686fb034a020c04486c71896122e2b784fa8617122c285847d069a11f41858557089514a663985650a51155e97f8f9301862ed413086151d96157c294cc0b18e60d8430586dd0291142e245847d0a16149e8ab8c5e8a17112c5cc861517f2317c3128059185e142c629851322ca312a289c36104c202242b3814a8a170d841308565029602245568c4a829303f40a487d10fa61fbc41f9281145d122e23e82d10a4e19a462f44838c1e245a23fc9471a7a2f6a23ec0a50897299c225837108fd112e23e847f17ba28b423e8a810c4e0b449368a03003e29f452692f5089511f6541847d14ce117c8ae8a2d150611f424182f51405120e23e8a8308be4bf45268a810c4a49b49668a7d0c264bd453c447d943211f44f6825d14062a0497f8a8288ff46ac53341a188b20fb40d043278fe21fcc3d7882b064d11f65338a811506189423e8065140511f6541847d150631ec5408a8300b2296c22984410c1e086c51682dd0dbe0d7c23f8a4d06fa20dc240d2e90fc6228469f83970f2d11fe19e8a8283c718bc0f1434b86961f820f1c79f0eba078a23ed1571479112e1a68a7886cf0d9c7c843e78cfe0b821a1c6890941027604e84e503c5050e3b4875f004900d601a814313a9096e2b683c6848f11141a14143806a26bc01a845f1572044a07bc62d01ee096a045c4bf143500d601a848b0aae142c045892b0c2a3e4c7c080c302fe144c23e848309020f9a045c5570a32189401a848b08fe18f497f86390c2615344af891d1d163c346e8900b0286091c4834035811600d42ab89d30a161824245847d090612041a689c30dba144442f833d10ce260c1eac18d0b29022e045861f0ab214a41ea81c112050f562ab808b0ab2187c29481c9132a11640dd850b0c12086c1f78e29082e112c1ea45298a16182410d85288ab3187c28586090436155c22585aa8a6f1464249c15510e9))) (q (q (ReplayFast.packedGroup 6 0xf8e76890251fa238cc7408fe107c6413a047c17703ce3e5c7c68e2d1f7a023c1f1c66f241d0db6062802b03de0cec1b68347868e43c21b6c3f5053e0db21eac17703ce3ecc7de84d71c590db60bb81e71f661ca47de434798aa1584626433b86e6192a0d7c00f035d06b631b81ac82930fdc0a4431798aa0c5621e92fa861f0d7c97942df849e4b848ec425b8c5e0444383825a81ef140c07b402b80563152156c10d004508ce2bf83d4801b0f8c1a3800c8293076c10b402b80ba31840a4930b06d218bc1b980a708160b6401582d1257224fc37491550d860cea015c05d02920dcc0538c6106d2043c5cd930b08160b646188bfb182a0c3c17281a5055a08cc62e802b0caa153c36185ba846710ec36e860b1356048c18a80c301c608cc5a542ad8876371c3a0878484670df422b821d114222ac3f788372222093c16f823301fe0ca40c0818b055a392a16cc6c705020b62187c62f06d2043c5cd930b0816029c1b98c31061e1ba4329802b18ba0c5418b82cf22aa0cee8b4810d05ed0c5621d82ab02c203ec086824f03aa1fc462c88a30e8e371a015c40b014e0dcc1b48765124e085c0ec916900561a5415581d085cb0b9c66a414998c2455c5fd930b1862114c5e882dd06be10fc30586e1021e2e6c10e82e51696052443c8ddd23ee205c3a0837b06fa444460a8233080605fc1d3841505c6078a172c43f0c161b841728c150806450c0618ddd23ee1d041bd891e85cb10fc370837d23ee210406188ad242a371c3a38c5885a3100c1b980a7077224fa156c43726d9065e0cb81a3004508be2208747045e223c6e342ab85ca4aea0a4cbd101a62d2a02ec05d02920aac156833b05a214dc57a42d1862a0cec43a82d1041e2a744f8860d019e1b7496c8af9003e111c56843338ade0cca19dc36d062a0d5419d43b58c2a49d21b6c61524ea0c5618a89e915ea146497f8a9504be124c55343158d9a0c54168801f0c161b7429b89f115f22a7423f8ad0862b072c94a833b08be18942d58101067a1b741d6836d0c0a455c0f183b509162a1c5458a8d07ca187c22b80fd0e8e4ad418a448b8c0a097c54f847f819e111e3a383150823223c5e443e5950e072454743b58366278c4f0839f1e561d1c3418f2c86db2aa44f5825f152d0cee4f88a9d04be2aba199c4b9064346b444b42ad8fbe0aae0a4805d05562ba407c81551d150aae574928f25fe242a153c10d0cc105260a48ae685270a9c38c8292854f3fcc3959026848303ec83241ada25a0c820a6c7050d6e14ea065ca9115c60634564405d819601740a4c0a50fbe27ba065c05d0292192c0a68ab50dbe2bd497f805906aa2a5456b8af30fbe27a4066894701961f8c1538aa6829b01740a4864b0dba06b40a68615088e0b4497f8aaf24ea4a2c57e81e708222b720a6c0f51d02053406880cf151106b60cf81ad15762b1c0c9857b06be2a745788ff11f26158434941ad86ee16ac23c8ff10e561df4812419f86de46aa0a6c9d901a627720a4c14918f62bd20a4c60b0fbe1b740a68f9305a24bfc061927d02922aba0a6c14d24fa31ec5578ac713e22a7443a83610aca033c07d8516829b1b74305927d18f605244f880cf1539052656389f106c215f2065c2d11b4501765748ae715c21b7402c928f13ca159402e8aa308d603e415586f5152234f406787e90faa21743dc8515091a455c0f18abf0d8e0d840a68731010613542458ade80bb27942b286dd0c16090c8ab8abf06c203f40a4847f01862a4430a8aad15be01741da8ae504822ac202ec6dd0c1615941b0847f1522052406580c301fa01645698455043a187c4a681c90daa1fc43fa87f3107e207c3dc882b0f6e017437a83e50eaa0db419987a915c606b4564843b033d017619d873100ba1af444e86570a21090622686150482088402c86250f1a12cc3b2835709ba18d415691ef0a8615a48de85d30ae910460e48f78855703e41558615082113763b285cb09b91046319846b0f1a3a2c2a884108e030ddc88d46f9838607045c546f78dee2ccc0c48b588def06140c38c1e8de31f8c377c86b226d1bb63ef81ca8b7321b42dc46eb88864a2a373c1c303822e1a0b2c14102c912763a3849c8d831b049ba43018386070450740e18602038217cc27d0c7e0be41d446e58b8a1e02371c54f05111b5e4f980d314111abe068881c8d27057480b405f8cde133c02f4661813205a22dbcecd0b6e407a314c2c120b117762ee80cf01a22c3a2eed36f13ed17463498a0701a628c22e0c36312851636305858c804f009c8f843b988020ee20f5c1eb0cc115a611085c0854310e4150454988924b0a270c4e10a9113c630885dc8533097414c44e784ba2af21f3d1670ba10a7e31484b90ba61d94273892f113e162c2c1829f07ce1bec355856909e21aba368c0d314491b160c38c128d830d841b18bb88a0b322c3a7802485db1414176405d89aa017235cc79112d90c6e444884306351ab636786a50e1109fe13f8d148d4709f4070913c8b53160c2d486a3015d16a602480450b511a8e037807325311a6618792328d2f0b4c35891688d1f149418e468b8c52095c0ee811a8bc3178485a467b8bd2179c64344f189e2198c27c466b85121e1230bc7890c2e1e2a331c049149d19868f28e308cbf192461b46599e6e40842c890028ca3402c80d84c72005) (ReplayFast.packedGroup 6 0x97456242e58ea213c2168c75115b50ab65e8835f17f500ae1ca802a854f41e486e83351e110a3672e8e3f066a3862145c10f072a313a100c05915e1069e31b85e4833b0274046c25f0c3e254c14687f101061f5c046821882d32c8458f8b1502d214dc5804169962a05a45448b1f033a2c6459086250b5644cc3aa8b110dba069c3088b1b06aa04042ab8b1d1626228430f81c90ddd069e9668b1e833b0d3458f416996422c541aa8b1d033a05a44fa419d963e189458a85f724da0cf458c8b1b13762c420b4cb1f0c4a0404589861f04c21f843f987b703921f2c22f8755226e0d2c58d8b1107fa446c3a881350ed6144c58b4161887a4b5c17e41598aca1dc209ac36b06ee02740528a3e813b0ddc1b8836b013a04d40ac8b6b069a287c587825f0c962eec2ee816882b302741b8836b026a0ddc5df8875143e14642a6834d02c2192c07a8bbb0aca1774756413586d60dc404e92ff177d0276311806506d60dc41bb81350c4605645208a0b02020d542038a350396187c04e89f7147611944ef9133069a06720acc36b06e20ddc36f834d02b2192c0cac0f51d6104d631186df10ea0a4422e8cc7069a2ae432580f5032a1464912854d0aa604bc9178611033a05647488ea91d5a159c09a419d93ee28cc51c92f5147506561488a41165a2f9c075815905ca301a092c1371c663a040928ed082d30d3407a8e8102c31b7c36e8bba82b303440668b2708362cb20a8c2011f4d04462e880cd16b9037e36f8346813f1b7c58c407b8dba1b7c5b7402987be0df43a385d8802f4a9404f8373032a00a400b836918c100a61b980a7013e4a94205807b089200a413e893f079a0a2c42b830b05a2037c374811102a20bdc3178c60822305a415383ff055900a6053840b00f603640d385710052065c0d184bb02b224c204fc0a70816085c20580d903a2027c088801503460862088c0d9081607640e8809f01be076c03d816102220864028831d0cbe45a434a4195833a029c071844d032a08e2276c53d0c01094e20b825282bf057c24444a789da01242534509861a0d4c5fe4503880e3cd2277c61f0382156226ec4b9223d1336220843b13f1053e05b814f124911463ad805308a1130e84a84998e561c9438c90d921b63a1486e44118f1e1e44012439d873a34f20fbc1f708d248920fbc1f725c90c5e20a8f8285cb10442ab42d980e613020a0c12305e9025e0f5821900b9023e26488630125005e0158b9b182a2d2c21c821b18ba00545fd845718c2005c5e882dd261630c424c8c0901f6204405381690ada0c5a00bc01718aa01ee2b684c2802f305462e930b0dba102c00b8c59031a023a00bc51f01b2005404b804d014e0b6435f81d5002e01ec0b082cf02820b940d2866a885710ac81144c3814e08d225cc6b90dc512a6292917887cf0f9c25490ef09a64362254c4d712f912763028de68933087421d837d1b82093a249c6070e8e219445185df0b3214242ab446d85ba14e217ad295014a29a417a8a8484d3492c2364175814a29a2076c61b0f420884073878d0c5e15b427f8175093203b20bad30902ea09a2245c5af179911f62038f6e83cb1bf40f2847d0f090b7e22b82de871b01341c644818e960b8223fc0cb0d8a03ce0c28189168d025e10a8217012e03ca1ffc02107fe065c2a4419582c20654156c0d905590526053814888cb09742ad40e58ada0392223c0bb1e6d06b68bc81ac87ef18246a142ab8c0e127206cc0d905550fae2f385f887c7102410b409d88be02721ead07921b204fc7d543bba1b63d8c2c890fe871b05c40db408b83b2022a1c2c6dd17990db62e88a7a834f069c01443478dba2f7a19dc6af0c622dba118c43d1b1208c2193c4cd21c90be67308e2b0b66395216bc4270832375a15dc2830ec10abe03d82d28547341c151870f0e2a43da151d0fd0e4243e214fd0e10b663eaa136c64d0c921dda100c2011c5509a63c6862f2461039630d826d01ca187212dc3eb12b9091605382d682c7039c89e4159895213e20abc74105f1042e06780cd1785031610e81bf064e0924195832925c502f605e9146802b0ddc00a802b821e318200ac37318c23054015825b0029023e21d9018802b2f44630835b17f603145cd845705ba1b7c10e843b1696005465380a7081615b49858c3106fa0c3c41c82450186208c24d816318b2043408581d4802b183c22b82dd0dbe087421d801501f64c2c618837d0776120200ac6df0f1a087421d82dd08ae4c2c618837d071a20dc3f888a1129a023c62e801518b10316072861b054610542b6853303c5023e3a38c8c80570ddc0158c60809b004c00781ec8057043c089802b06e60cec062826906e6031419d802b02ae023c15d804d06da4bdc3b38782811f0dcc062833b00560f8c19d8373018a00ac0f7815702b2057409182af07ea023c06281ef053e0d1a047c3d5011d055e0158c550dba055c19d826985921b1c159836d08ca1d9c1c2826882af0dcc0ab43e789de395a1f2c0530949055e0ab833b018a00ac1f1d30b06db1c8c864415786760abc15d82c706da055c1fa80c5005607bc3c6812307c6313431783e509660d5c3b285450a7e10541fb8ca5047215a411f81b50bd20f9a1fbd0251c66133c80743e583de05dc0f38fb687c707bc261808f06ae1d94315841507c6329411c85f9047d)) (q (ReplayFast.packedGroup 6 0x67c01a8c1c840f061c1038d4c806b007c5d380350fbe29d20cfcc6f0c1e110424187e30fd21f9c3f7881510ce0aac63480eb174e187c0e0894d04960a64117840f18020fc40cf834514ea2f641a685c118c900d60e0861f0ce230044a987f10fae19c4600845707f2251c5628bd902fe0dc401a419d98de05cc313816115e231b4627829124da007c1188c69183a098c1558a7510d217dc1ba87ed18ca49c45ec4161989e31b46378161174e18f494b84090abe0c44118832114ea0d6c0ce8c6e864315cc637431185ea05747c9416188ba45741458a7518de1f64117829104622f64066836302c2456460041618dbe183c220821b08a60b74236830f02c21d041c7837b02fe307422183fb074d0c16624839d17250b8e4fc80d11665042e08588b685af0cec36b8a14857702ec02e429b8be618e20bac17515362b3c0c68af682eb191c0ba8b36811f023c99d423196ae2d54312823115260aec598843b05362d4c02c926d045e2d44183837d07be0aac3a392b085772d5c19e8b4285372d5c1aa8b4284632d5c5aa823108362d3a118cb430c4a49b45a882311152205422f92a1252e11140b481350fbe0cdc4fe42318dba2d0c2ab9133166108be615829b186608c461c828b02e630ec97f833d25962cec607822f18690a6e1a68c38846330e411881730b0230ac118817314aa0a4459d826315aa11748ae8c2b187208c40b98a5505222cec61986dd0aca033c43a864b01ea3ab42a68519187508c661c823116764bfc61d423194aa183c14d8be905762f1c066835d05ba1b7c11842bb985631ec61d429ba2ae30ea143c4a517c6128a13ac229060e34fa016c02d0056329a137c2dd06be491a12cca8504b20cf45344259822629a212ac27d09dd08ee30a823b221234e4036825884a310fc5e8416382c648ca097c12f00b9080e39a8327097639520f9c7191f7d078625284a30d1213c20efc1f30df230fa0eec611158249b20d8d26d036504be0d981ea82230fb422d836f08e2106414d40f785e204441b6408f85e2023c51380cd169d03ce34e923a809f01dc027873724e9013e03b804f04a2031e50d85e92525013e027868b009e18b407b855c80d3034424580cd1689014623f80f3165d013e03b832100ee01a407c83330d36031c0eb834900a2013c035822300ee01a4199869b22b2105c1a481d7096e04bc22481b3060e3cf4388870d0e323ce479d8f330d8e0c42097c6c106f2192c7f8870d1fe5013e02e8291088611140d983070c9603d409781b1011e013a0d8ce6b04c62d5a097c0f50d22289c7384051881a003c8ac812f22d201dc034862d0666031c20c81d7069201740288291088611140d9864b190606c44448009009207ac23782d28363192c0d9805d0362174c01286c70b9e21ba0d8c5d30d02144433e877b0a290146007812f00ee01a4316825720ca1504199869b018e075c1a4805d00a2122469c80490476174c0d881dd0ea6113c5c2867d04aa0b1c28a41dd8832141422483b08363075c03b834922b20ccc07c8489001e34e411d804900ba06c43c58513058e10041cf8433052506c602e82cb059a0aec28b8f37073e09bc7f64051881a003c8ac812f22d201dc31680f906661a6c06381d706920174288806b03ba1df40f58051036206ca0eec05d10de014c25082e3074638c470f8433073d04be33d812e818f01a420e807704460b3c832854123cd01a603b806920c9023e0688a2680d301dc07c82870ade15cc92481df03ba0784047842f084e0d240eb862d0446045408f811b0a8201a41678511085a080c06382d700ba07ac3be886f11120eac1d18e311c3e0e7c13a8432818f047c0eb8275085a017406382d78366100488e877905ad031e25b842703d61dec3be8293060a031c80e83070e1a3cf2101c4891a72011c1d58275040612dc1838f368407011c02e83a905960c2c32586c1040610cc7f643a980ba0ea428bca6b0867098c5a643a9809219421d1c089073e3d742678f6086130fe41d142cf8c223e2a143c32100ed0a0e1b08bf684df0d8413742559a723e12101c691073e3d4a047c08f00ee17b493a408f80ee0d2434d90650c5a095c08a8069011e088c21984750a220fe4184412f80ee18b431c40698c2a01a4538408f80ee0c8403b862d0a22088c03b862d04ae41942a080f904aa1a2c1998cc70d36456421981d706920c242e1812f0c0218444168283036212dc04783a90ef23ff47e68f3720361b6c7a1408f896e48a4167837905e2402c7188fcd2006023c7ef41b1905a017428b81b124520b3c143837905e2080c29090c08407080c35a8e128a4342fc83a904b011e393a28bc3a90ef21456328851303fe42fc86384c72181144e7ae8f61098e3d6a12ac223086618b412b85d308020952288c84f0c7112167c4904b03f638e21c3cfad218207ec72a426f96462fdc2428bf484ab07841c34077814a01da0bac1871849034606780d102d101de0158a69022601dc1aa851080ef00ac0eb817505222a148ee807683af102c0eb862d04aa085c10a8115008a09bc290863d109a1446015817487d30fa43da44ef88920e0c3a583a48977132c72c432789ae0c9a223c5e91f0d10f69858c6083e71be40df8ba8817702ec2238e3103e63dd21e6c25d09dd0da65fd845717350c461888588868f17ac4ed42fd830a) (ReplayFast.packedGroup 6 0x5438e80370e521cac35d840b18c21e3408180ab0d5603b4014817921560bfc8e381330635040e157869681db029412c80a9002e100400a815b06322f4205ec1e702ee3e8c7ce8e25015613ac01484c71f35005e0548c6122ae02a4052825900562e6c0878c31002e2f4436f825118c20ab45fd80bd096631740e4862f0a3e1e6c081864b037203b40d2410385ba087427f856d0aaa0f1c07d810d05be093c26087110e2e054c36490c4817b02a400b8bd117f60b7415680a504b200ac5cd810f1862115436f8251043a318437d80bd0eca069462e86c7039203b466f878a81db1b1c07680150e9e1e2a076cfa3079e09141d640bd8dea029412c80bd220203b484783b707660ce2076c01502221b1c5e540178152318400b915717f5005e052825906e602a40158b9b18c20c9408180e3022630549858c31002e03b457381bf07be04bc34c831d062e0a040f1412f8966079c7cc87191f51044e052825918c2038c11083730f1a09f4351913d0c7e05142778253033606a421086d30a1e1d3c2c981a501321ac43ce41038152029412c802b1736115c1b98c611696183c0898ae7194e04bc7f28155182a4c2c61881bf1eda0eb40f3831f02060d5a0aac4e707be31743ba8c30825f02a405282590056044c6538ae7169611045cd845706e608746308725025e1fc411e843d18ba30c42598357037e040c1248c1506521fac241412f8882183c3eb88a309061e5c0ab8c148227029400b82588223078c170875d0e96263c15f8782821f02a421e41078152455c630410384fa0dcc20f84210ede332c0b140e188aa06fc17e40a9814a1f7c12c405183de014204ec1e91fb9023e27c8203005101de4378028806b123c014c029258200a462780351896048c26f8356806b00a46278c4d00b201dc2838035005231340898231045e023c182928f14c1023e0148c4f011e043c530408f8052313c2358077006a044c1188441189a0a5406787e90faa45645f98241020501de01480771891021e3788d4c80ef00a4626856b0c2648bc62740358052313462786250baa05cc0aa80f88053044401a8173072a023c104803502e603ac00f80290396044c118826314de291c3a382ab10d21ef4150822f00b20672014c03502e6023c0898231081a08bc03b801f01d649d4083863d0c06184c2b9805d04c629b45378a4708821b740144077806a01dc0b940358222021c01a808f022608c400f80eb04e9021e04380350222044c118809d015234f41a68c168153021c088928f148d027604e80350226120c118409d806a023c0898231013a279c578894718f62aca04ec08f00ba04441008af0810f02a4043809d07fa04440898231006a14b40618d3f02fe110c047821b025e01745788aeb13ce058430986250b56117c1aa87b10ec61f34117911b03962acc070894d0c3e15fc2ca85ef09e61fc427e85de825f02740898231006a20d46348a6f08be251c88d837117a90276375833d02224b64088861108861d441fe878b0f0a1a9c3bb83830e760e941a687aa810f00d4088808f022608c455284831a7e20d45bf817f05ca2e8201ac24b022204bc3f388670fd220543f187ef022608c410785b1051600d45bf844108ba190407581bb1832021c1fb83dd0f2611d423c84451782044c11887df013a291c06692d0806b04443f187ef041e16c414587e710ce007c11283fd0b6219c45bc803516da0dc413e8b68806b044c11884410fd2205436f831525a22e7c01a80cd0402284a112c11304621d043a88224841f083c376828f06aa007c5d3420f822204bc3f4885d0fc61fbc08986ed06aa083c16d822f08aa1f840df8a75183a09242ed80fd18020d341b38c650ba2163216dc3f10eda1e24147911905660cfa147c355025e3072107d28f022104be3f187ef022204bc10782db0516072c14787472596319a145c94d05150b6e0478aed129a0584117420f8222023c107805d0b022a92107c111025e0b6c43a820f00690b6e097803502221f9c433812f17460aac1e98ba0851f1f9c411811304620a84145c22f00b200d2112c3f7174104be097822f0222044c1188389011e0d54145805d030a0f7c1128ba701d606cc28142258fce208c089823105421d0421c83df06fa1f8c41387ef2222086c0df8455044a0cc41df841304921d54600828f05b603ec3c0878508b60b241a7428b96ea0442097c11102260e2404783f10eda1e2493a92d912d6184c165812e849704440478208822331bc0528a7305162e94088822f08aa023c57781130462183c22f835718d6139c3808c1a8223044c11880a514e6183c1458ba5011e2bbc0888bff08ae31bc3ba8c6b09ce1bac60d408f811e05cc42691590a520672047d29706ee0dc41798113011e03d4325824b1d010bce1a682f3252e0c1c00a4113a52a31340898307867a31ba089d29502250bce0528a728227044c626424b8dba1b7c5e94209869a0172100c6250bed05861008aee820f05fc93d8306806b00d4118810702c21a7c60e416198de00d4118816100d62e9a0b0cc4f02c22bc463681c1048600d4118819d25be08bc0f383df08f9041e6348c4f18da0584578819d006a08c43038c6f0c2a0a447c092df174e05fc11781070c3e115417987a90412193c60e875507ba1d049488783033f0afc5864035833a05845788c6d189e)))) (q (q (q (ReplayFast.packedGroup 6 0x82400a423d8ea246fa0c1c553111a060a11ad0af212a04bc8504233882a488a118c089044108be5a38035168908963c5911f01c6121a110c0351ca1084e0998ea6841f3c24786812f1e3107ee025834d234107d675781d39d3e04bc753417382e62d1a0a0d0fb025e4382091c1f52606048c1ad91590d82075c0e58141240e07343ec887b1d16046c2058694828316c48ac930302461b040fa814106b61f64313840b03f621240b2827d089213bc07b8613041e1e2436486c307720c2c356868d03a645a44b08236841f3a24682420382461ad2100c361164507ee424861302ca18f407587d90c4e102c0fd826d02421b2436187770cb6480437481d324b2095c10b8027062d07ee20588490c26059407587d90c4e1e243c286c90d861b1c3a9865b24021ba40e9925904ae085408a8341062d074e0e981cd140a45a42ae8695023507d68ac81f5251a24a20fac36106c62ef20f9c56b002906ee2b98014835f09740c9410184c6098458340cd972e2ec463d8b71035e285c5d792ff1612033410d862502022e340d4840708f20cf409a8b8108a60df436f830e835f1f7c5cb41a9888210fc0b441a79f6a3eac0ae8e2a833b183401a82328337169493a41899606033c5ca417782ee406a0c2c049050d05de805812f20050566220815882eb29940b9c25f172d05b60628a6280b7184402d41658bd60a6a0b1c29f219d00a626d802882c31364014415d89aa00a20adc5630051055e2b3802882ab134c014415389a200a20a3c4cf00510516265802882671324014412f898e00a208ec4c50051044e2578028822312b401440cb89ae00a205ec0bd21c902662e8809880a30144065410d88860c22085c15d028d041e8bc81a680ff07bc03f40f380c603ca07bc01b07fd03b633f84a681cf014c25280e5869a0052071c67f07c9036600d81ae81ab199400a40c5972a097c5a240bf8dba2c1a052c0a504b102f67da85b321f502ae2158f74815318842884089811200a2050d08902623bf204cc0f717bd021608582e280ff08841118061a346284412e89fa802f11cc00b815080bf166c1a1403784260aea016ce4703f63e7a015c3e709f600a2012c5610051005e0fa81fb1c3d00060008889209a146c1774015814a096400b802508020052012c0170816005c052825901520094630802d117e1df48f184b30056079c0bb8036805b00b405282590152318401291e3096600ac156805f03ce05dc7cf405f8816005a016c0a9002e00b42058ae6805b029412c83730152318401291e3096600ac0f781e702ee00b401bc0370e5607ca01bcfa50e223e82016c0a918c2009400b877d12dd009600b83dd014a09640548c61005610041fa840b15ce00dc04c805f0e5e1c94012807f0ef60184042835706d20ab420a8b9b182a2fec1be843b018a00b4071887707d608e2030c1e702ee01847d886830ada48ca03fc02500be005c052825901520fd401b840b15ce1004630802b00fe079c0bb8fc122ae02a4052825900560da415687951736305462e874709ce31641de8b4a80ff02a463087650f0101860f381771f79009602f8017014a09640548401002a31843bf86c7058600940f180a504b202a463084690ede0ab2012c6a50d9e451c742802501ce094c1e4841501a9017e00b80a504b202a41fa8099006e102c5738401002a00ac5cd81bf00be01843bf82cd01423392030c401182a005420583f51b1a01fc7d08e490d560b040b8903f1ea206140c483971696316485d86190971017e00b80a504b202a41fa809908162b9c0158b9b037e00dc200801518c2020c02f80a100fe3e8404291ef020602fc343923300c208d2050c6cf0802005420583f50efe1df436386a505861244742802501ce094c29381e71f3d017e01b80a504b202a400b8401002a318401580a1056e1dfc85a879300be41ca050c017014a096405483f5006e102c200801518c200ac85c807f06ae02a405282590dbe1b745e88c5501ce0c5a04cc0a9186101fe0f381771f41017e133840b07ea42e4076877f0efa1b1c35282c30b620d5c85e91012082107c33b87330d42149c1cc86cb004900de05282590152005c200801518c200ac35d872b0e521c7401b810700be01fc8558545214901fe12c8401002a102c1fa878d0156192c91982f105021a1406c807f013215148534099a13e390c81d90910a9a0ad4050809902b6099402080931de241b40118e950ff2018c0b680b30a1901fe041869705a6015c03f903b21221bfc3d640ab802a02ac0418061213e4554169855302c901862a28060815715b400a8e45213e02ac0508099245604740728ca7036605d4799405f8e3a1ca439586bb014a096400b8401002a102c1fa802b0956043405e805f0b620bc4088864b228e471c2b6866705fe12c2088c0a504b2005c20080150e56043e38e90b0821b12ac05282590d76020c26780290ae2023a076c1e702ee3e8a02fc05f09561c74394872b014a096400b8401002a102c1fa802b017a03b43148e4481db029412c80a918c20d5c2108415002e1c7439586bb0802005408682c101d904367258e350d9e2184140923300c315dc29180610051017e255871d0e521cac05282590152005c200801508160fd4630802b04e2017c05e83570eca18ac20a84210b9a02a400b80a504b20fd401581070802) (ReplayFast.packedGroup 6 0xa4480540a1864e0be4190806305964a5c06a80ad014e0284054ca6b050600d462b40a18152093c165929701aa3fa42a380a081530c9c17c85e906420b2c94b80d50d8e093c18a80a70a8a48cc2e385c91fd21de4105835714d5028615c82cb0a11018e165929701aa0ae416682c5049e02b405280a7010607bc08b8779033602a4193820b0a8a151c14882f90142018c157830d17e102860508a6a80c7050c14a8eef1e9a41ac84e839100c622520a1c1430e323c2a0a1c13114d5045e04180ad0d76093c2af816110b21f5c165929701aa0b34053814305ea0c9c3c2860305f2075c74281170b8a08540bf8b9d14d62d34101825f0459045e18a80a7064e17a40eb816505ea0b2c94b80d50572028c2e4900120ee42442ae90d303a2045c196829f14d5050e1659297059a1b1c12780a7064e1e1417c814305d60b0c69486c105350b0e2a2854d200243448488f0502620b0a157c2af1fb10d9e01291ca86bf0b2c84a435d9eba3d6c0978f6086af0a0c39283ba86ab160c1a840fb81f605d20a2d0b30e1a42c209dc13b21aa433c0a290d8827704ec871812f21dd04ee08e815321c9005609d80148143028400a4185830a0052063c0c70029066e0cd801483f707ec00a405b80b60052112c22500290d4644c8014869b160400a42d185a200521a4c825002905960b2801484ef09dc00a40a9815200520d8c1b100290b3e167801483bb077400a41e183c2005211dc23b00290d1e1a380148683111c00a427984f200520fbc1f700290cfe228801480cb019400a4027804e005219dc3db00290ce64248014866f4bfc00a43338ce60052035c06b00290cc62438014865317c400a40eb81d60052193d27500290c8696c8014863f49b400a431ba59a005218cd29300290c5e8b98014862b188400a43118c460052187c61100290c263138014860f15bc00a43058c72005217fc63500290bf630a801485f3184c00a41fda03a07f472d42f3802a17b42fa863885bb027c131869085570ed400a42a18b8a01da125c24b14d50a462a2853a850f3b2c00a4259a52a0052125c261173908a62e6838703960be40998162804b055c012800680ef13dc03b421d802a17d433a402d805a3e6210dce31201604cc8014201a0ce003c55041db83862e42064c0c918b505665328ae3011231641a6815882d7354c296415995c631448ac828318b205645a392ff18b5056613181588193316431e846b18b2189c06490648277162c09d41499abe0802052c0a503b6092c93a40fb806a05b2052c1490149034e1438c8e80b309643668058816b0fc4221875106fe44643c582bf0749016605a80d300b2290c52c800701f6017436e816b0896035452f40fb816a034c02c8a4314b2001c20492f5144611146888a5e80b3034c12c805901f629440c68a7e81f703ec12c8a5d02de1d0402c8291000d03ee069822903660e7c12c8059000e4a2c22280f50d22192c2e88e7081a71bac12c801f016a296450780d300ba097441a87e310d6297c2d580d50eaa112c180861f226d034e8998a5e816b096436680d3016a29fa069c25901a6086c02e40d381f6007c05a80d2835f15342a3804e81f7087402e80fb016a001c9488371026a28c40d78a1c8523118451840fb81f6087612c821b84f205bc2c780b5000e00d41a1928d0d22192c11480f5000e1744751416f8812096494b878b0f0a0b2c10c821704f2038c446928d0d22192c12840fb816a0174069ca510e8e10e40038579054102d6003833d016a034c07d8a0d25ea31ec50440fb8a6e0962069c0b504b2034c29b80cc81a70f4c12c40b581aa112c22a833d000e183405a805d04ba139c23b87f10fae23b463d8a20816b0cf411484cd016a115422f82590c4a086c0039297254249b42228a4b14561a441be80d3061e04d205ac0d50896072430f8455067a09642d5875508be08a410d80070afe0f3402e92a1088a1a4432580f5016a28840c684930b7102d60698eb0800f001c5248a63067a29ea003c29100ba29ec21d80fb142a087412c862500b2035497f8a57089627fc1be84550392187c3078a6308be16ac950926d0eaa111453b8a290d221d1c2bf818d0f2e228445388ab104e21ac0b78837107a208c88883c30b7a02d416e839b179200e4003429181f6285412c8a7b00b2035452b844b0c3e038497f89fe81f7096407d8a5700b229ea07dca7b05e6292407d805d07be0df4531829113fe0964313926d01aa29dc0e582ab255e126a179c01f14c503ee53180fb14f509be0eb805c81f703ec1d08a2881f7096423582f513fe086c22087d914ae419407d8a630a3244cc37a8a4906fa206c1378a3885df018402e4249825e0922172c59f20a10b8e16582b906a10b7e86d90f7025e439a16dc09f04be01ea169c54314090b0e36e8a6285770b2c15c8419082a0d442a6823281433fdc0509089004e04f474d42b7882a4a0a157c3b720450ab686f90eb0266397a14fcb7704be2c8a14dcbb7213105d60ba8b46852b40f41658e36851f2e640df8c2e8517032c0b4800921ed0a1e6f280cb1be10a061e9801484fb43dc87381471cb509d672d8271a1b6057487b42538376093a128ce5b21b604cc873424f8c7a00520b4c15521b5027e0b486e1013d092e2f385e9248909267d581f9217d09160ff81f11f4d09063b684f48413)) (q (ReplayFast.packedGroup 6 0x3d2060c0a5252e028405382f5080a4bac18d8d110a8a0b2c18782f9088a03d405684b502ee07d42a68200814b4a5c05080a7080a093c05292eb06360cf4140854505960be43c580c501d2198c05682de814b028405382f501ca03ca050c27901ca028420487890f16086410b812b111a01da050c0a5014210241278253252e1e1410c82f504f2411410d837101ca192c000829500f622bc2a6870d0525028694b824f03760bd406080cb08b235fc1f78219042e05c43bc92a104f21bac52e8329038a086c5f0836b0022039417a816f0c96028409240cb8182022c12781bb05ea10243bc83290432085c0b88279033e0ab4946838b03da0d3432581548183093c274840901ca0072052c0a509c6093a052c6a9011628141f1408b814a09e412983210812093c94b82ab064e0be41658169011603042a285470b8a1e1494682b3026a03a4000826f0b6d03060529297064e0b2c17c82790642102407682ab04a6086c946864b04de0002045d2fd08420e0419385e9049e022c0b282ab252e102405283210432065c0d1819f0ef203042a28ee281831de477185470d5203044748160814b0294426824f01ca0c84202878b0cc6045a052c409042e086407280a504f21e243ad82a0814b085c0ec82f3062a0c3c2c180a503a9020e16e901a80b311e41b8850704a603d40688e12805b020c06583c50d8e06ec188802d00b201940b38a06805b06ec04180cb050e1b1c9198a6b03de035498580f912de072c0f383010efa00b438c8fb8850f020c065864b0d8e48cc0f781bb05920afc1b88a6b03c6035498580f912de107c0e581e706021de448684851f4e3eec1c98a44819706ec0658006847708ec0228489178a415a13ac06106ad09c617e8cc884a30abc25a422d8da227ea100c127041d07f616d8eaa83b70d5412985a1091201da0cdc0e5053612d205fc0bf0189065602e81ff06dd05563c98000826f08240e08b9c81c706cc8c8844319c5032e36e8000817f098413180be818b1b74003407f991e37c40ae8dbc807b07040ed403180fe31fa000c00104fa00040188250806707cc02e4031862219fc18f822d0609007607180968003000400e848d04e9007618c80310a8e06ec000848d003a0bf41878f1b00664074096803c806700c418782fd03760004246801d006600f60038035140201645324033806238cc2a380011e360bf40dd848d003a04c409b8e4b0d1a03d483380d506e20c3c17e843300ba075c062803502e500c672d800102aa43c200ec2f903e614c2000c0e5000200746ff8dc50cfe00c200ec0011bea032c29e90db006600741678009005e1e0200ecdf5006622242a3854510ae152c100801d007905a610b877d033503ce02c8a06819703cc065816921ad03ce06580011bea065407982cf00120a2c87a419580020654079c20121ed00f68318f1f2206421c8828f6701e6449c01e41958bd600046fa90f70012038c26e40cb800237d47298e63192e19fc07284a1094a0c3c00790671f1614f414340018002396a019c343062214f42cd402f83e614f444682cf0eb600da00ec3110a7a1672000c2710002032c6fa8df721e200bc29e81f3059e1d6c00e402f9bee37d4188853d03e6152c2ce801d83fa3d8a000c0cb04a643c400088572102151c0f985451e36017444490fd05ea41744848807101a200c01987c50c8600bc17881948003032c8788df71bea0c54000830f0b0613b2000c3151bea000482e84a91d62151c0f9833f1e360d0c7b1802f003a43fa138c6bb04e10dbe02e81f91e51078602481e0820b07e40828fc882830504876436d83e6128a1b4c1ff03f23d744618fac86cb03944394153a15e054c84a4145828a1c9438c90fc865f0cb41b28369028e3c6419790f886d338641978e5c86cb43a41978f0c83d312841f284a5006e025c19083f503d10d5e718901b02ba400a19ac6dd18ad0a4e874829321b9027e03d825d013d0cb68578e47028e4282191c4311fb90c36360837904690c2e0cc90c085db3eb47d5812f1f690bae32582c505960c2a174ca3704c62c8a14fc29f146d0b76718814720150b6e74f81531d5d0b0e01a90d4855f0c5418785a885370c3c143426f852a0b74137807a80c30184485429382663972076c82901da014c10c422d85f21282113c311063d06660cc90c683a307445354199825e42fa031c063015a028c07283210945018e0eb801581ca0664053824f00c6005417a8321022e0354056822703a205da113c5450a8e089c07d8ecd173a315c14980fd006a0d94603422783a24014388900683a32e7412f8b4c8333029c1278063022e035453540a5844e0c8a00ac0a705ea192c05380ad022e102c06a80a501ea005417483790d8208d42a284bd05da185c4a74015814e03d4056809b014607440118215002a06642a2822d02ea05b401a829b1d421c44759429b82da0344535422d81ea39fc0348a6a822f035418a80a700ca4a5c1b88135064e0ac417c811701ea151c2a2822d013239fa116c64b045a02848438f1f066a440a116c0f50c96026411642958d22097c04f422d9cce3acc19a870b1d21058601181b705da14120a1d07f21f20cd478c4117815a05dc053884d06e2192c16f80a185b61a42031c2cb015a029c94b80630142075c072825902da00d4190817481430ae4165824f0142) (ReplayFast.packedGroup 6 0xc2a002c07700060d6c09d81bb015248a4244806d041e00140e5800b04760bb40e0817702620c040d08a10801701dc054813b037648a4595823d01b100160548208800704ec0dd823500ee02f40e582c70616000c15e8077015206ec914807102be0b1c18580050032002c09f83d5025e41ea00ccfad025e3eaa005c1bb00ee0b1c185815f000a02a49148019008a002c0e9810b0e3a0b7a005c807100621c44068077015248a4036820f00e2015c059800b219e41ec82a866d0076099c13d850b071206f40da809100b9002e05988090f9e201c401812f20f2414c133866f007210dc7fc81c705e20424192830c800b01dc054922900da083c038805720b6439486c8fb520fe099433c8041108a201c40688711006024c13d82f1071206d42c784970a0e01742d181bd03ea02cc285400381a204ec0dd80bd039601dc11a80051ec2439486c81130222002c82d839108521fe43fe87ff224a1f243ed82b120fe00fc04a884524720c940a08fb5075e01bc04e82f5014605dc0018eaf019607342c289730675032e192802303da02dc7458cdb028500fe87288c520fd002e15e8076800b034406580e101c63b1c82a4003807e06ec1158003031e00d4002800b052e035c1928fe681c701dc15e823481c304bc06580d100ee08d415e8ec720a5034603b8235058e0316062830a81973d6c0978f5c817b01dc11a808b04120b1c18580bd018b05dc060c1ff06b902f611a813b00ee022c163830b0412057c3a1817703f23ed41248368816b413482280e2815b098412e8a0081570184055408d8dce0a3a043c2f9062a0bfa042cb2b245101ee12781bb04b201ec62b80850cd205b2042c07b18ae06ec06a81cb261609640038b45185a110404281c3060e0224103828118a1021603d8c57010a19a45ca408580ba06ec003825900f6315c5a280d50396157c8ab8bf506c2102c046407b80f6022c02e82590376001c042826316b90216188808500f6022c02e82591756007c07581b10dee3cda042c08b00ba06ec003826100f609642af8b5d010a308c24187e90faa021c62080ad07e2022c02e800704c202d4123834506b633cc60240b596ba001c04c8bdf06c605aa043c1bb000e09841ef81bf015a0812042c08b00ba06ec00382610abe021430f81cb060e02240438c410ce230141b0814a810f446422c825b05660902042c3fd16ba022c02e81bb000e098404280b5223231c441a87e30fde28bc09a408580ba06ec00382610486310422a8465037e2b14638817f05a21d440f3878b0b5a21cc0a8407b8116017412c81bb000e4bac154930b01aa1d5405e83ad03be040403d8c7b080e0214904854d026a03f475e4085835203540e5861f261603043078087010a0a640708beb03ca30f2042c0f50c96021424a8e7481832cf41a58b3280f7022c02e930b01aa077c15483ad18f6192c07a807b05ae39d205ed2eb0a9a22ba056c3070111018e05680630abe02f40cd815280c702b403181f3214d018e853806301520782031c0bd046a151403180bd046a0b6432f82a280c702f40548063030a12ac11a40bd86ca02b412982f50152022c84a8fed017a03940ee80fa817b02b484a80a9011602f42f080350ef20ce42fd82f918ad02f604580eb019102a61058074814f294c0e48a10814b16743ad407580ea1f041278307049e07cc12780c104a601d4052915706220c7c25a80a705b20f640a682c70f11029e17a808b03a205da052c253049e0c4404582f510e60c7c05280fb09320d7a052c25306220c14060924f03960bd403a81ef01561de4363877d058a0ae415d80a50e6e48cc6aa80f50bc5029612982c505720bd40f7814f0bc501d61298074813712d40bb40758632030405280a3015a022c17a85e9061e0be425a807507b202f404d8d7f240e08dc13685d70816048435382cb014d026e07d90ce80eb093c060809b00ea45f416a4075815a0be418784b50bce17a406080a50146022c0e582f502c603ec9038257046e107c0be8211015201d416587888153022c17c830f015102f617c80ad061e12d42f380c1014a022c0e582f5018a058c09780fb017a095c82b86c705960b1420a814f00ea191436040c58816022c06081cb015a044417c830f096a029417a80cb1afe03ec85f8499212a0ac406240cb815a0be418784b50182029404582f51a02032c35382cb014e481c07d84c2814f0be405340cb85ea085404581cb02221e2c91e8199018a481c82b829d04da1d4a062c0fb1f56041483c40c180c60c9c255852e814b02941f98215039602b406283d90182072c05283f3015a03147fe8215075e028c17a81ef0d8e1de416282b920423f341e8831101ca039c1f0831f008200e40db85851cf902960e5840b014a03163c4924f0155029607280a4818305dc822878a814b072c20580ad07b20bd410a80a504da0f940bb86a70596029e3bb9201078a0512052c31b014a0a043ae82f907b212d40bb86c703c60694170841503721cdc0fd82ea814b093c4b785450155022e12783070115028620b859681170284072808a81434a5c16580a08117028405380c105ea022c946809881170284053808b0a8e0bd494b80c5062203440fa408b8142029c04582f5252e0314052840501da032c1ec878881db0c4405080d1863e12d2065c20f02ee049c0fa40c586e2))) (q (q (ReplayFast.packedGroup 6 0x1b0c00681cb0982008417d803c801b0c4403280d501ca01ec006808900b1004e0088039027207aa008c789007203940028011004a004c45781af049d00961ec80028027094c1888065011600e40728011010a0014062825306221e24032808b007203940088085111a01cc05780470622094c91e878b0072019404580a10de6043412280bf032a2e147ac40118622094c0028065005601dc03d895f0a8e0034457808904420334056835680170394005831104a601945b080f480172d84005400d8622094c03280f280170c4498580650c96002c06f8eb08017094c04c400980ea085a002c00100120d0c3c5400180020094002808f033604ea002c40b04a6001400580250002003412c801101060ccc030401184b200340128001000a002c457927d03e6020c03b805d0022027c13e401186220bdc452400d84b2009400080050016101c0f9811f00990016129800b004a0004205840708020fd40068005178a01248f780c7000500161298001004a002c2058407080200340088049015e01bc06380048023094c005840b056a0b1c1198001004a10040018235041e0044057806f018d0046129800303b60114021835d03ea08e4094839e801b0ccc129823b02322f14914804906ba000c0ed80508017094c0128001005e002c205817b178a06bc0248002801707cc0008025005e102c0088309001a002c03b8541014a0094000807700160034017840b00220c242a0805f0066004c251858700b500ce0008025005e102c008854d01f201dc01984a10f02013c1e58036806701dc08d849f03d10046129800d001601dc0088973062207cc2a084a3061e3e2c2ce80dd006d00be0f982530066102c012800100ee0c44017804106f210041fa805700d6019a027d1cd009e09b2033d05703d23a2c13991f50d12473421087370782169c0d6405784a60de4006800b00ee013417e844d0b6a06ac252864d06360a9411f830304d1013612982ef01050106129805d004a000403b88af060a0194187917b010602fc13e402f880e094c000802f004a00cc197853f065a0c4403b8889001a002c36083f5020e040c0264033805e009400082c7080e0ad40f98253086a00cc8e687f7000608d410781db06c20cac0038a65006a41e2019c0d500060a0425a402f8066101c1298025000200bc16082c707ea015c03384eb00da0104360810f215d01b612981ef0092094425286890f020c6c1364067804a0004193800280af094c17e830f05f20ba404d404d8b3a00da020c5230d1d00be01280010106094c12c82e8804b094c000802510ae00bc2a3840b080e010402681f300ba0c442a2805700ce0c141ab82fd05d1019e0a182a702ba0a3202bc02500020c4420082d907b21954324878100ab0c7c3a9404d805e07cc012831100990106012802f00820c440f9804d863e152a020c02f004a215c205840705220b1c0f9805d22ae0104187805280830004017802510ae102c1fa8291058e01fc8ab85450a7a07cc188854700821f04233888d00fa37b410683590f0205e41a88534808301740f38253039600f40d3402f81ca0004017802b004a0a6c2a5402f84a60094000840b09c201cc16c8d3924560c5c32f8366804b094c000831501aa101c2058401005e013401284e1055e01cc1a082531a720d240fe922904e201ec020815b019e0b0c5b1404184a60e7c02080351eb50096129802f0002034c015804d0816015402e805706861d6c01286e50bf9015e187821d1f1501560178086809b00bc1a3404184a62992017c27704a6102c0f9804d04a20104179802e809b094c02085bf0ef6102c0f9805d0a7a12fc200840701aa0c54198805308f648a4138851700a23cda020c31500ca01040008781097a07cc200840b080e013402a868903d101560f9805d01aa0d54029c25314d601ec1188c5a809b41140d9807f061e1ae4144404180021e0420581f30a8a10041638253055e03a4151403f843600b6129808b03a10006205802d00020822016c6c7080e0b3418880e500ba022401f831f00f602242508221050607dc62d400180020394016824e80030b3401f80e50e4a1c640008e851cb900fe1648e4680770b64011403981160822019c40b0065008e0118003059a04e2011c20904a60c8c00182b9058a0b340e58023261604dc1d783d71f5a3eac7d38f891f2a1de4020920d03223eea011c2530396000c15c82c50596079c0468fad1f563e7c7c48f95023a044402086791f5e008c403880300aa3f4c0498fb71ce60bc429585a28047094c462821f064a1972010cfad1c5604cc7d540198d520b4a006cdf31922051c6ea400b9be2374c0a38c8e800b000c113803306da012402984310175000e0bb800b000a0d7400c8209000604ec0dd82f50076000c03b840b061604ec0dd808b05ea35fc03a81cf00de0ebc002835b142227ec464822b03ea010c01180b1016e02e410785ff0d820a7c1f480ff148a06040c5800c8033002c0028077000604ec0dd820901160bd403a8019050a0134010817906a205d401d89fb007208ac07b80ef03e900ee03b8131027a083c0fa81f3029d00e64fd818d148900660018077027606ec005820900ea0bd4045812313f608ac0fa804304d602dc7458a6a8017001403b813b037607bc060830b06ba07c4176806f015e004c03380c107ea) (ReplayFast.packedGroup 5 0x43c287410f121b1c072865f078a1ba491980db05ce0b8c008844900a9004607282b905961b1c37482e724661b640058b9d05d609fc01080590026009c037804c8013003c00087850e821e24072800b082a108c2128009002a1b6432f83c501b60bac02183130572008417e8013008e004403c83c08043030c5a68083029e01140318353011100560008789058a0b2c15b400f80021e2407291b912de0026162841508423a1445d400781ca09640038009001e03548ab875d07b2009436381a503c60b8428081b9082a013402d82ea801f0394004800100162d345ce8045004201443bc8177001e12ac039801500e21bcc02e405180162d345ce8045000200e462d8051010a1962028c0a90cb100860058b4d173a011400483d90046000c05487790b5a196462d400f911a05da004c001000a13943fb400781ca001c1138004800f0964072800b001201dc363807b011a035498591570eba069417080670a020134030805b001e001c0288b3903920082046c00904b2002c5a68b9d008a086a007ce1304263a7a004c00f0632002c072888d00020c3c02980090411003e12c8227001d00de0468e2a8037002c0048090801f147c06a80e504f20004002888d09820f6400d800f01261b1c3bc81e3083e24340db80368127000400580090125025606a930b03cd015618880548127094c13a409184a602aa047c2530495021612980848063094c01840078312001a045c25302b102260a48006810f094c114408384a618ea040c157000d01fe0b9800680fb080c003407984a62f1203ac089000d01c6129922880df094c28e406d84a6168a034c2530b09019e12981ca80cb094c346406184a6020202fc2531249016e1298d5080b3094c188807880af094c8d04051819e001a027c25301e90136188855c8093094c078404786221802022c25f000d01060968006807b1b841c2400784a6002c535833704a6002c4fd80d50896039400386dd0502299401e8a450aae229c13c8867033900f6129800b050229944fd844100820354225930b14a600f450880a70c3e11944f28403008a107c665804712de12043c2404784a6100c0208045083e035422580e5000e1d5402388a1196a371a023c61f0ddd011668e81e28083094c00580e5000e28943708041066e003407a864b1d32455c1bc404184a6002c8ab86c0807b3a2c07c854d049d00e6187822480670c3c25c402f88020952015c08b0191007e39c82e48027094c17a401184a601cc69c400d84a601a411680068017002c13c800080170c4418f82790622094c01c806501160044009808503662cac05a801f04a6002c04591670d8e)) (q (ReplayFast.packedGroup 4 0xcc01c4003844e002c00480e500d60014001800f00f601f462d80351d3e004419c9057111a1cda008c0e5000a002c62d807b006a020486a8001004e015c029804b04320822007c0e5000a002c004800100d61e243c286bb0e8201ec03e8c5b001e00d408a8e9f0092017c0258096801f020403d8b4d00fa316c01a849d1e12216401480410021000e072800500160024040800100d6000c35d807b00fa316c01a90d50a9a3c2400787850e82127442c9003008200a2007c54d22b247d42318cda8007002400080030f1248f4359888d0aa6411c3bb40098002039406a80f90bf61d7417081830d8e13940028002800f09e40728001000e1e2436380090fee0072004c001000e00240078013002a00fc00987890d861b1c3c280d5261625bc03386fb05c20a24017801b071a086200ac007002a25bc2a2824e802b003c0098007005a004c072800100161e143a08b4d00fa004619a8d5e801f000400387890d8e1b0c20880090f0a0394005805d049e01d4018800f0a7a15144b78053061e00cc00c8047003e005a007c0e500ba0024003800b0002021c04a808f0435002600380010f120b2c003800f00162e74004801101ca00043c287410f120b1415c831d0186010c12c8b4d00ca01a4041814f008a143c031834f0e4a0222008c007001e) (ReplayFast.packedGroup 3 0x89c0018279001603940028001002601ec027800d000e00ac5e78b4700fe316c0c9915717ed001e01a8e9e80030394002800b000e017403a800f009e003474f8e13045e02140008e6f0012061c62d400f80ba01d4005800500d60004008930b012a00da000c0010076008c359824c800f03940058007001e0964006401180160014029400784f2002c06a80e5000e0174002806d00a5003e13c800b01aa316c07280051d3e00d403d40078016035413c80e5000a004c006804f00f6192c62d8035007a3a8a001c0e50016001c111806b04f2002400181d7001e0014045805d00f601f4029803501063a7a007c00101ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28802 : (runProg 6 (evenMask 217) (s28802,get4 s28802 0) p28802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h56 h62 h64 h80 h84 h103 h108 h124 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u56 Z3266 56) 62) 64)
  have u48 := (R u64 (R u62 (R u56 Z3278 56) 62) 64)
  have u32 := (R u64 (R u62 (R u56 Z3279 56) 62) 64)
  have good : Claims4 f s28802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R Z7444 u80 80),(R u1 Z3 1)⟩,⟨Z579,Z4761,Z579,Z579⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5550 u63 63),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2328 109),Z6658,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z139,Z3793,(R (R Z7613 u44 44) u108 108),Z139⟩,⟨(R u84 Z922 84),(R Z4889 u48 48),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5980,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6941 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,(R Z4118 u63 63),(R (R Z7825 u44 44) u108 108),Z321⟩,⟨Z1122,Z5058,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6210,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2830 103),(R (R Z7121 u44 44) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z465,Z4442,Z465,Z465⟩,⟨(R u93 Z1286 93),Z5240,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2095 45),Z6458,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7307,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R (R (R Z7471 u44 44) u80 80) u108 108),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5619,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6764 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3873,(R (R Z7653 u44 44) u108 108),(R u84 Z179 84)⟩,⟨(R u84 Z971 84),Z4925,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1759,Z6036,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6995,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z347,Z4162,Z347,Z347⟩,⟨Z1146,(R Z5101 u63 63),Z1146,Z1146⟩,⟨Z1961,(R (R Z6268 u44 44) u108 108),Z1961,Z1961⟩,⟨(R u56 Z2853 56),(R Z7173 u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z498,(R Z4520 u32 32),Z498,Z498⟩,⟨Z1353,Z5270,Z1353,Z1353⟩,⟨Z2179,Z6500,Z2179,Z2179⟩,⟨(R Z3261 u128 128),Z7337,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7507,(R u1 Z45 1)⟩,⟨Z722,(R Z4825 u63 63),Z722,Z722⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5679 u63 63),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2490 49),Z6819,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3992,(R (R Z7698 u44 44) u108 108),Z244⟩,⟨(R u84 Z1029 84),Z4969,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1815,Z6096,Z1815,Z1815⟩,⟨(R u124 Z2662 124),(R Z7069 u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z369,Z4219,Z369,Z369⟩,⟨Z1177,(R Z5133 u48 48),Z1177,Z1177⟩,⟨(R u103 Z2007 103),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,Z7202,Z2946,Z2946⟩⟩,⟨⟨Z519,Z4595,Z519,Z519⟩,⟨Z1383,Z5433,Z1383,Z1383⟩,⟨Z2230,Z6546,Z2230,Z2230⟩,⟨Z3352,Z7385,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R (R Z7549 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z782,(R Z4849 u32 32),Z782,Z782⟩,⟨(R u93 Z1590 93),(R (R (R Z5746 u32 32) u48 48) u63 63),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R (R Z6867 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z4051,(R (R Z7752 u44 44) u108 108),Z286⟩,⟨(R u29 Z1057 29),(R Z5003 u32 32),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨(R u56 Z2750 56),Z7089,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4351 u48 48),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1211 56),(R Z5173 u48 48),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2042 56),Z6412,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3029 124),(R (R Z7272 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z557,Z4738,Z557,Z557⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5494 u48 48),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2308 45),Z6592,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3434,(R Z7418 u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,(R Z7453 u80 80),(R u1 Z11 1)⟩,⟨(R Z588 u44 44),Z4769,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u124 Z1458 124),(R Z5572 u48 48),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2336 45),Z6666,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z159,Z3800,Z7633,Z159⟩,⟨Z926,Z4906,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4130,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1132,Z5066,Z1132,Z1132⟩,⟨Z1930,Z6228,Z1930,Z1930⟩,⟨(R Z2835 u120 120),(R (R Z7130 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z475,(R Z4470 u32 32),Z475,Z475⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R (R Z6466 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z7313 u44 44) u108 108),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7476 u80 80),(R u65 Z32 65)⟩,⟨Z671,Z4804,Z671,Z671⟩,⟨(R u93 Z1494 93),(R (R Z5646 u48 48) u63 63),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6770,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z185,Z3877,Z7661,Z185⟩,⟨(R u84 Z1017 84),Z4930,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,Z6050,Z1763,Z1763⟩,⟨(R u113 Z2604 113),Z7004,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,(R Z4171 u48 48),Z356,Z356⟩,⟨Z1151,Z5109,Z1151,Z1151⟩,⟨Z1965,Z6278,Z1965,Z1965⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z7181 u44 44) u108 108),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z502,(R Z4531 u32 32),Z502,Z502⟩,⟨Z1357,Z5279,Z1357,Z1357⟩,⟨(R Z2184 u108 108),Z6512,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3319,Z7349,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7513,(R u65 Z65 65)⟩,⟨Z745,Z4829,Z745,Z745⟩,⟨(R u93 Z1531 93),(R Z5708 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6823,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z258,(R Z4005 u32 32),(R (R Z7713 u44 44) u108 108),Z258⟩,⟨(R u84 Z1033 84),(R Z4980 u32 32),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1822,(R Z6112 u80 80),Z1822,Z1822⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7073 u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z377,(R Z4250 u63 63),Z377,Z377⟩,⟨Z1184,(R Z5142 u32 32),Z1184,Z1184⟩,⟨(R u103 Z2011 103),Z6350,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z2975 124),Z7224,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z531,(R Z4619 u63 63),Z531,Z531⟩,⟨Z1394,(R Z5449 u48 48),Z1394,Z1394⟩,⟨(R Z2237 u108 108),Z6556,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,(R Z7402 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,Z7557,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4854 u32 32) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5773 u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6896,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z4064,(R (R Z7778 u44 44) u108 108),Z290⟩,⟨(R u93 Z1082 93),(R (R Z5011 u32 32) u63 63),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z6172,Z1856,Z1856⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7100 u44 44) u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4378 u32 32),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1230,(R (R Z5186 u48 48) u63 63),Z1230,Z1230⟩,⟨(R u103 Z2057 103),Z6420,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3033 124),(R Z7293 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4742,Z562,Z562⟩,⟨(R u84 Z1441 84),Z5522,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R Z7425 u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,(R Z7457 u80 80),(R u65 Z20 65)⟩,⟨Z605,(R Z4773 u32 32),Z605,Z605⟩,⟨(R u29 Z1477 29),(R Z5593 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z6704,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3830,Z7643,(R Z165 u20 20)⟩,⟨Z953,(R Z4910 u32 32),Z953,Z953⟩,⟨Z1734,(R (R Z6004 u44 44) u108 108),Z1734,Z1734⟩,⟨Z2575,Z6966,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z336 103),Z4142,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1136,Z5089,Z1136,Z1136⟩,⟨Z1945,Z6242,Z1945,Z1945⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7146,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z482,(R Z4496 u48 48),Z482,Z482⟩,⟨Z1321,(R Z5257 u63 63),Z1321,Z1321⟩,⟨Z2156,Z6473,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7318,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R (R Z7494 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z695,(R Z4812 u63 63),Z695,Z695⟩,⟨(R u93 Z1498 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z194,Z3974,(R (R Z7668 u44 44) u108 108),Z194⟩,⟨(R u84 Z1021 84),(R Z4955 u32 32),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1786 u39 39),Z6066,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z361,Z4198,Z361,Z361⟩,⟨Z1160,Z5117,Z1160,Z1160⟩,⟨Z1971,(R Z6298 u80 80),Z1971,Z1971⟩,⟨(R u56 Z2863 56),(R Z7189 u80 80),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z507,(R (R Z4536 u32 32) u48 48),Z507,Z507⟩,⟨Z1362,(R Z5297 u63 63),Z1362,Z1362⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3324,Z7371,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7518,(R u65 Z69 65)⟩,⟨Z767,(R Z4837 u63 63),Z767,Z767⟩,⟨Z1553,(R Z5718 u32 32),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z4012,Z7736,Z263⟩,⟨(R u84 Z1037 84),(R Z4990 u63 63),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1830,Z6122,Z1830,Z1830⟩,⟨(R u113 Z2713 113),(R Z7077 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,(R Z4326 u32 32),Z383,Z383⟩,⟨Z1196,Z5150,Z1196,Z1196⟩,⟨(R u103 Z2019 103),Z6366,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2988 124),Z7232,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z542,(R Z4671 u63 63),Z542,Z542⟩,⟨Z1407,(R (R Z5459 u32 32) u48 48),Z1407,Z1407⟩,⟨Z2241,(R (R Z6573 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3392,(R Z7406 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R (R Z7571 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z883,Z4862,Z883,Z883⟩,⟨(R Z1653 u80 80),(R Z5801 u63 63),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2528 49),Z6912,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z4074,(R (R Z7798 u44 44) u108 108),Z295⟩,⟨Z1095,(R Z5020 u63 63),Z1095,Z1095⟩,⟨(R Z1865 u108 108),Z6185,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2785 u126 126),Z7109,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1238 84),Z5215,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2063 103),Z6428,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3038,(R Z7298 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z566,(R Z4750 u63 63),Z566,Z566⟩,⟨(R u124 Z1446 124),(R Z5531 u63 63),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),(R (R Z6630 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R Z7429 u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,(R Z7464 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z617 u80 80) u108 108),Z4778,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),Z5610,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z6741 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3854,Z7647,(R u84 Z173 84)⟩,⟨(R Z960 u20 20),Z4915,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1749,Z6014,Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6977,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z4151,Z343,Z343⟩,⟨Z1142,Z5093,Z1142,Z1142⟩,⟨Z1950,Z6258,Z1950,Z1950⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (R Z7152 u44 44) u108 108),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z489,(R Z4515 u32 32),Z489,Z489⟩,⟨Z1330,(R Z5262 u32 32),Z1330,Z1330⟩,⟨Z2161,Z6488,Z2161,Z2161⟩,⟨Z3255,Z7332,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7501,(R u1 Z41 1)⟩,⟨(R Z718 u80 80),Z4817,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5667 u48 48),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z6799 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3982,Z7673,(R u65 Z226 65)⟩,⟨(R u84 Z1025 84),(R Z4961 u48 48),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1796 103),Z6080,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,Z7054,Z2626,Z2626⟩⟩,⟨⟨Z365,Z4207,Z365,Z365⟩,⟨Z1170,(R Z5127 u32 32),Z1170,Z1170⟩,⟨Z1975,(R Z6314 u80 80),Z1975,Z1975⟩,⟨(R u113 Z2927 113),(R Z7196 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z511,Z4556,Z511,Z511⟩,⟨Z1370,(R Z5420 u32 32),Z1370,Z1370⟩,⟨(R Z2212 u44 44),Z6538,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R (R Z7379 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R (R Z7539 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4842,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5733 u32 32) u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z6863 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,(R Z4032 u48 48),(R (R Z7748 u44 44) u108 108),Z276⟩,⟨(R u84 Z1041 84),Z4996,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1841,Z6138,Z1841,Z1841⟩,⟨Z2734,Z7083,Z2734,Z2734⟩⟩,⟨⟨Z391,Z4336,Z391,Z391⟩,⟨Z1200,Z5158,Z1200,Z1200⟩,⟨(R u103 Z2027 103),Z6386,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z3020 u60 60) u63 63),Z7243,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z547,Z4733,Z547,Z547⟩,⟨Z1411,(R Z5472 u63 63),Z1411,Z1411⟩,⟨(R u45 Z2302 45),Z6580,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3401,(R Z7413 u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R Z7590 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z906 u20 20),Z4870,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5846 u48 48) u63 63),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2532 49),(R Z6934 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z4086,(R (R Z7819 u44 44) u108 108),Z299⟩,⟨Z1117,(R Z5041 u63 63),Z1117,Z1117⟩,⟨(R Z1869 u108 108),Z6198,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2813 u39 39) u63 63),Z7114,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1251 u120 120),Z5225,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2071,Z6440,Z2071,Z2071⟩,⟨(R u124 Z3080 124),(R Z7302 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z571,Z4755,Z571,Z571⟩,⟨(R u84 Z1450 84),(R Z5536 u32 32),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),(R (R Z6638 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,(R Z7435 u80 80),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u1 Z5 1)⟩,⟨Z582,Z4762,Z582,Z582⟩,⟨(R u124 Z1455 124),Z5553,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2329,Z6660,Z2329,Z2329⟩⟩,⟨⟨Z141,Z3794,(R (R Z7614 u44 44) u108 108),Z141⟩,⟨(R u84 Z923 84),(R Z4893 u63 63),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6947,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4119 u63 63),Z7833,(R Z322 u39 39)⟩,⟨Z1124,(R Z5062 u32 32),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6216,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2831,Z7123,Z2831,Z2831⟩⟩,⟨⟨Z466,Z4447,Z466,Z466⟩,⟨(R u93 Z1287 93),Z5241,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6460,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7308,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R (R (R Z7472 u44 44) u80 80) u108 108),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4801,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5624 u63 63),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6766,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3874,Z7654,(R u84 Z181 84)⟩,⟨(R u84 Z972 84),(R Z4926 u32 32),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1760,Z6038,Z1760,Z1760⟩,⟨(R u49 Z2591 49),Z6996,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z4163,Z353,Z353⟩,⟨Z1147,(R Z5104 u32 32),Z1147,Z1147⟩,⟨Z1962,Z6270,Z1962,Z1962⟩,⟨(R u64 (R u56 Z2854 56) 64),Z7174,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z499,(R Z4526 u32 32),Z499,Z499⟩,⟨Z1354,Z5271,Z1354,Z1354⟩,⟨Z2180,Z6502,Z2180,Z2180⟩,⟨Z3263,Z7338,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7508,(R u65 Z62 65)⟩,⟨Z724,Z4826,Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5693 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),Z6820,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3994,(R (R Z7705 u44 44) u108 108),Z247⟩,⟨(R u84 Z1030 84),Z4973,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z6102,Z1818,Z1818⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7070 u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z370,Z4220,Z370,Z370⟩,⟨Z1178,(R Z5138 u32 32),Z1178,Z1178⟩,⟨(R u103 Z2008 103),(R Z6326 u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u62 Z2953 62),Z7206,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z522,Z4599,Z522,Z522⟩,⟨Z1386,Z5434,Z1386,Z1386⟩,⟨Z2231,Z6548,Z2231,Z2231⟩,⟨Z3355,(R Z7398 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,Z7552,(R u1 Z100 1)⟩,⟨Z788,(R Z4850 u32 32),Z788,Z788⟩,⟨(R u93 Z1591 93),(R Z5756 u48 48),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6869,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z287,Z4054,(R (R Z7769 u44 44) u108 108),Z287⟩,⟨(R u93 Z1070 93),(R Z5005 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6154,Z1850,Z1850⟩,⟨(R u62 Z2754 62),Z7091,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4352 u48 48),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1217 56),(R Z5177 u63 63),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2043,Z6414,Z2043,Z2043⟩,⟨(R u124 Z3030 124),(R (R Z7273 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z559,Z4739,Z559,Z559⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R Z5502 u48 48) u63 63),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2310 45),Z6596,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3451,(R Z7419 u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u1 Z12 1)⟩,⟨Z593,Z4770,Z593,Z593⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5576 u63 63),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6668,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R Z162 u20 20),Z3823,Z7635,(R Z162 u20 20)⟩,⟨Z927,Z4907,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5994,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6953,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4132,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1133,Z5067,Z1133,Z1133⟩,⟨Z1936,(R Z6234 u80 80),Z1936,Z1936⟩,⟨(R u56 Z2841 56),Z7133,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z476,(R Z4471 u32 32),Z476,Z476⟩,⟨Z1310,Z5249,Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R (R Z6468 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7314,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z7489,(R u65 Z34 65)⟩,⟨Z682,Z4806,Z682,Z682⟩,⟨(R u93 Z1495 93),(R Z5653 u32 32),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3878,Z7662,(R u84 Z186 84)⟩,⟨(R u84 Z1018 84),Z4931,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u113 Z2605 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,(R Z4187 u63 63),Z357,Z357⟩,⟨Z1154,(R Z5110 u48 48),Z1154,Z1154⟩,⟨Z1966,Z6280,Z1966,Z1966⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7183,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z503,(R (R Z4533 u32 32) u48 48),Z503,Z503⟩,⟨Z1358,(R Z5284 u63 63),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z6516,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3320,(R (R Z7355 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R (R Z7515 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z747,Z4831,Z747,Z747⟩,⟨(R u93 Z1532 93),(R Z5711 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),Z6824,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z260,(R Z4006 u32 32),(R (R Z7714 u44 44) u108 108),Z260⟩,⟨(R u84 Z1034 84),Z4981,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1824,Z6114,Z1824,Z1824⟩,⟨Z2681,(R Z7074 u80 80),Z2681,Z2681⟩⟩,⟨⟨Z378,(R Z4251 u63 63),Z378,Z378⟩,⟨Z1190,(R (R Z5143 u32 32) u48 48),Z1190,Z1190⟩,⟨(R u103 Z2012 103),Z6352,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z2976 124),Z7225,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z536,Z4651,Z536,Z536⟩,⟨Z1396,(R Z5454 u32 32),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z6564,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3378,(R Z7403 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z7568,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4858 u32 32) u63 63),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5774 u48 48),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z6902 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z292,Z4066,(R (R Z7779 u44 44) u108 108),Z292⟩,⟨(R u93 Z1083 93),Z5014,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R Z6174 u80 80),Z1857,Z1857⟩,⟨(R (R Z2782 u120 120) u126 126),Z7102,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4381,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1232 84),Z5208,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2058 103),(R (R Z6422 u44 44) u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u124 Z3034 124),(R Z7294 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,Z4744,Z563,Z563⟩,⟨(R u124 Z1443 124),Z5523,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),Z6612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R Z7426 u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7459 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4774,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5601 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R (R Z6724 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3840,Z7644,(R Z166 u20 20)⟩,⟨Z954,Z4911,Z954,Z954⟩,⟨Z1735,Z6006,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z6971,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z340,(R Z4146 u32 32),Z340,Z340⟩,⟨Z1137,Z5090,Z1137,Z1137⟩,⟨Z1946,Z6244,Z1946,Z1946⟩,⟨(R u56 Z2846 56),Z7147,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z485,(R Z4510 u63 63),Z485,Z485⟩,⟨Z1322,(R Z5258 u32 32),Z1322,Z1322⟩,⟨(R Z2157 u44 44),Z6476,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7323,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,Z7495,(R u1 Z38 1)⟩,⟨Z696,Z4813,Z696,Z696⟩,⟨(R u93 Z1499 93),Z5663,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R Z6788 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3976,(R (R Z7669 u44 44) u108 108),(R u1 Z195 1)⟩,⟨(R u84 Z1022 84),Z4956,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1788 u39 39),Z6070,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R (R Z7018 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z362,Z4202,Z362,Z362⟩,⟨Z1161,Z5118,Z1161,Z1161⟩,⟨Z1972,(R Z6302 u80 80),Z1972,Z1972⟩,⟨(R u49 Z2895 49),(R Z7190 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z508,(R (R Z4550 u32 32) u63 63),Z508,Z508⟩,⟨Z1364,(R Z5298 u48 48),Z1364,Z1364⟩,⟨Z2209,Z6528,Z2209,Z2209⟩,⟨Z3325,Z7372,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R (R Z7524 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z771 u80 80),(R Z4838 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5719 u32 32),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z6843,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z4016,Z7737,Z267⟩,⟨(R u84 Z1038 84),(R Z4991 u32 32),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1831,Z6126,Z1831,Z1831⟩,⟨(R u113 Z2714 113),(R Z7078 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z385,Z4330,Z385,Z385⟩,⟨Z1197,Z5151,Z1197,Z1197⟩,⟨(R u103 Z2022 103),Z6368,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2997 u126 126),Z7233,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z543,(R Z4691 u63 63),Z543,Z543⟩,⟨Z1408,Z5464,Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3393,(R Z7407 u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7573,(R u65 Z118 65)⟩,⟨Z900,(R Z4863 u48 48),Z900,Z900⟩,⟨(R Z1654 u128 128),(R Z5806 u63 63),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z6925 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,(R Z4078 u32 32),(R (R Z7799 u44 44) u108 108),Z296⟩,⟨Z1107,Z5023,Z1107,Z1107⟩,⟨(R Z1866 u108 108),Z6186,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7111 u44 44) u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4402 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1239 84),Z5216,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2065 103),Z6432,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3043,(R Z7299 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z567,Z4751,Z567,Z567⟩,⟨(R u84 Z1447 84),(R Z5532 u32 32),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2319 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R Z7430 u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R (R (R Z7468 u44 44) u80 80) u108 108),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4779 u48 48),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5612 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),Z6743,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3861,Z7649,(R u84 Z175 84)⟩,⟨(R u84 Z967 84),(R Z4916 u48 48),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1756,Z6016,Z1756,Z1756⟩,⟨(R u49 Z2587 49),Z6982,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4152,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1143,Z5095,Z1143,Z1143⟩,⟨Z1951,Z6260,Z1951,Z1951⟩,⟨(R u56 Z2850 56),(R (R Z7153 u44 44) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z491,(R Z4516 u32 32),Z491,Z491⟩,⟨Z1332,(R (R Z5263 u32 32) u48 48),Z1332,Z1332⟩,⟨Z2170,Z6494,Z2170,Z2170⟩,⟨(R Z3258 u128 128),Z7333,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7503,(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4819,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5671 u63 63),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6806,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3984,Z7675,(R u65 Z227 65)⟩,⟨(R u84 Z1026 84),(R Z4965 u63 63),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1798 103),Z6084,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,Z7056,Z2628,Z2628⟩⟩,⟨⟨Z366,(R Z4210 u32 32),Z366,Z366⟩,⟨Z1171,Z5128,Z1171,Z1171⟩,⟨Z1976,(R Z6316 u80 80),Z1976,Z1976⟩,⟨(R u113 Z2933 113),(R Z7197 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4564,Z512,Z512⟩,⟨Z1374,Z5422,Z1374,Z1374⟩,⟨(R Z2213 u44 44),Z6540,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R (R Z7380 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R (R Z7546 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z776,Z4843,Z776,Z776⟩,⟨(R u93 Z1581 93),(R (R Z5737 u32 32) u63 63),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z277,(R Z4046 u63 63),(R (R Z7749 u44 44) u108 108),Z277⟩,⟨Z1042,(R Z4997 u48 48),Z1042,Z1042⟩,⟨(R Z1844 u44 44),(R (R Z6142 u44 44) u108 108),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7084,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z392,Z4342,Z392,Z392⟩,⟨Z1201,Z5159,Z1201,Z1201⟩,⟨(R u103 Z2028 103),Z6402,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z3023 u60 60),(R (R Z7250 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z548,Z4734,Z548,Z548⟩,⟨Z1412,Z5475,Z1412,Z1412⟩,⟨(R u45 Z2303 45),Z6584,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3417,(R Z7414 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7598 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z907 u20 20),(R Z4875 u63 63),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5856 u48 48) u63 63),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6935 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z4088,(R (R Z7821 u44 44) u108 108),Z300⟩,⟨Z1118,(R Z5042 u48 48),Z1118,Z1118⟩,⟨(R Z1870 u108 108),Z6202,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2827 103),Z7116,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4426 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1254,Z5229,Z1254,Z1254⟩,⟨Z2074,Z6444,Z2074,Z2074⟩,⟨(R u124 Z3082 124),(R Z7303 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z573,(R Z4757 u32 32),Z573,Z573⟩,⟨Z1451,(R (R Z5537 u32 32) u48 48),Z1451,Z1451⟩,⟨(R u109 Z2324 109),(R (R Z6640 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3489,(R Z7436 u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z7447 u80 80),(R u1 Z9 1)⟩,⟨Z586,(R Z4763 u48 48),Z586,Z586⟩,⟨(R u84 Z1456 84),(R Z5558 u63 63),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2334 45),Z6662,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z146,Z3797,(R (R Z7615 u44 44) u108 108),Z146⟩,⟨(R u84 Z924 84),(R (R Z4897 u48 48) u63 63),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5988,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6948,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4122,Z7834,(R Z323 u39 39)⟩,⟨Z1125,Z5063,Z1125,Z1125⟩,⟨(R u109 Z1917 109),Z6218,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2832 103),Z7128,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z471,(R Z4450 u48 48),Z471,Z471⟩,⟨(R u93 Z1293 93),(R Z5242 u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6462,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7309,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R Z7474 u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4802 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5633 u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6767,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3875,Z7655,(R u84 Z183 84)⟩,⟨Z988,Z4927,Z988,Z988⟩,⟨Z1761,(R Z6042 u80 80),Z1761,Z1761⟩,⟨(R u113 Z2602 113),Z7001,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,(R Z4169 u48 48),Z354,Z354⟩,⟨Z1148,Z5105,Z1148,Z1148⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7175,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z500,(R Z4527 u32 32),Z500,Z500⟩,⟨Z1355,(R Z5272 u48 48),Z1355,Z1355⟩,⟨Z2182,(R (R Z6506 u44 44) u108 108),Z2182,Z2182⟩,⟨Z3317,Z7339,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7510,(R u65 Z63 65)⟩,⟨Z729,(R Z4827 u32 32),Z729,Z729⟩,⟨(R u93 Z1528 93),(R Z5697 u63 63),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2497 49),Z6821,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z250,Z3996,Z7706,Z250⟩,⟨(R u84 Z1031 84),(R Z4974 u48 48),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,Z6106,Z1819,Z1819⟩,⟨(R u124 Z2668 124),(R Z7071 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z372,Z4227,Z372,Z372⟩,⟨Z1180,(R Z5139 u32 32),Z1180,Z1180⟩,⟨(R u103 Z2009 103),(R Z6332 u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2964 62),Z7209,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z524,Z4600,Z524,Z524⟩,⟨Z1390,(R Z5438 u48 48),Z1390,Z1390⟩,⟨Z2235,Z6552,Z2235,Z2235⟩,⟨Z3357,(R Z7399 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,Z7553,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4852 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5760 u63 63),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6887,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z288,Z4055,(R (R Z7776 u44 44) u108 108),Z288⟩,⟨(R u93 Z1076 93),(R Z5006 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1851,Z6156,Z1851,Z1851⟩,⟨Z2770,Z7095,Z2770,Z2770⟩⟩,⟨⟨Z402,(R Z4366 u63 63),Z402,Z402⟩,⟨(R u84 Z1228 84),(R Z5178 u48 48),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 Z2046 56),Z6416,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3031 124),(R (R Z7275 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z560,(R Z4740 u32 32),Z560,Z560⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z5516 u48 48),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6602 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3452,(R Z7423 u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7455 u80 80),(R u1 Z18 1)⟩,⟨Z594,Z4771,Z594,Z594⟩,⟨(R u29 Z1470 29),(R (R Z5580 u48 48) u63 63),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z6676,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z163,Z3825,(R (R Z7636 u44 44) u108 108),Z163⟩,⟨Z934,Z4908,Z934,Z934⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6954,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4134,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1134,(R Z5068 u48 48),Z1134,Z1134⟩,⟨Z1937,Z6238,Z1937,Z1937⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (R Z7138 u44 44) u108 108),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z478,Z4479,Z478,Z478⟩,⟨Z1316,Z5251,Z1316,Z1316⟩,⟨Z2133,Z6470,Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7315,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3577,Z7490,Z35⟩,⟨Z693,Z4807,Z693,Z693⟩,⟨(R u93 Z1496 93),(R Z5654 u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6774,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3879,Z7665,(R u84 Z187 84)⟩,⟨(R u84 Z1019 84),(R Z4932 u48 48),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1773,Z6054,Z1773,Z1773⟩,⟨(R u113 Z2612 113),Z7011,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z358,Z4194,Z358,Z358⟩,⟨Z1155,(R Z5114 u63 63),Z1155,Z1155⟩,⟨Z1967,Z6288,Z1967,Z1967⟩,⟨(R u56 Z2859 56),Z7185,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z504,(R (R Z4534 u32 32) u48 48),Z504,Z504⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨(R Z2186 u108 108),Z6518,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R (R Z7363 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7516,(R u65 Z67 65)⟩,⟨Z748,Z4832,Z748,Z748⟩,⟨(R u93 Z1534 93),(R (R Z5712 u32 32) u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),Z6826,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,(R Z4007 u32 32),Z7733,Z261⟩,⟨(R u84 Z1035 84),Z4985,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u49 Z2682 49),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z379,Z4314,Z379,Z379⟩,⟨Z1193,(R (R Z5147 u32 32) u63 63),Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z6354,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2986 124),Z7228,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z539,(R Z4656 u48 48),Z539,Z539⟩,⟨Z1402,(R Z5455 u32 32),Z1402,Z1402⟩,⟨(R Z2239 u108 108),Z6570,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3382,(R (R (R Z7404 u44 44) u80 80) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,Z7569,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4859,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,(R Z5778 u63 63),Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6903,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z4067,(R (R Z7780 u44 44) u108 108),Z293⟩,⟨(R u93 Z1088 93),Z5015,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z6182,Z1860,Z1860⟩,⟨(R Z2783 u120 120),Z7107,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z406,Z4382,Z406,Z406⟩,⟨(R u84 Z1233 84),Z5212,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u103 Z2060 103),(R (R Z6424 u44 44) u108 108),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u124 Z3035 124),(R Z7295 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,Z4745,Z564,Z564⟩,⟨(R u84 Z1444 84),Z5526,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2316 109),Z6614,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R (R (R Z7427 u44 44) u80 80) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,(R Z7462 u80 80),(R u65 Z22 65)⟩,⟨(R (R Z614 u80 80) u108 108),Z4775,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5603 u32 32) u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z6726,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3850,(R (R Z7645 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R Z957 u20 20),Z4912,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z6008,Z1736,Z1736⟩,⟨(R u49 Z2577 49),Z6973,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4147 u32 32),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1138,(R Z5091 u32 32),Z1138,Z1138⟩,⟨Z1947,Z6254,Z1947,Z1947⟩,⟨(R u56 Z2847 56),Z7148,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z486,(R Z4511 u63 63),Z486,Z486⟩,⟨Z1323,(R Z5259 u32 32),Z1323,Z1323⟩,⟨(R Z2158 u44 44),Z6478,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 (R u62 Z3170 62) 64),(R (R Z7325 u44 44) u108 108),(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,Z7497,(R u1 Z39 1)⟩,⟨Z714,Z4814,Z714,Z714⟩,⟨Z1500,Z5665,Z1500,Z1500⟩,⟨(R (R Z2482 u108 108) u128 128),Z6794,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R (R Z7670 u44 44) u108 108),(R u1 Z213 1)⟩,⟨(R u84 Z1023 84),Z4957,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1789,(R (R Z6074 u44 44) u108 108),Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z7039,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z363,Z4203,Z363,Z363⟩,⟨Z1167,Z5121,Z1167,Z1167⟩,⟨Z1973,(R Z6305 u80 80),Z1973,Z1973⟩,⟨(R Z2916 u61 61),(R Z7191 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z509,(R (R Z4551 u32 32) u63 63),Z509,Z509⟩,⟨Z1368,(R Z5302 u63 63),Z1368,Z1368⟩,⟨(R Z2210 u44 44),Z6534,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3328,(R (R Z7377 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R (R Z7532 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z772 u80 80),Z4839,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5720 u32 32) u48 48),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z4024,(R (R Z7741 u44 44) u108 108),Z270⟩,⟨(R u84 Z1039 84),Z4992,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1834,Z6130,Z1834,Z1834⟩,⟨(R u113 Z2720 113),(R Z7080 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,Z4332,Z386,Z386⟩,⟨Z1198,(R Z5152 u48 48),Z1198,Z1198⟩,⟨(R u103 Z2024 103),(R (R Z6374 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2999,Z7238,Z2999,Z2999⟩⟩,⟨⟨Z544,(R (R Z4707 u48 48) u63 63),Z544,Z544⟩,⟨Z1409,Z5466,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,(R Z7411 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R (R Z7581 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z901,(R Z4867 u63 63),Z901,Z901⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5810 u48 48) u63 63),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),Z6927,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,(R Z4079 u32 32),Z7803,Z297⟩,⟨Z1108,(R Z5028 u63 63),Z1108,Z1108⟩,⟨Z1867,Z6192,Z1867,Z1867⟩,⟨Z2787,Z7112,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),(R Z4404 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1241,(R Z5217 u48 48),Z1241,Z1241⟩,⟨Z2067,Z6434,Z2067,Z2067⟩,⟨Z3044,(R (R (R Z7300 u44 44) u80 80) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z568,Z4753,Z568,Z568⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5533 u32 32),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2320 109),(R (R Z6634 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,(R Z7432 u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R (R (R Z7469 u44 44) u80 80) u108 108),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4783 u63 63),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5616 u63 63),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,Z6753,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z177 84),Z3866,Z7650,(R u84 Z177 84)⟩,⟨(R u84 Z968 84),(R Z4920 u63 63),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1757,Z6024,Z1757,Z1757⟩,⟨(R u49 Z2588 49),Z6987,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4155,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1144,Z5096,Z1144,Z1144⟩,⟨Z1954,Z6262,Z1954,Z1954⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (R Z7154 u44 44) u108 108),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z496,(R Z4518 u32 32),Z496,Z496⟩,⟨Z1336,(R (R Z5267 u32 32) u63 63),Z1336,Z1336⟩,⟨Z2171,Z6496,Z2171,Z2171⟩,⟨(R Z3259 u128 128),Z7335,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R (R Z7505 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4820,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),Z5673,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6809,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3990,Z7679,(R u65 Z232 65)⟩,⟨(R u84 Z1027 84),Z4966,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 Z1808 103),Z6086,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2640 56),(R (R Z7061 u44 44) u108 108),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z367,(R Z4211 u32 32),Z367,Z367⟩,⟨Z1172,Z5129,Z1172,Z1172⟩,⟨(R u103 Z2004 103),(R Z6318 u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),(R Z7198 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z516,(R Z4588 u63 63),Z516,Z516⟩,⟨Z1380,(R Z5426 u48 48),Z1380,Z1380⟩,⟨Z2215,(R (R Z6542 u44 44) u108 108),Z2215,Z2215⟩,⟨Z3339,Z7383,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R Z7547 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z778,(R Z4844 u48 48),Z778,Z778⟩,⟨(R u93 Z1582 93),(R (R Z5738 u32 32) u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R (R Z6865 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z281,(R Z4047 u63 63),(R (R Z7750 u44 44) u108 108),Z281⟩,⟨(R u29 Z1044 29),(R Z5001 u63 63),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z6144 u44 44) u108 108),Z1845,Z1845⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7086,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z395,(R Z4349 u48 48),Z395,Z395⟩,⟨Z1204,(R Z5164 u63 63),Z1204,Z1204⟩,⟨(R u103 Z2029 103),Z6408,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3026 124),(R (R Z7258 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z551,Z4736,Z551,Z551⟩,⟨Z1413,(R Z5476 u48 48),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6586,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3427,(R Z7415 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R (R Z7605 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z920 84),Z4883,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5954,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6936 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,Z4094,(R (R Z7823 u44 44) u108 108),Z308⟩,⟨Z1119,(R Z5046 u63 63),Z1119,Z1119⟩,⟨Z1871,(R (R Z6206 u44 44) u108 108),Z1871,Z1871⟩,⟨Z2828,Z7118,Z2828,Z2828⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨(R u29 Z1255 29),(R Z5230 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2082 u120 120),Z6452,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3087 124),(R Z7304 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z576,Z4758,Z576,Z576⟩,⟨(R u124 Z1452 124),(R (R Z5541 u32 32) u63 63),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),(R (R Z6648 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3491,(R (R (R Z7437 u44 44) u80 80) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3500,(R Z7449 u80 80),(R u1 Z10 1)⟩,⟨(R Z587 u44 44),(R Z4767 u63 63),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5571 u63 63),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6664,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z148,Z3799,Z7618,Z148⟩,⟨(R u84 Z925 84),Z4904,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5990,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4123,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1127,Z5064,Z1127,Z1127⟩,⟨Z1924,Z6222,Z1924,Z1924⟩,⟨(R u103 Z2833 103),Z7129,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z472,(R Z4467 u63 63),Z472,Z472⟩,⟨Z1304,(R Z5247 u32 32),Z1304,Z1304⟩,⟨(R u109 Z2116 109),Z6464,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7311,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7475 u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4803,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5642 u63 63),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z6768,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3876,(R (R Z7660 u44 44) u108 108),(R u84 Z184 84)⟩,⟨(R u84 Z1016 84),Z4928,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1762,Z6046,Z1762,Z1762⟩,⟨(R u113 Z2603 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z355,(R Z4170 u48 48),Z355,Z355⟩,⟨Z1149,Z5106,Z1149,Z1149⟩,⟨Z1964,Z6276,Z1964,Z1964⟩,⟨(R u56 Z2856 56),Z7177,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z501,(R Z4530 u32 32),Z501,Z501⟩,⟨Z1356,(R Z5276 u63 63),Z1356,Z1356⟩,⟨(R Z2183 u108 108),(R (R Z6508 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R (R Z7346 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7512,(R u65 Z64 65)⟩,⟨Z733,Z4828,Z733,Z733⟩,⟨(R u93 Z1529 93),(R (R Z5701 u48 48) u63 63),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),(R (R Z6822 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z4003,(R (R Z7712 u44 44) u108 108),Z255⟩,⟨(R u84 Z1032 84),(R Z4978 u63 63),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1821,(R Z6110 u80 80),Z1821,Z1821⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7072 u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z373,(R Z4234 u48 48),Z373,Z373⟩,⟨Z1181,(R Z5141 u32 32),Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R Z6334 u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2965 62),Z7211,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z525,(R Z4604 u48 48),Z525,Z525⟩,⟨Z1393,Z5444,Z1393,Z1393⟩,⟨(R Z2236 u108 108),Z6554,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3359,(R Z7400 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,Z7555,(R u1 Z102 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4853 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5768,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R (R Z6894 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z289,Z4062,(R (R Z7777 u44 44) u108 108),Z289⟩,⟨(R u93 Z1077 93),(R (R Z5007 u32 32) u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6170,Z1854,Z1854⟩,⟨Z2779,Z7099,Z2779,Z2779⟩⟩,⟨⟨(R Z403 u80 80),Z4370,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1229,(R Z5182 u63 63),Z1229,Z1229⟩,⟨(R u56 Z2049 56),Z6418,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3032 124),Z7278,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z561,Z4741,Z561,Z561⟩,⟨Z1440,(R Z5520 u63 63),Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6606,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,(R Z7424 u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R Z7456 u80 80),(R u65 Z19 65)⟩,⟨Z599,Z4772,Z599,Z599⟩,⟨(R u29 Z1474 29),Z5588,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6680,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z164 u20 20),Z3829,Z7638,(R Z164 u20 20)⟩,⟨Z936,Z4909,Z936,Z936⟩,⟨Z1723,(R (R Z6002 u44 44) u108 108),Z1723,Z1723⟩,⟨Z2574,Z6959,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z335 103),Z4138,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1135,Z5088,Z1135,Z1135⟩,⟨Z1943,Z6240,Z1943,Z1943⟩,⟨(R u56 Z2844 56),(R (R Z7145 u44 44) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z480,(R Z4494 u48 48),Z480,Z480⟩,⟨Z1317,(R Z5253 u48 48),Z1317,Z1317⟩,⟨Z2136,Z6472,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7316,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,Z7492,(R u1 Z36 1)⟩,⟨Z694,(R Z4808 u48 48),Z694,Z694⟩,⟨(R u93 Z1497 93),(R Z5657 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6782 u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z189,Z3881,(R (R Z7667 u44 44) u108 108),Z189⟩,⟨(R u84 Z1020 84),(R Z4936 u63 63),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1774,Z6062,Z1774,Z1774⟩,⟨(R u113 Z2613 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z4196,Z359,Z359⟩,⟨Z1158,(R Z5116 u32 32),Z1158,Z1158⟩,⟨Z1969,(R Z6294 u80 80),Z1969,Z1969⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7186,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z506,(R (R Z4535 u32 32) u48 48),Z506,Z506⟩,⟨Z1360,(R Z5293 u48 48),Z1360,Z1360⟩,⟨(R Z2188 u108 108),Z6520,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R (R Z7370 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,Z7517,(R u65 Z68 65)⟩,⟨Z750,(R Z4833 u48 48),Z750,Z750⟩,⟨(R Z1552 u126 126),(R (R Z5716 u32 32) u63 63),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2509 113),(R (R Z6832 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,(R Z4008 u32 32),(R (R Z7734 u44 44) u108 108),Z262⟩,⟨(R u84 Z1036 84),(R Z4986 u48 48),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z7076 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4316,Z380,Z380⟩,⟨Z1195,Z5148,Z1195,Z1195⟩,⟨(R u103 Z2015 103),Z6362,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z2987 124),(R (R Z7231 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z541,(R Z4670 u63 63),Z541,Z541⟩,⟨Z1406,(R Z5457 u32 32),Z1406,Z1406⟩,⟨(R Z2240 u108 108),Z6572,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,(R Z7405 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7570,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1643,(R (R Z5782 u48 48) u63 63),Z1643,Z1643⟩,⟨(R u49 Z2526 49),(R (R Z6910 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z294,Z4070,(R (R Z7797 u44 44) u108 108),Z294⟩,⟨Z1091,(R Z5016 u48 48),Z1091,Z1091⟩,⟨Z1863,Z6184,Z1863,Z1863⟩,⟨(R (R Z2784 u120 120) u126 126),Z7108,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z429,Z4383,Z429,Z429⟩,⟨Z1235,Z5213,Z1235,Z1235⟩,⟨(R u103 Z2061 103),Z6426,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3037,(R Z7296 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z565,(R Z4746 u48 48),Z565,Z565⟩,⟨Z1445,(R Z5527 u48 48),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6616,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R Z7428 u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R Z7463 u80 80),(R u65 Z23 65)⟩,⟨(R (R Z616 u80 80) u108 108),Z4777,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5608,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R Z6733 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3852,Z7646,Z172⟩,⟨(R Z959 u20 20),Z4914,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1737,Z6012,Z1737,Z1737⟩,⟨(R u49 Z2578 49),(R (R Z6975 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4148 u32 32),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1140,Z5092,Z1140,Z1140⟩,⟨Z1948,Z6256,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7150,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z488,(R Z4514 u32 32),Z488,Z488⟩,⟨Z1327,(R Z5261 u32 32),Z1327,Z1327⟩,⟨(R Z2159 u44 44),Z6480,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7327,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7499,(R u1 Z40 1)⟩,⟨Z715,(R Z4815 u32 32),Z715,Z715⟩,⟨(R u29 Z1505 29),Z5666,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6796,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R (R Z7671 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u84 Z1024 84),Z4960,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1791 u39 39),Z6078,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),(R Z7053 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z364,Z4206,Z364,Z364⟩,⟨Z1169,(R Z5122 u48 48),Z1169,Z1169⟩,⟨Z1974,(R Z6310 u80 80),Z1974,Z1974⟩,⟨(R u113 Z2921 113),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z4553,Z510,Z510⟩,⟨Z1369,(R (R Z5306 u48 48) u63 63),Z1369,Z1369⟩,⟨(R Z2211 u44 44),Z6536,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3333,(R (R Z7378 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7533,Z88⟩,⟨(R Z773 u80 80),Z4840,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5724 u32 32) u63 63),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z272,(R Z4030 u48 48),Z7743,Z272⟩,⟨(R u84 Z1040 84),Z4993,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1837,Z6134,Z1837,Z1837⟩,⟨Z2731,Z7082,Z2731,Z2731⟩⟩,⟨⟨Z389,Z4334,Z389,Z389⟩,⟨Z1199,(R Z5156 u63 63),Z1199,Z1199⟩,⟨(R u103 Z2025 103),Z6378,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z3015,(R (R Z7241 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z545,(R (R Z4708 u48 48) u63 63),Z545,Z545⟩,⟨Z1410,(R Z5468 u48 48),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6578,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3397,(R Z7412 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7588,(R u65 Z126 65)⟩,⟨(R Z905 u20 20),Z4869,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5842 u63 63),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6932 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z4084,(R (R Z7818 u44 44) u108 108),Z298⟩,⟨Z1114,(R Z5037 u48 48),Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z6194,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2791 56),Z7113,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4418 u63 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1244 84),(R Z5224 u32 32),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2069,Z6436,Z2069,Z2069⟩,⟨Z3051,(R Z7301 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z570,Z4754,Z570,Z570⟩,⟨(R u124 Z1449 124),(R Z5535 u32 32),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2321 109),(R (R Z6636 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3465,(R Z7434 u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R (R (R Z7470 u44 44) u80 80) u108 108),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4799,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),Z5618,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z6757 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z178,Z3868,Z7652,Z178⟩,⟨(R u84 Z970 84),Z4924,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1758,Z6030,Z1758,Z1758⟩,⟨(R u49 Z2589 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4156,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1145,(R Z5097 u48 48),Z1145,Z1145⟩,⟨Z1956,(R (R Z6266 u44 44) u108 108),Z1956,Z1956⟩,⟨(R u56 Z2852 56),Z7158,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z497,(R Z4519 u32 32),Z497,Z497⟩,⟨Z1347,Z5268,Z1347,Z1347⟩,⟨Z2172,Z6498,Z2172,Z2172⟩,⟨(R Z3260 u128 128),(R (R Z7336 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7506,(R u1 Z44 1)⟩,⟨(R Z721 u80 80),(R Z4821 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5674,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z6811 u44 44) u108 108),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3991,(R (R Z7690 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u84 Z1028 84),(R Z4968 u32 32),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1809 103),Z6092,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7068 u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z368,(R Z4212 u32 32),Z368,Z368⟩,⟨Z1173,Z5132,Z1173,Z1173⟩,⟨(R u103 Z2006 103),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2942,(R Z7199 u80 80),Z2942,Z2942⟩⟩,⟨⟨Z518,Z4594,Z518,Z518⟩,⟨Z1381,(R Z5430 u63 63),Z1381,Z1381⟩,⟨Z2229,(R (R Z6544 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3351,Z7384,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3674,(R (R Z7548 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z779,(R Z4848 u63 63),Z779,Z779⟩,⟨(R u93 Z1583 93),(R (R Z5742 u32 32) u63 63),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),(R (R Z6866 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,Z4050,(R (R Z7751 u44 44) u108 108),Z285⟩,⟨(R u29 Z1056 29),(R Z5002 u32 32),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1847,Z6146,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z7088 u44 44) u108 108),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z398,(R Z4350 u48 48),Z398,Z398⟩,⟨(R u56 Z1205 56),Z5172,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2030,Z6410,Z2030,Z2030⟩,⟨(R u124 Z3028 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z556,Z4737,Z556,Z556⟩,⟨Z1416,(R Z5480 u63 63),Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z6588,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3433,(R (R (R Z7416 u44 44) u80 80) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R (R Z7612 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z921 84),(R Z4888 u63 63),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5970 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z4098,(R (R Z7824 u44 44) u108 108),Z317⟩,⟨Z1121,(R (R Z5050 u48 48) u63 63),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6208 u44 44) u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2829 103),Z7120,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z459,Z4434,Z459,Z459⟩,⟨(R u93 Z1281 93),Z5237,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6454,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3093 124),(R Z7305 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z577,Z4759,Z577,Z577⟩,⟨(R u84 Z1453 84),(R Z5546 u48 48),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2326 109),Z6656,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3493,(R Z7442 u80 80),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28802 ok28802)
