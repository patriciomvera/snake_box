import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s36739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7986815065) (lf 7231952413996934955016) (lf 57349)) (node (lf 86441664234464075638292494) (lf 954849988058832926) (lf 1098986069003108384) (lf 86441664234464075638292494)) (node (lf 1548467) (lf 7527172388865490616350) (lf 1548467) (lf 1548467)) (node (lf 1108007568553951382) (lf 792718756098211854) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 4899151881) (lf 3457297) (lf 7231952416195958210572) (lf 4899151881)) (node (lf 11879637157) (lf 1135007172595253302) (lf 882796792335859750) (lf 11879637157)) (node (lf 96716463925156082222497824) (lf 9371765740242601426990) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15101304989) (lf 5905842203) (lf 15101304989) (lf 15101304989))) (node (node (lf 10035244966473235529736) (lf 3547567) (lf 9002839848374808018958) (lf 10035244966473235529736)) (node (lf 61026184060967) (lf 5829873772398985314328) (lf 9076861034940148318264) (lf 61026184060967)) (node (lf 99135754527527676485877828) (lf 138550679928886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 936849887965347896) (lf 7852564549) (lf 7852564549))) (node (node (lf 118208171532423) (lf 3219847) (lf 6493992586751244533782) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966907023) (lf 1130480481410842632) (lf 14966907023) (lf 14966907023)) (node (lf 1135037413527748780) (lf 1130538762373087342) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1597579) (lf 1007731) (lf 8707754990291166740488) (lf 1597579)) (node (lf 35736342749209) (lf 900814494413422636) (lf 129749620555808) (lf 35736342749209)) (node (lf 4362575925) (lf 9371954882630858309662) (lf 4362575925) (lf 4362575925)) (node (lf 5973385289) (lf 85222083526676) (lf 5973385289) (lf 5973385289))) (node (node (lf 3020136461) (lf 3359007) (lf 1044912086343942156) (lf 3020136461)) (node (lf 12416589961) (lf 12885450816) (lf 9076626843361478115376) (lf 12416589961)) (node (lf 1613893) (lf 9298167915131978907694) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 792723704772952100) (lf 1843423) (lf 1843423))) (node (node (lf 29139004465171) (lf 3440973) (lf 9003056021156922195982) (lf 29139004465171)) (node (lf 131403384971407) (lf 94568200896536) (lf 9076843027138708570180) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 9371909865326282195008) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274535) (lf 107760394633284) (lf 7047274535) (lf 7047274535))) (node (node (lf 48929945346057) (lf 918841536568459288) (lf 9076734915458884042774) (lf 48929945346057)) (node (lf 101717107859607) (lf 9371765730346996776988) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 891797947497889800) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 7674485120582419595272) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 115457101795695841518534718) (lf 6493893502061884063756) (lf 11074084997)) (node (lf 319523) (lf 900827139535339566) (lf 7674638258362913259556) (lf 319523)) (node (lf 16980091061) (lf 7084369473998944649260) (lf 16980091061) (lf 16980091061)) (node (lf 1007699) (lf 1071941933398343700) (lf 1007699) (lf 1007699))) (node (node (lf 7527046286980775231620) (lf 3309863) (lf 738668406630514702) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 9002947953457562779696) (lf 8633859947400709554314)) (node (lf 12027736550504451858498) (lf 7822320306140008218676) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106389051217826615441096736) (lf 891803996086911014) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 99516071190661) (lf 3277145) (lf 6493992585651732906004) (lf 99516071190661)) (node (lf 12953460911) (lf 9371810764144247308312) (lf 9076870049835984470086) (lf 12953460911)) (node (lf 100344827885064449117683724) (lf 9298122893429356281928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 1062958374113345606) (lf 15503777959) (lf 15503777959))) (node (node (lf 101715094462613) (lf 878297595318222876) (lf 792724797103849504) (lf 101715094462613)) (node (lf 35737953558553) (lf 8265096193911231774748) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762089264516544363790356) (lf 698136016963354636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 738665108095631368) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 828739301008474124) (lf 4764852231)) (node (lf 15369412773) (lf 12080144436) (lf 891802892078989348) (lf 15369412773)) (node (lf 12953575583) (lf 116559775957036) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 1130538756467507222) (lf 1663131) (lf 1663131))) (node (node (lf 2214715401) (lf 3522869) (lf 8560027918612425900046) (lf 2214715401)) (node (lf 130303739125925) (lf 1135024762163740739) (lf 9076680890955053170744) (lf 130303739125925)) (node (lf 48933703852103) (lf 7896071254737473241142) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892547) (lf 936845489918836784) (lf 1892547) (lf 1892547))) (node (node (lf 47832447000599) (lf 3309929) (lf 8560172037099036901396) (lf 47832447000599)) (node (lf 33538930286629) (lf 138548666662936) (lf 9076897092324469669996) (lf 33538930286629)) (node (lf 8707854109071898132676) (lf 123159530176596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 138004279394392) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 1134996726765027356) (lf 1071953475719790624) (lf 1286173)) (node (lf 12416622745) (lf 95668115193886) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 85221547114508) (lf 1761367) (lf 1761367)) (node (lf 140204310323383) (lf 7674584199774221926408) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 958553) (lf 9002839845076273135624) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 10603749406) (lf 1044943972181000224) (lf 105014031999119)) (node (lf 1564851) (lf 9298059819944828796958) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 891797947900542990) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 10268778629) (lf 3162391) (lf 8560117989505461846028) (lf 10268778629)) (node (lf 12416589991) (lf 1144021519950659638) (lf 1044926379995103270) (lf 12416589991)) (node (lf 106115624304824) (lf 105564793733166) (lf 106115624304824) (lf 106115624304824)) (node (lf 16980353229) (lf 127553751547936) (lf 16980353229) (lf 16980353229))) (node (node (lf 10035389090458612383752) (lf 3293509) (lf 8560172033800502018062) (lf 10035389090458612383752)) (node (lf 61027123585063) (lf 7895909108658213191704) (lf 8560181070686570725444) (lf 61027123585063)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1062950677531951160) (lf 16443580645) (lf 16443580645))) (node (node (lf 7896026205551489900690) (lf 3539325) (lf 792716003695263766) (lf 7896026205551489900690)) (node (lf 9002857885867424645268) (lf 7822203199355556839452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071971074081079438) (lf 698140414741495816) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718443) (lf 5534653800828964536328) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1089541) (lf 2056435) (lf 8560226073697495678984) (lf 1089541)) (node (lf 53330676293663) (lf 1008900880973979692) (lf 1099005860212703264) (lf 53330676293663)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 53332287234073) (lf 1130494775867523092) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81000834017453136196747268) (lf 3490079) (lf 8707908114877520871436) (lf 81000834017453136196747268)) (node (lf 828759099600830600) (lf 1144019869408149568) (lf 8560172052492199690288) (lf 828759099600830600)) (node (lf 97926681115941660810297348) (lf 9372080992216517935150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114587351) (lf 891802896575283236) (lf 17114587351) (lf 17114587351))) (node (node (lf 46732801187861) (lf 3375445) (lf 675621310113693716) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 6715425574329711493144) (lf 936857580050448454) (lf 8781442908838841073806)) (node (lf 15772262603) (lf 138551351017536) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 1062957274601717828) (lf 7986798663) (lf 7986798663))) (node (node (lf 48930482233365) (lf 10939990040) (lf 9076861016248450646038) (lf 48930482233365)) (node (lf 135801968418967) (lf 105563585773596) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430150867) (lf 85221278679048) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 9002650693891923230728) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13221601413) (lf 1148555359906676926) (lf 7231790286609372577804) (lf 13221601413)) (node (lf 1466531) (lf 13087653934) (lf 9002803831672416895012) (lf 1466531)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 792718756635082774) (lf 1810643) (lf 1810643))) (node (node (lf 3154239495) (lf 3457325) (lf 882783596853854222) (lf 3154239495)) (node (lf 59926672416805) (lf 1135019264605519939) (lf 1098975073886994480) (lf 59926672416805)) (node (lf 12027736550504384708614) (lf 7822338320538517733428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123709958095056) (lf 137999850078246) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117108525670533) (lf 3473755) (lf 9002749779680795328532) (lf 117108525670533)) (node (lf 3691421747) (lf 109961363914776) (lf 9076861048134287851600) (lf 3691421747)) (node (lf 114912724082885) (lf 139651399532616) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 1130537660177088582) (lf 15638257865) (lf 15638257865))) (node (node (lf 101165338640532) (lf 864776894858919964) (lf 936839987327189024) (lf 101165338640532)) (node (lf 4362543157) (lf 9371909845535072895004) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319301) (lf 85221546655756) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980596) (lf 882780298318970888) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1044912086343483404) (lf 9597689991)) (node (lf 1368103) (lf 1144013272338382900) (lf 8560226089090658467876) (lf 1368103)) (node (lf 17114325175) (lf 9371954890327439704108) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 96760244731931) (lf 6510321741) (lf 6510321741))) (node (node (lf 5436088335) (lf 3506487) (lf 747675609374965774) (lf 5436088335)) (node (lf 103915728511117) (lf 15033983072) (lf 9002902921859335503928) (lf 103915728511117)) (node (lf 48933166964745) (lf 9371810780636921724982) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 1044931880975925296) (lf 1925283) (lf 1925283))) (node (node (lf 84023517546408279848181766) (lf 3309933) (lf 8560181044298291658772) (lf 84023517546408279848181766)) (node (lf 64324987297813) (lf 7084261378811794538524) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415751) (lf 139652204838996) (lf 14027415751) (lf 14027415751)) (node (lf 13429720636300764741676) (lf 134148203937819) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 85837127663781805736280084) (lf 774708756708950046) (lf 891813885987192864) (lf 85837127663781805736280084)) (node (lf 499763) (lf 8264952079822667284510) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 1062934733606715404) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050111280365750) (lf 6789149491433807593480) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1335429) (lf 7852466233) (lf 882780299661443080) (lf 1335429)) (node (lf 999903581552459926) (lf 1144003926154002462) (lf 1107994367903711264) (lf 999903581552459926)) (node (lf 1466539) (lf 112160789856286) (lf 1466539) (lf 1466539)) (node (lf 6510288983) (lf 137998239465486) (lf 6510288983) (lf 6510288983))) (node (node (lf 1006739467) (lf 3424537) (lf 8560172032700990390284) (lf 1006739467)) (node (lf 15637880999) (lf 954868685058244672) (lf 9076861025044543668262) (lf 15637880999)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 138004682096672) (lf 1826911) (lf 1826911))) (node (node (lf 10134659219) (lf 3227975) (lf 8560181040999756775438) (lf 10134659219)) (node (lf 91277957880799342247591950) (lf 7084261376612771282968) (lf 936856480538820676) (lf 91277957880799342247591950)) (node (lf 128107132035269) (lf 112163071557696) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1130538758749208632) (lf 15906676933) (lf 15906676933))) (node (node (lf 1253401) (lf 734172511369134104) (lf 828744800714293270) (lf 1253401)) (node (lf 65424767508519) (lf 7527082315773431414812) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 747682759421771784) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 7674476113383164837896) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4630585349) (lf 114852565098911132447113276) (lf 1062924286098604040) (lf 4630585349)) (node (lf 4362346525) (lf 1135001675037114412) (lf 1108016358136594464) (lf 4362346525)) (node (lf 8389107757) (lf 8264925065921484406828) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 1130511268542185492) (lf 778333) (lf 778333))) (node (node (lf 95118293049477) (lf 3227941) (lf 9076897039547911536652) (lf 95118293049477)) (node (lf 1044936280432230536) (lf 1008916274136809539) (lf 7674737344151785357360) (lf 1044936280432230536)) (node (lf 8412670172896167502018) (lf 9297978767246163886132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1062939682415673380) (lf 17114587295) (lf 17114587295))) (node (node (lf 86321931657363) (lf 3490133) (lf 828743699054985236) (lf 86321931657363)) (node (lf 1450033) (lf 7084369463003828371480) (lf 1062958370959065158) (lf 1450033)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375))) (node (node (lf 31338296188937) (lf 1135014318682636312) (lf 882795691481792544) (lf 31338296188937)) (node (lf 9076653869361651925158) (lf 7822320292945868685340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 1062934733338279944) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 666607517547266056) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 7231862348606289805445) (lf 8523849793) (lf 9002677717688710758412) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 819754099167117364) (lf 7674674287159932289060) (lf 10773132750418740527108)) (node (lf 4228309039) (lf 7896107278036934131756) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 1130512368188047382) (lf 1827027) (lf 1827027))) (node (node (lf 96217938911367) (lf 3506479) (lf 1044913185855111182) (lf 96217938911367)) (node (lf 90671650296583557193433100) (lf 1008922871206674499) (lf 9076861030542101807152) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 9298113875234985246772) (lf 15503909063) (lf 15503909063)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822230220957885309074) (lf 3473761) (lf 9002803822876323872788) (lf 7822230220957885309074)) (node (lf 16308936883) (lf 112160387203096) (lf 1108013059601662040) (lf 16308936883)) (node (lf 121510062301381) (lf 9298113888429124780108) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 1044949473161969744) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 918841536836894748) (lf 1107976775717404704) (lf 1269787)) (node (lf 106115288719541) (lf 138548935098396) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 792718755963994124) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1044909887320227848) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134610055) (lf 3178761) (lf 6493992581253686394892) (lf 10134610055)) (node (lf 10847144907794593103878) (lf 878307492667850806) (lf 9076861023945032040484) (lf 10847144907794593103878)) (node (lf 9371810785588483047582) (lf 8264952088618760306734) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8389369941) (lf 101163324604448) (lf 8389369941) (lf 8389369941))) (node (node (lf 5435924489) (lf 3440955) (lf 8707655914397899292686) (lf 5435924489)) (node (lf 6936768500368374268044) (lf 16912769148) (lf 9002947957855609290808) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 7896125297933001785398) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1098975076504469552) (lf 1876069) (lf 1876069))) (node (node (lf 87421443301511) (lf 3309935) (lf 9076861015148939018260) (lf 87421443301511)) (node (lf 134702591025331) (lf 8264852999531353325596) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730823) (lf 139652339056726) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590605) (lf 1130533264412213352) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 846763051944411276) (lf 810734798842003486) (lf 1062950674377408544) (lf 846763051944411276)) (node (lf 516147) (lf 7527091324072197799966) (lf 516147) (lf 516147)) (node (lf 103367511405016791359471638) (lf 1130538755796418572) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372058511608756486326) (lf 7231916385199915925512) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1335431) (lf 7047159865) (lf 9076680864566774104072) (lf 1335431)) (node (lf 2214846493) (lf 810742501865848876) (lf 1071971067906097184) (lf 2214846493)) (node (lf 2056363) (lf 117658348077086) (lf 2056363) (lf 2056363)) (node (lf 5973401625) (lf 1071941932995690510) (lf 5973401625) (lf 5973401625))) (node (node (lf 11476787339) (lf 3440925) (lf 8560181039900245147660) (lf 11476787339)) (node (lf 15637815461) (lf 1008911880586788928) (lf 828759094365454384) (lf 15637815461)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 135250333057056) (lf 8523604055) (lf 8523604055))) (node (node (lf 14161207443) (lf 3375433) (lf 1044913185855569934) (lf 14161207443)) (node (lf 97318524510351) (lf 7379472332187444281368) (lf 1071964470836396100) (lf 97318524510351)) (node (lf 1044949476249747652) (lf 9298113881832055013440) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369543845) (lf 936856485035114564) (lf 15369543845) (lf 15369543845))) (node (node (lf 18143619768329) (lf 783715955561054232) (lf 9076680872263355498518) (lf 18143619768329)) (node (lf 93696104730989123407855654) (lf 9297969746852769595420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1513262256791060552) (lf 828747552714588168) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1990771) (lf 639585916024897544) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630683653) (lf 1139548160517701820) (lf 9003074032256896827400) (lf 4630683653)) (node (lf 6509830169) (lf 1144021519279570988) (lf 747687704002871332) (lf 6509830169)) (node (lf 12953559197) (lf 7822230229749414133804) (lf 12953559197) (lf 12953559197)) (node (lf 778323) (lf 137998642118676) (lf 778323) (lf 778323))) (node (node (lf 774704907278172292) (lf 3162407) (lf 6493929531958414721038) (lf 774704907278172292)) (node (lf 11745468587) (lf 1144024264971190339) (lf 9002902917461288992816) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 105565196386356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321745) (lf 1130500274633703462) (lf 6510321745) (lf 6510321745))) (node (node (lf 117108525670547) (lf 3424599) (lf 1062930883167911956) (lf 117108525670547)) (node (lf 4362477613) (lf 7527136356769936703512) (lf 8707908146763358076998) (lf 4362477613)) (node (lf 59928820162573) (lf 9298113886230101524552) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 108862053744710) (lf 16040911047) (lf 16040911047))) (node (node (lf 84628054252200188107210772) (lf 711654507528044572) (lf 1044925280483049504) (lf 84628054252200188107210772)) (node (lf 1515577) (lf 112160655638556) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 6124994647185017716744) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2617319431) (lf 1024097) (lf 8707538819708075819020) (lf 2617319431)) (node (lf 12148121765) (lf 954862082686738484) (lf 9076626836764408348708) (lf 12148121765)) (node (lf 8523341871) (lf 7896125292435443646508) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 1062934734277804054) (lf 1728715) (lf 1728715))) (node (node (lf 1006739465) (lf 3375413) (lf 6493992582353198022670) (lf 1006739465)) (node (lf 90673421238059478307602444) (lf 1135023662652096579) (lf 882806687940509752) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 9298167918430513791028) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 1130504673351368752) (lf 1876163) (lf 1876163))) (node (node (lf 1237015) (lf 3342691) (lf 8707691946493453205524) (lf 1237015)) (node (lf 1482805) (lf 117657945423896) (lf 9076861061328427384936) (lf 1482805)) (node (lf 121510062301325) (lf 9371954907919625748556) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 1130534362313244752) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286299) (lf 1008892084880957468) (lf 936845484885409824) (lf 1286299)) (node (lf 106115288719513) (lf 7379472335485979164702) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364884) (lf 1130511268005314572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975031351) (lf 1107960283042938888) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13355901063) (lf 3326217) (lf 7674638245168773726220) (lf 13355901063)) (node (lf 12282290311) (lf 1008906378532118582) (lf 9076590809066900946982) (lf 12282290311)) (node (lf 35737953509409) (lf 7896026214343152943150) (lf 35737953509409) (lf 35737953509409)) (node (lf 8389369885) (lf 107760394469408) (lf 8389369885) (lf 8389369885))) (node (node (lf 3288604681) (lf 3350935) (lf 7305739393590442262542) (lf 3288604681)) (node (lf 8707709974640019669132) (lf 17046683715) (lf 1107986671322464312) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 117659958689846) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 1130538758212337712) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782161559) (lf 3252619) (lf 936831191234117654) (lf 118209782161559)) (node (lf 134702591025317) (lf 6420241642551826022428) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730767) (lf 139654889193596) (lf 16040730767) (lf 16040730767)) (node (lf 1135037413930598604) (lf 1071986464089030764) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 8117414155484147122316) (lf 864777994370547742) (lf 936856480001851424) (lf 8117414155484147122316)) (node (lf 417819) (lf 8265006123018195828766) (lf 417819) (lf 417819)) (node (lf 135804653068487) (lf 137998239006734) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 8707655911099364409352) (lf 7986913337) (lf 7986913337)))))) (node (node (node (node (node (lf 155653) (lf 7986815033) (lf 7305739390291907379208) (lf 155653)) (node (lf 86441664369572614550798358) (lf 1008895937332641822) (lf 1107993268392067104) (lf 86441664369572614550798358)) (node (lf 1548459) (lf 7822320294045380313118) (lf 1548459) (lf 1548459)) (node (lf 1108003719927611542) (lf 1130504671069667342) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9740205143286557491204) (lf 3522833) (lf 7305739392490930634764) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 1135007169977540662) (lf 8707745999584586399782) (lf 12416508069)) (node (lf 106115557171377) (lf 7379562416274619760686) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 10402594848) (lf 14832804045) (lf 14832804045))) (node (node (lf 10035389081661311385608) (lf 3178821) (lf 9076626824669780443150) (lf 10035389081661311385608)) (node (lf 61026184060943) (lf 6346382606463792283672) (lf 9076897063737167347768) (lf 61026184060943)) (node (lf 99135164195684672269221896) (lf 139650191573046) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 1130517868027969592) (lf 7852564517) (lf 7852564517))) (node (node (lf 118209782210711) (lf 3416479) (lf 738672808166719510) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 7895981168451274506268) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040648847) (lf 698136016694919176) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1130538762775740532) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335443) (lf 1007723) (lf 9002902895471056437256) (lf 1335443)) (node (lf 53328528793625) (lf 900827139401121836) (lf 130849266401312) (lf 53328528793625)) (node (lf 4362575917) (lf 138549069316126) (lf 4362575917) (lf 4362575917)) (node (lf 48933972287513) (lf 137998641659924) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 5167620109) (lf 3408159) (lf 1062926485121859596) (lf 5167620109)) (node (lf 15637881009) (lf 13087801408) (lf 7305793455477668479024) (lf 15637881009)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114603743) (lf 1130500274499485732) (lf 17114603743) (lf 17114603743))) (node (node (lf 29139004497941) (lf 3457357) (lf 9076842997451894620174) (lf 29139004497941)) (node (lf 131403384938639) (lf 6715398552731947221016) (lf 9003074065242245660740) (lf 131403384938639)) (node (lf 1044949476249731208) (lf 123158187999296) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986864231) (lf 138001863344196) (lf 7986864231) (lf 7986864231))) (node (node (lf 48932092846103) (lf 954852741401444376) (lf 1044917583902081046) (lf 48932092846103)) (node (lf 135802102669479) (lf 7527136358968959959068) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734856) (lf 1130512367248523272) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880275) (lf 639585919782993928) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221568645) (lf 1148555360443678942) (lf 7674485122781442850828) (lf 13221568645)) (node (lf 1351843) (lf 918841538044854318) (lf 792723700276658212) (lf 1351843)) (node (lf 12684992669) (lf 8264961094718503436332) (lf 12684992669) (lf 12684992669)) (node (lf 679963) (lf 1130538756333289492) (lf 679963) (lf 679963))) (node (node (lf 918828892453707908) (lf 3326247) (lf 747675606019473422) (lf 918828892453707908)) (node (lf 1417261) (lf 13691543628) (lf 1044931877553242160) (lf 1417261)) (node (lf 12027664485213765386246) (lf 109963242962996) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123709958095056) (lf 1130512369261789222) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117108257235077) (lf 3359067) (lf 6789140490831622602772) (lf 117108257235077)) (node (lf 12953460909) (lf 7822320290746845429784) (lf 1044949469739286608) (lf 12953460909)) (node (lf 100344827939109294114947084) (lf 9371909869724328706120) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 1130533262130511942) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 101715094462601) (lf 810737553593761820) (lf 828753594659684384) (lf 101715094462601)) (node (lf 4362543159) (lf 116558702215196) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 698139315498287116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 747672307484590088) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 882782497342226444) (lf 2617434119)) (node (lf 99517413499013) (lf 13087703092) (lf 8560181053094384680996) (lf 99517413499013)) (node (lf 17114341567) (lf 117659287601196) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 90170355646496) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 3288457225) (lf 3359031) (lf 9002749776382260445198) (lf 3288457225)) (node (lf 130303739125901) (lf 1144031961552699459) (lf 891813887195267128) (lf 130303739125901)) (node (lf 57729796874311) (lf 8265006136212335362102) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 936845487771353136) (lf 1892515) (lf 1892515))) (node (node (lf 47832447049751) (lf 3178861) (lf 9002893894868871446548) (lf 47832447049751)) (node (lf 31339638464533) (lf 139648178307096) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 9298167936022699835476) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930564993069) (lf 129752774836312) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 18143888187405) (lf 1134992876326379548) (lf 1098975073886666784) (lf 18143888187405)) (node (lf 12953526425) (lf 9297942726354516951070) (lf 12953526425) (lf 12953526425)) (node (lf 65426915254343) (lf 137998105247756) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310192311) (lf 738665111585325064) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1106053) (lf 958521) (lf 9076626821371245559816) (lf 1106053)) (node (lf 122606218043535) (lf 13087522846) (lf 1062958370958917664) (lf 122606218043535)) (node (lf 1564843) (lf 9371846796239801221150) (lf 1564843) (lf 1564843)) (node (lf 48934106603593) (lf 1130512367651176462) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 13490004101) (lf 3277079) (lf 8707691942095406694412) (lf 13490004101)) (node (lf 11879637129) (lf 900827140743299136) (lf 1071947978161979430) (lf 11879637129)) (node (lf 106115624304816) (lf 9298023799943902789678) (lf 106115624304816) (lf 106115624304816)) (node (lf 14832738461) (lf 138004279394336) (lf 14832738461) (lf 14832738461))) (node (node (lf 10035389090458612367368) (lf 3342661) (lf 9002893891570336563214) (lf 10035389090458612367368)) (node (lf 61026049777679) (lf 8264843990133075312664) (lf 8707755023276515573828) (lf 61026049777679)) (node (lf 128107132035271) (lf 9298059838636526469184) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1130533261190987832) (lf 15638241477) (lf 15638241477))) (node (node (lf 7896026202252887867526) (lf 3359103) (lf 9002803823975835500566) (lf 7896026202252887867526)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 1071978771065159822) (lf 85221278220296) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773485231) (lf 630578716770140168) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 872488965) (lf 2056427) (lf 9002947931467330224136) (lf 872488965)) (node (lf 2214830105) (lf 11544059948) (lf 1108013059601661984) (lf 2214830105)) (node (lf 4094074909) (lf 7084333445201925619756) (lf 4094074909) (lf 4094074909)) (node (lf 6510288921) (lf 792718756500865044) (lf 6510288921) (lf 6510288921))) (node (node (lf 95118293049483) (lf 3522847) (lf 9003074034455920082956) (lf 95118293049483)) (node (lf 1044936280432230564) (lf 1144019866924638272) (lf 8707746005082144538672) (lf 1044936280432230564)) (node (lf 97926681115943859833552900) (lf 7084369478396991160372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14967038111) (lf 1130512369127571492) (lf 14967038111) (lf 14967038111))) (node (node (lf 83417800140907063963435012) (lf 3391829) (lf 675621313871790100) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8560226107782356140102) (lf 8781505959783715651726)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 1130533261996294212) (lf 7986798631) (lf 7986798631))) (node (node (lf 31337759285257) (lf 10201096216) (lf 747687700647411744) (lf 31337759285257)) (node (lf 135802505322663) (lf 9298023790048298139676) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309199059) (lf 137997836812296) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 5534689829625983565832) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074183301) (lf 9408965512754617893054) (lf 7305577262904345001996) (lf 11074183301)) (node (lf 1351717) (lf 1135002774548742190) (lf 9076590807967389319204) (lf 1351717)) (node (lf 4362592311) (lf 105564659515436) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 1130500273559961622) (lf 1810635) (lf 1810635))) (node (node (lf 3154370575) (lf 3359023) (lf 891790796242812942) (lf 3154370575)) (node (lf 59926672416781) (lf 1144026463994478659) (lf 1107982273275953200) (lf 59926672416781)) (node (lf 14430052551) (lf 8265060178308352278580) (lf 14430052551) (lf 14430052551)) (node (lf 15101313232) (lf 1130531060959739942) (lf 15101313232) (lf 15101313232))) (node (node (lf 117110136348821) (lf 3318163) (lf 747678907909849108) (lf 117110136348821)) (node (lf 3557187603) (lf 9298059816646293913624) (lf 1062977062656868440) (lf 3557187603)) (node (lf 114912724082829) (lf 9372081006510169096264) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 1130538759688732742) (lf 15638241481) (lf 15638241481))) (node (node (lf 828746454143238280) (lf 900809546141335580) (lf 91265370996768) (lf 828746454143238280)) (node (lf 3825639449) (lf 123155772080156) (lf 3825639449) (lf 3825639449)) (node (lf 117112149942421) (lf 738675560435449868) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513849524) (lf 891787497707929608) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 1062926485121400844) (lf 10134560903)) (node (lf 56628540203047) (lf 1144013269854871604) (lf 1044925280483475492) (lf 56628540203047)) (node (lf 12819226783) (lf 138550008840236) (lf 12819226783) (lf 12819226783)) (node (lf 8389402717) (lf 96767425511456) (lf 8389402717) (lf 8389402717))) (node (node (lf 5436219407) (lf 3211577) (lf 9002758783581515202574) (lf 5436219407)) (node (lf 130304007577741) (lf 1135030262339436640) (lf 9076689898154307928120) (lf 130304007577741)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 1130531061630828592) (lf 1990851) (lf 1990851))) (node (node (lf 84023517546408279781031942) (lf 3162479) (lf 9076689878363098628116) (lf 84023517546408279781031942)) (node (lf 93091568025198314593337364) (lf 7526983236581629083676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730827) (lf 9372081013107238862932) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639757) (lf 138005084799064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 85837127663781805736280076) (lf 878296495940796446) (lf 936849882931986464) (lf 85837127663781805736280076)) (node (lf 499755) (lf 98966650126366) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151174) (lf 1071941932861472780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050111280234678) (lf 7305658325498614562824) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 1597573) (lf 860249) (lf 8560172030501967134728) (lf 1597573)) (node (lf 999903581552459918) (lf 1144001175226966046) (lf 114355115524128) (lf 999903581552459918)) (node (lf 1466523) (lf 7896161313535881281566) (lf 1466523) (lf 1466523)) (node (lf 53332287348761) (lf 1044920335231418382) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 9597722763) (lf 3522841) (lf 9076680866765797359628) (lf 9597722763)) (node (lf 15637733513) (lf 954868679756505152) (lf 7231952435987167510576) (lf 15637733513)) (node (lf 581699) (lf 112161863598126) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 134150821412896) (lf 6510338135) (lf 6510338135))) (node (node (lf 12013707411) (lf 3260743) (lf 9002902898769591320590) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 7379409281792660979736) (lf 8560226106682844512324) (lf 91277957943850287122169870)) (node (lf 114912455598217) (lf 7896161332227578953792) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 891820488761327684) (lf 15906676901) (lf 15906676901))) (node (node (lf 18143619768341) (lf 702645109250031640) (lf 9076626829067826954262) (lf 18143619768341)) (node (lf 65424767508503) (lf 7822230220953321111580) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436448841) (lf 1130494775062216712) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 630578720528236552) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 1071931485487562760) (lf 2483134469)) (node (lf 6509830173) (lf 1135001672419401772) (lf 1108019656671526944) (lf 6509830173)) (node (lf 8389107741) (lf 95669054717996) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 891797948303196180) (lf 761939) (lf 761939))) (node (node (lf 112710479093893) (lf 3260709) (lf 6051198666989325418510) (lf 112710479093893)) (node (lf 1044936280432214152) (lf 13422362691) (lf 891809489148756016) (lf 1044936280432214152)) (node (lf 7822338331541218279556) (lf 9371765743541136310324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297))) (node (node (lf 99516071190675) (lf 3539285) (lf 882786895388737556) (lf 99516071190675)) (node (lf 35737416622125) (lf 7896026202248525037592) (lf 1071965570348023878) (lf 35737416622125)) (node (lf 42336231399437) (lf 9298077857433082495048) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 936857584546742342) (lf 15638257863) (lf 15638257863))) (node (node (lf 48930482233353) (lf 1143997876692082712) (lf 891802890870751264) (lf 48930482233353)) (node (lf 9076653869361651925142) (lf 109961632350236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1130533257969762312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852564533) (lf 8707529810309797806088) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1105927) (lf 1040481) (lf 675616912067182604) (lf 1105927)) (node (lf 10773348927599370608674) (lf 864790095440904244) (lf 828752497295687716) (lf 10773348927599370608674)) (node (lf 4228309023) (lf 109962706092076) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 1130517865746268182) (lf 1827019) (lf 1827019))) (node (node (lf 10671480967) (lf 3178801) (lf 1071934784021987342) (lf 10671480967)) (node (lf 90673421238059478307651620) (lf 14227767363) (lf 9076897059339120836656) (lf 90673421238059478307651620)) (node (lf 14430036103) (lf 9371900851529957670964) (lf 14430036103) (lf 14430036103)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7231952420594004721684) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 7896161310237346398232) (lf 1099008059235991640) (lf 12282388627)) (node (lf 130306155323589) (lf 8265105227498765598796) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 1130531063778312272) (lf 16040960235) (lf 16040960235))) (node (node (lf 237595) (lf 954852741669879836) (lf 828759092217905184) (lf 237595)) (node (lf 12416639157) (lf 139648446742556) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 828747552983023628) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800663) (lf 1062924286098145288) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 738667310608580620) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 900827140072210486) (lf 792724799788285990) (lf 10847144912192639614982)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 138001057775648) (lf 6241820701) (lf 6241820701))) (node (node (lf 3288604685) (lf 3473723) (lf 9002803819577788989454) (lf 3288604685)) (node (lf 8707709976289488486564) (lf 16912449603) (lf 1044936275599753272) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 8265060179407863906358) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 1130537658700693552) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615985504407) (lf 3342703) (lf 738672804677025814) (lf 100615985504407)) (node (lf 134702322573461) (lf 86871887822876) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027382927) (lf 138553498501216) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590573) (lf 1130534363923857512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990878240020267148) (lf 819744752982736926) (lf 1098979471933243424) (lf 990878240020267148)) (node (lf 516139) (lf 100066161770526) (lf 516139) (lf 516139)) (node (lf 135804116164807) (lf 698139315632504846) (lf 135804116164807) (lf 135804116164807)) (node (lf 974965) (lf 7305703361494888349704) (lf 974965) (lf 974965))))) (node (node (node (node (lf 1597575) (lf 13872483031964266987576) (lf 7674737322161552801800) (lf 1597575)) (node (lf 35736342749213) (lf 810742495423397932) (lf 1098992666072973344) (lf 35736342749213)) (node (lf 2056347) (lf 9371909846634584522782) (lf 2056347) (lf 2056347)) (node (lf 53332287332425) (lf 1130534357884059662) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 13624270987) (lf 3473693) (lf 9076689873965052117004) (lf 13624270987)) (node (lf 12416491657) (lf 1008911876090257472) (lf 8560118009296671146032) (lf 12416491657)) (node (lf 1630403) (lf 117659421818926) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 135248185573408) (lf 6376054815) (lf 6376054815))) (node (node (lf 14161436819) (lf 3457353) (lf 1071934784022446094) (lf 14161436819)) (node (lf 131403519221931) (lf 7527046284777389129752) (lf 1098986069003272260) (lf 131403519221931)) (node (lf 936859236700815496) (lf 9371900858127027437632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1892455) (lf 936856482887630916) (lf 1892455) (lf 1892455))) (node (node (lf 31338296188951) (lf 810737553325326360) (lf 891795195497594902) (lf 31338296188951)) (node (lf 93696104730989123407855638) (lf 7896026204447548293148) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 1130504670667014152) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395719213236274) (lf 6051171642093026263048) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 4630814725) (lf 9335178535360133824700) (lf 9076861008551869251592) (lf 4630814725)) (node (lf 53330676293657) (lf 810743601377476654) (lf 6789194542823244169252) (lf 53330676293657)) (node (lf 16980123837) (lf 8264952087519248678956) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 1044920335634071572) (lf 778315) (lf 778315))) (node (node (lf 918820095354028164) (lf 3211559) (lf 7305586271203111387150) (lf 918820095354028164)) (node (lf 11611234443) (lf 1144024269602144328) (lf 9076689893756261417008) (lf 11611234443)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 1130504672680280102) (lf 6510288977) (lf 6510288977))) (node (node (lf 86321931657349) (lf 3473751) (lf 1098959680723746836) (lf 86321931657349)) (node (lf 1369129474381430828) (lf 7822284261949826400280) (lf 9076843028238220197958) (lf 1369129474381430828)) (node (lf 59928551661581) (lf 9371900862525073948744) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911015) (lf 138001997561926) (lf 16040911015) (lf 16040911015))) (node (node (lf 84628054252200188107210760) (lf 774708756574732316) (lf 1062939679260966944) (lf 84628054252200188107210760)) (node (lf 35737953558581) (lf 9298077833243826683932) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610133) (lf 1130537656016338952) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 7305586267904576503816) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4764803079) (lf 1024065) (lf 9076473701182937939980) (lf 4764803079)) (node (lf 11611185285) (lf 1008905283517022260) (lf 7305793448880598712356) (lf 11611185285)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 2056403) (lf 1130533258909286422) (lf 2056403) (lf 2056403))) (node (node (lf 2214715405) (lf 3391797) (lf 6789140487533087719438) (lf 2214715405)) (node (lf 97318390292621) (lf 1144030864524427348) (lf 8560172056890246201400) (lf 97318390292621)) (node (lf 48933166964805) (lf 138550545711156) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 882802294390292528) (lf 1876131) (lf 1876131))) (node (node (lf 47830433718291) (lf 3178857) (lf 9002839851673342902292) (lf 47830433718291)) (node (lf 31339638579237) (lf 123155503644696) (lf 9076897090125446414440) (lf 31339638579237)) (node (lf 130306155323533) (lf 138552156323916) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 127550328864795) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302683) (lf 10940022812) (lf 96762929217568) (lf 1302683)) (node (lf 12416639129) (lf 7527046288075924013086) (lf 12416639129) (lf 12416639129)) (node (lf 1098995421161226388) (lf 891797947766325260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310421719) (lf 6493992579054663139336) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 792710506137124876) (lf 13356032135)) (node (lf 15503646887) (lf 12215148598) (lf 828753596807315494) (lf 15503646887)) (node (lf 4362543153) (lf 8264961095818015064110) (lf 4362543153) (lf 4362543153)) (node (lf 15101305045) (lf 108862053597216) (lf 15101305045) (lf 15101305045))) (node (node (lf 5436088329) (lf 3375425) (lf 828740402667782158) (lf 5436088329)) (node (lf 8707709976289488437388) (lf 17047249022) (lf 9003056044246666379320) (lf 8707709976289488437388)) (node (lf 48933703852041) (lf 123157516910646) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 882806692436803640) (lf 7852630117) (lf 7852630117))) (node (node (lf 100615985488019) (lf 3424633) (lf 82469277925398) (lf 100615985488019)) (node (lf 134702591025301) (lf 6641602571436743295004) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040681671) (lf 16845045787) (lf 16040681671) (lf 16040681671)) (node (lf 1135037413930598572) (lf 1099008061853302892) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1302559) (lf 900806791725080606) (lf 107758045659168) (lf 1302559)) (node (lf 1007667) (lf 105563719991326) (lf 1007667) (lf 1007667)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 974953) (lf 8781442887394336833544) (lf 974953) (lf 974953)))))) (node (node (node (node (node (lf 155655) (lf 7986683961) (lf 828737104132898824) (lf 155655)) (node (lf 86441664369572614550798350) (lf 1008893184392585246) (lf 936857579513495584) (lf 86441664369572614550798350)) (node (lf 1548443) (lf 7896107270340352737310) (lf 1548443) (lf 1548443)) (node (lf 1108007568553853078) (lf 882790748645785614) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 10268778631) (lf 3358995) (lf 7674674273965792755724) (lf 10268778631)) (node (lf 11208532105) (lf 1144014371850010678) (lf 9002893904764476096550) (lf 11208532105)) (node (lf 869299194305118384) (lf 7896071250339426730030) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980353237) (lf 8255111200) (lf 16980353237) (lf 16980353237))) (node (node (lf 10035389090457404407816) (lf 3195205) (lf 7305793436785970806798) (lf 10035389090457404407816)) (node (lf 61026049810471) (lf 7084252369413516525592) (lf 7674737355146901635140) (lf 61026049810471)) (node (lf 114912455614661) (lf 9372080996614564446262) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 138001058037816) (lf 6778560549) (lf 6778560549))) (node (node (lf 6715326495144419672198) (lf 3473789) (lf 7305658333195195957270) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 8264916049926136627228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065159878) (lf 698139315229851656) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438291503) (lf 5239505895649074839560) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1597587) (lf 2072827) (lf 9076689871766028861448) (lf 1597587)) (node (lf 4362346527) (lf 918828892922937388) (lf 134148203937824) (lf 4362346527)) (node (lf 4362575901) (lf 139648580960286) (lf 4362575901) (lf 4362575901)) (node (lf 5973385241) (lf 738675560972320788) (lf 5973385241) (lf 5973385241))) (node (node (lf 5167751181) (lf 3440927) (lf 1098955282677694476) (lf 5167751181)) (node (lf 15637815433) (lf 1135012670153392192) (lf 7674728336952530599984) (lf 15637815433)) (node (lf 97926681115943860034904130) (lf 138550143057966) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101321375) (lf 828752501791981604) (lf 15101321375) (lf 15101321375))) (node (node (lf 46731190542357) (lf 3539277) (lf 9003074035555431710734) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 7084333434206809341976) (lf 9076861041537218084932) (lf 7010555477762724118670)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751))) (node (node (lf 18143619751945) (lf 954846689523949592) (lf 1107967979624792086) (lf 18143619751945)) (node (lf 135802102669463) (lf 7822284264148849655836) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 936833943771676680) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8707502788712033533960) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000375941) (lf 1148555360443678910) (lf 5534689831825006821388) (lf 10000375941)) (node (lf 1368227) (lf 1008913530592428078) (lf 8560081973902582349860) (lf 1368227)) (node (lf 16980091053) (lf 100067101294636) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608356753915930) (lf 738675561106538518) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1171471) (lf 3375405) (lf 792711602964267022) (lf 1171471)) (node (lf 59926403964965) (lf 13690830915) (lf 1062946276331159600) (lf 59926403964965)) (node (lf 12027736542807803314182) (lf 9298059832039456702516) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709958095056) (lf 936839992360697894) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117110136316053) (lf 3391835) (lf 7305649324896429572116) (lf 117110136316053)) (node (lf 105564995961004) (lf 7896107267041817853976) (lf 1098992666073038928) (lf 105564995961004)) (node (lf 100344827939107644646129676) (lf 123158724870216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1071965573368102982) (lf 1908841) (lf 1908841))) (node (node (lf 101715094446217) (lf 819740898585133084) (lf 882796790993436704) (lf 101715094446217)) (node (lf 3825655833) (lf 9298113862040845713436) (lf 3825655833) (lf 3825655833)) (node (lf 102762974708232082422267924) (lf 666609718919331852) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 792708304429383688) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 936825693675978764) (lf 4764917767)) (node (lf 125906229502117) (lf 1135006073083625524) (lf 9076689887159191650340) (lf 125906229502117)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 91269867290656) (lf 1810525) (lf 1810525))) (node (node (lf 5435940873) (lf 3408183) (lf 9076536752677232869390) (lf 5435940873)) (node (lf 97318390243469) (lf 15033720928) (lf 8560181064089500958776) (lf 97318390243469)) (node (lf 44535120453641) (lf 105565330604086) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 96767425839152) (lf 1990891) (lf 1990891))) (node (node (lf 84023517438318590189256710) (lf 3195245) (lf 9076680871163843870740) (lf 84023517438318590189256710)) (node (lf 64325255864357) (lf 6346391615862070296604) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 9371954912317672259668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 138004547862616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85835946946058649289785356) (lf 1144003926019784732) (lf 1107982273275625504) (lf 85835946946058649289785356)) (node (lf 864792845495992472) (lf 7379508364282998194206) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106488855) (lf 1044920335097200652) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 9002749773083725561864) (lf 135805189939383) (lf 135805189939383))))) (node (node (node (node (lf 1138821) (lf 7852597337) (lf 7305793433487435923464) (lf 1138821)) (node (lf 855771350710796430) (lf 1134996726899245086) (lf 1071965570347876384) (lf 855771350710796430)) (node (lf 1564827) (lf 7896125284738862252062) (lf 1564827) (lf 1564827)) (node (lf 5973401685) (lf 936833944174329870) (lf 5973401685) (lf 5973401685))) (node (node (lf 13490135177) (lf 3375385) (lf 7305793435686459179020) (lf 13490135177)) (node (lf 15637815463) (lf 918839882200670272) (lf 1107976775717814310) (lf 15637815463)) (node (lf 106115624272048) (lf 7822320302841473335342) (lf 106115624272048) (lf 106115624272048)) (node (lf 16980353181) (lf 129752774836256) (lf 16980353181) (lf 16980353181))) (node (node (lf 1543675923) (lf 3162439) (lf 9076680867865308987406) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 85772107743256) (lf 9002902928456405270596) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 9371846814931498893376) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1130534360702631992) (lf 15638241445) (lf 15638241445))) (node (node (lf 7896026205551489900678) (lf 3383707) (lf 9076590800270807924758) (lf 7896026205551489900678)) (node (lf 31339772796967) (lf 95667980976156) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071978771065127054) (lf 738675560167014408) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943791) (lf 6493884492663606050824) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409359877) (lf 2072701) (lf 9076734907762302648328) (lf 1409359877)) (node (lf 35736342732825) (lf 11543273516) (lf 1099008059235991584) (lf 35736342732825)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 1130504671472320532) (lf 5973286937) (lf 5973286937))) (node (node (lf 112710479093899) (lf 3178789) (lf 9076861010750892507148) (lf 112710479093899)) (node (lf 1044931881714614408) (lf 954873077803057219) (lf 9002893910262034235440) (lf 1044931881714614408)) (node (lf 117111747322053) (lf 8264961099116549947444) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 90170356072484) (lf 2089183) (lf 2089183))) (node (node (lf 83418980840616371656237074) (lf 3424597) (lf 738671705165398036) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 7379508360984463310872) (lf 9076734941847163109446) (lf 8781505959783715618958)) (node (lf 1925323) (lf 9372081002112122585152) (lf 1925323) (lf 1925323)) (node (lf 6912794663) (lf 1071964473856475204) (lf 6912794663) (lf 6912794663))) (node (node (lf 48929945329673) (lf 1134996726496591896) (lf 792723697592205344) (lf 48929945329673)) (node (lf 135801968320663) (lf 9371810766343270563868) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916691) (lf 1044920334828765192) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 666607513789169672) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221666949) (lf 1040509) (lf 7674512144379207122956) (lf 13221666949)) (node (lf 29140078338053) (lf 1135002771931029550) (lf 7231952429390097743908) (lf 29140078338053)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 2056413) (lf 1130504671606538262) (lf 2056413) (lf 2056413))) (node (node (lf 96217938911371) (lf 3408175) (lf 936826793187606542) (lf 96217938911371)) (node (lf 59927477723173) (lf 963886874261880899) (lf 9076843016143592292400) (lf 59927477723173)) (node (lf 13490512007) (lf 112162266251316) (lf 13490512007) (lf 13490512007)) (node (lf 15101296848) (lf 1062940781927301158) (lf 15101296848) (lf 15101296848))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 7674638249566820237332) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 9371846792941266337816) (lf 1071984262045827160) (lf 12282405043)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 114359611883600) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 101165338640520) (lf 900805692213452828) (lf 1071947978161569824) (lf 101165338640520)) (node (lf 4362543129) (lf 9298167905236374257692) (lf 4362543129) (lf 4362543129)) (node (lf 134704470319253) (lf 747682759690207244) (lf 134704470319253) (lf 134704470319253)) (node (lf 1103514964915290292) (lf 936823494652723208) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 1098955282677235724) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 864791194952532022) (lf 1062939679261392932) (lf 10846928735012479320070)) (node (lf 17114325167) (lf 139649520484396) (lf 17114325167) (lf 17114325167)) (node (lf 6510321693) (lf 96765278027808) (lf 6510321693) (lf 6510321693))) (node (node (lf 2214699017) (lf 3359035) (lf 7674638246268285353998) (lf 2214699017)) (node (lf 130304812884133) (lf 1135030259721961539) (lf 936849883469054008) (lf 130304812884133)) (node (lf 48933703852101) (lf 109963377180726) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 1062946279485440048) (lf 1990819) (lf 1990819))) (node (node (lf 87421443301523) (lf 3244399) (lf 1044916484390453268) (lf 87421443301523)) (node (lf 93091568025198314593222676) (lf 7822131141761518780444) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027415695) (lf 123159664394326) (lf 14027415695) (lf 14027415695)) (node (lf 139104127639725) (lf 138005219033176) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 85837127663780156267462668) (lf 783715955963707422) (lf 101160975794208) (lf 85837127663780156267462668)) (node (lf 499739) (lf 9297969747952281223198) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 1098963530625744908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 747672310840082440) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138823) (lf 860217) (lf 8707745983091911983112) (lf 1138823)) (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 1044949469739221024) (lf 8191210140077751713934)) (node (lf 2056371) (lf 116558836432926) (lf 2056371) (lf 2056371)) (node (lf 5973401673) (lf 1130531059349127182) (lf 5973401673) (lf 5973401673))) (node (node (lf 11476770955) (lf 3375389) (lf 7674737324360576057356) (lf 11476770955)) (node (lf 12416589989) (lf 954870336271843392) (lf 7305739412282139934768) (lf 12416589989)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 8523620447) (lf 138005084799008) (lf 8523620447) (lf 8523620447))) (node (node (lf 14161191059) (lf 3293511) (lf 9076689875064563744782) (lf 14161191059)) (node (lf 91277957943850287122137102) (lf 8264852997332330070040) (lf 1044942872669519940) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 8265096213702441074752) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1130512371275055172) (lf 16443547845) (lf 16443547845))) (node (node (lf 13745439023113) (lf 734173610880778264) (lf 7305793441184017317910) (lf 13745439023113)) (node (lf 30239992635415) (lf 8264952078723155656732) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510223437) (lf 792718755695558664) (lf 6510223437) (lf 6510223437)) (node (lf 17114718383) (lf 8707493781512778776584) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 4630618117) (lf 1139548161054703804) (lf 1098953083654438920) (lf 4630618117)) (node (lf 53330676293661) (lf 1135014320024813612) (lf 6789149506826970382372) (lf 53330676293661)) (node (lf 12953559221) (lf 7379508371979579588652) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1130512368053829652) (lf 761931) (lf 761931))) (node (node (lf 112711552835717) (lf 3309861) (lf 675618011578810382) (lf 112711552835717)) (node (lf 1400875) (lf 13423370312) (lf 8560181059691454447664) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338129) (lf 1098968479434702884) (lf 6510338129) (lf 6510338129))) (node (node (lf 117108257235091) (lf 3359063) (lf 81369766297620) (lf 117108257235091)) (node (lf 3288719405) (lf 8264961083723387158552) (lf 1098987168514900038) (lf 3288719405)) (node (lf 59928820162629) (lf 9371864833728054919240) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 1130517868967493702) (lf 15638257831) (lf 15638257831))) (node (node (lf 48932092911641) (lf 1144021517937393688) (lf 936838887815544864) (lf 48932092911641)) (node (lf 9076626847213796245654) (lf 7896125283639350624284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1071941932593037320) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 9002677715489687502856) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1006706695) (lf 1040449) (lf 7305586270103599759372) (lf 1006706695)) (node (lf 10773348923200854310916) (lf 864790088998453300) (lf 8560118002699601379364) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 9298059827641410191404) (lf 8523341879) (lf 8523341879)) (node (lf 2056415) (lf 137998776336406) (lf 2056415) (lf 2056415))) (node (node (lf 11745353871) (lf 3244337) (lf 1107963581577822222) (lf 11745353871)) (node (lf 90673421184014633310388236) (lf 14228676692) (lf 7305793459875714990136) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 117659824472116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 7305739396888977145876) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 8265096191712208519192) (lf 1108015258624950360) (lf 16308953267)) (node (lf 114912724033677) (lf 117661435084876) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 253979) (lf 954848888547205148) (lf 882802288551657504) (lf 253979)) (node (lf 101717107974297) (lf 9372080982320913285148) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653364932) (lf 1130504670935449612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800631) (lf 1071931485487104008) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 13355835527) (lf 3260681) (lf 9002749775282748817420) (lf 13355835527)) (node (lf 12282355879) (lf 954863182198366262) (lf 8707655927592038826022) (lf 12282355879)) (node (lf 4362592313) (lf 7084369475098456277038) (lf 4362592313) (lf 4362592313)) (node (lf 8389369933) (lf 107756703186971) (lf 8389369933) (lf 8389369933))) (node (node (lf 5436088333) (lf 3506491) (lf 9076590795872761413646) (lf 5436088333)) (node (lf 8707655931444491223180) (lf 16913031292) (lf 1062950674377670712) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 112162400469046) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 1107982273275625499) (lf 7852597349) (lf 7852597349))) (node (node (lf 118208171548823) (lf 3482023) (lf 828744798566613014) (lf 118208171548823)) (node (lf 103916265447573) (lf 9297870667660967264284) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040845521) (lf 139653010145376) (lf 16040845521) (lf 16040845521)) (node (lf 130307497500845) (lf 1130537662458789992) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 990895282651873428) (lf 819741998096760862) (lf 1107986671322202144) (lf 990895282651873428)) (node (lf 1007679) (lf 7527136360068471586846) (lf 1007679) (lf 1007679)) (node (lf 118211661586583) (lf 1130485979371716622) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 7674638242969750470664) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1204363) (lf 1024123) (lf 891787498916200456) (lf 1204363)) (node (lf 53328528793629) (lf 819749701120606252) (lf 1107999865461932064) (lf 53328528793629)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288981) (lf 1130537656418992142) (lf 6510288981) (lf 6510288981))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 936825694213242892) (lf 7453250302387237781643)) (node (lf 15637880997) (lf 1008913531800387648) (lf 8707691961886615994416) (lf 15637880997)) (node (lf 1663171) (lf 9371909855430677545006) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 138005219033120) (lf 8523603999) (lf 8523603999))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 1098956382189322254) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 7822194189957278826520) (lf 1107993268392230980) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 117660629778496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 107758045659163) (lf 7449944167) (lf 7449944167))) (node (node (lf 48930482233367) (lf 819744752580083736) (lf 8560181045397803286550) (lf 48930482233367)) (node (lf 101717107957911) (lf 8264961085922410414108) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206733) (lf 882790748243132424) (lf 15101206733) (lf 15101206733)) (node (lf 16577896691) (lf 6124958618387998687240) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9463472261) (lf 2089087) (lf 639588115048153100) (lf 9463472261)) (node (lf 6510092321) (lf 819750800632234030) (lf 7231916400593078714404) (lf 6510092321)) (node (lf 12685058221) (lf 98967589650476) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 1130531059751780372) (lf 1007711) (lf 1007711))) (node (node (lf 918828891447050372) (lf 3227943) (lf 675618015336906766) (lf 918828891447050372)) (node (lf 15772000427) (lf 954875276826345539) (lf 936845485422542896) (lf 15772000427)) (node (lf 56630687899719) (lf 9371810779537410097204) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332287299617) (lf 882796796832153638) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 99516339658901) (lf 3490135) (lf 1107966880112705556) (lf 99516339658901)) (node (lf 11879702701) (lf 8265006119719660945432) (lf 9003074066341757288518) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 8265105225299742343240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 84628054252200188107194376) (lf 878296495806578716) (lf 1098968476816801824) (lf 84628054252200188107194376)) (node (lf 31339772813337) (lf 9371864809538799108124) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135043605) (lf 1107970729612066824) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 675614716802023432) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1543626759) (lf 8389402689) (lf 738667307118886924) (lf 1543626759)) (node (lf 15369347237) (lf 1008905279020490804) (lf 882795692824231972) (lf 15369347237)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 1130534358420930582) (lf 1728667) (lf 1728667))) (node (node (lf 3288457229) (lf 3424565) (lf 7305649321597894688782) (lf 3288457229)) (node (lf 130304007577771) (lf 1144030862041055299) (lf 8707746009480191049784) (lf 130304007577771)) (node (lf 57729259987013) (lf 139650057355316) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 891809493645049904) (lf 1925351) (lf 1925351))) (node (node (lf 30238650343447) (lf 3211625) (lf 7305793440084505690132) (lf 30238650343447)) (node (lf 31339638579221) (lf 9298167903037351002136) (lf 9003083094431732973676) (lf 31339638579221)) (node (lf 121509793800333) (lf 139651667968076) (lf 121509793800333) (lf 121509793800333)) (node (lf 15772246187) (lf 127553751547992) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269907) (lf 10469531676) (lf 1044931877552914464) (lf 1269907)) (node (lf 12953526453) (lf 94568603549726) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 6789140484234552836104) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1122313) (lf 3375377) (lf 8707655913298387664908) (lf 1122313)) (node (lf 100617059360903) (lf 12214362166) (lf 8707691956389057855526) (lf 100617059360903)) (node (lf 4362543137) (lf 100067235512366) (lf 4362543137) (lf 4362543137)) (node (lf 15101305037) (lf 138001997414432) (lf 15101305037) (lf 15101305037))) (node (node (lf 5436219401) (lf 3408193) (lf 8560117990604973473806) (lf 5436219401)) (node (lf 1433647) (lf 1144052854756982908) (lf 9076843020541638803512) (lf 1433647)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1130511270958104632) (lf 7315693637) (lf 7315693637))) (node (node (lf 118208171532435) (lf 3449251) (lf 1044917583901622294) (lf 118208171532435)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 13624729743) (lf 129752774959212) (lf 13624729743) (lf 13624729743)) (node (lf 1067481769849749676) (lf 1130537662727225452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 18144022421519) (lf 918821190502998046) (lf 1044942872669356064) (lf 18144022421519)) (node (lf 94905178124558540946620442) (lf 9298023791147809767454) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108007568553951430) (lf 747682759824424974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974937) (lf 9002803816279254106120) (lf 974937) (lf 974937)))))) (node (node (node (node (node (lf 155659) (lf 958569) (lf 8707691939896383438856) (lf 155659)) (node (lf 86441664369572064459407374) (lf 10940039198) (lf 108857557303328) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 109961766567966) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 1130511268139532302) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13490004103) (lf 3277077) (lf 828739303156154380) (lf 13490004103)) (node (lf 15637733541) (lf 1144014369366499382) (lf 891803991590617126) (lf 15637733541)) (node (lf 869299194305118384) (lf 8265006131814288850990) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14832803997) (lf 16845045792) (lf 14832803997) (lf 14832803997))) (node (node (lf 10035389090458612383756) (lf 3227973) (lf 882783598196326414) (lf 10035389090458612383756)) (node (lf 34637770711055) (lf 7379400274593406222360) (lf 891820484265033796) (lf 34637770711055)) (node (lf 128106595147973) (lf 7896107289032050409536) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1130531062167699512) (lf 15906709733) (lf 15906709733))) (node (node (lf 7895918115861830975622) (lf 3506557) (lf 7305703369191469744150) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 94568469331996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999913480043151502) (lf 1130484879457419272) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1648378493627318318) (lf 5460866824533992112136) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 7158066364012550996100) (lf 2089211) (lf 936823495189987336) (lf 7158066364012550996100)) (node (lf 6509830175) (lf 918841537910636588) (lf 135247849783328) (lf 6509830175)) (node (lf 8389140541) (lf 9372080983420424912926) (lf 8389140541) (lf 8389140541)) (node (lf 6510288969) (lf 747682760227078164) (lf 6510288969) (lf 6510288969))) (node (node (lf 42334217805837) (lf 3473695) (lf 1107962482066653196) (lf 42334217805837)) (node (lf 15637880969) (lf 1135012667535679552) (lf 882802289893998640) (lf 15637880969)) (node (lf 97926681079912863791333380) (lf 139649654702126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 882795697320525860) (lf 1827031) (lf 1827031))) (node (node (lf 46732801155093) (lf 3244369) (lf 9076861011850404134926) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 95667712540696) (lf 9003083072441500418116) (lf 8781505959783715651750)) (node (lf 1679563) (lf 9371954901322555981888) (lf 1679563) (lf 1679563)) (node (lf 7449927719) (lf 1130531062973005892) (lf 7449927719) (lf 7449927719))) (node (node (lf 31338296188949) (lf 963853888912908312) (lf 9076843001849941131286) (lf 31338296188949)) (node (lf 135801968418983) (lf 8265006121918684200988) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167571) (lf 74772696489992) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 8781289765007005958152) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11074117765) (lf 1148555360443547838) (lf 666609712812425228) (lf 11074117765)) (node (lf 1400995) (lf 11678277678) (lf 8781442902787499622436) (lf 1400995)) (node (lf 16980091037) (lf 7527136367765052981292) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 1130494776001740822) (lf 1827037) (lf 1827037))) (node (node (lf 3154239499) (lf 3391789) (lf 828740400520101902) (lf 3154239499)) (node (lf 26941055082509) (lf 13691805772) (lf 1071953475720118320) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 9371846808334429126708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101313244) (lf 1130517866820010022) (lf 15101313244) (lf 15101313244))) (node (node (lf 99516339626117) (lf 3440987) (lf 738671708655091732) (lf 99516339626117)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1107999865461997648) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 138551887888456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 1130534361642156102) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122707067016) (lf 864780749122306076) (lf 891803990382395424) (lf 84122707067016)) (node (lf 35737953542169) (lf 117658213859356) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726248130400518164) (lf 1130484879725854732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513980628) (lf 828737101985218568) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 76971719786508) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 1135006070465912884) (lf 936838888352776228) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 9298167914032467279916) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 137999849668640) (lf 6510321749) (lf 6510321749))) (node (node (lf 3288604687) (lf 3424567) (lf 6494001589552452780046) (lf 3288604687)) (node (lf 130304007577765) (lf 15033172035) (lf 8707755016679445807160) (lf 130304007577765)) (node (lf 57730333745223) (lf 9298023804341949300790) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 138000521166896) (lf 1925315) (lf 1925315))) (node (node (lf 84023517546404981246148614) (lf 3244397) (lf 891794095985967124) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 6641539521041959993372) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 138552693194836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590572) (lf 138004682096728) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 85837127537679366701088780) (lf 1144000075715338268) (lf 882806686598234144) (lf 85837127537679366701088780)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 65426915254295) (lf 1130531059214909452) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050111280365782) (lf 6494001586253917896712) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 1204357) (lf 7852597305) (lf 7674728314962298044424) (lf 1204357)) (node (lf 999886538786652302) (lf 1134993975838007326) (lf 1098987168514752544) (lf 999886538786652302)) (node (lf 2056383) (lf 8265060166213724373022) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 85221681332238) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 900803497552822404) (lf 3408153) (lf 882782498684698636) (lf 900803497552822404)) (node (lf 12416508041) (lf 918841539252813888) (lf 9003074048749571244070) (lf 12416508041)) (node (lf 106115490054320) (lf 109962840309806) (lf 106115490054320) (lf 106115490054320)) (node (lf 9298167940976408625308) (lf 130852286480416) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 82814444134824463330082835) (lf 3211591) (lf 891790797451083790) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169894) (lf 9297861658262689251352) (lf 9076689904751377694788) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 7822338327135587500096) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551422750854) (lf 3506559) (lf 7305739397988488773654) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 7379508363183486566428) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978770662473870) (lf 1130493675550572552) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 6789032397843495747592) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 2483101701) (lf 8389566573) (lf 1044909887320686600) (lf 2483101701)) (node (lf 53328528777241) (lf 13087637548) (lf 1108015258624950304) (lf 53328528777241)) (node (lf 4094009373) (lf 7822203208151649861676) (lf 4094009373) (lf 4094009373)) (node (lf 103971162662587912732344344) (lf 882790749048438804) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 112711552835723) (lf 3195173) (lf 9003083041655174840332) (lf 112711552835723)) (node (lf 1044936279761125512) (lf 963880284506996808) (lf 9076680886557006659632) (lf 1044936279761125512)) (node (lf 117111478853765) (lf 100067638165556) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826975) (lf 1044925283906158628) (lf 1826975) (lf 1826975))) (node (node (lf 83418980840616371656237060) (lf 3473749) (lf 792714901499150356) (lf 83418980840616371656237060)) (node (lf 8781505959233624260750) (lf 98966247473176) (lf 1044943972181147718) (lf 8781505959233624260750)) (node (lf 1663115) (lf 7822338331533634011208) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463))) (node (node (lf 48932092846101) (lf 1134990677303123992) (lf 828752495148040224) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 7527172387765978988572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 6789068426640514777096) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 13221798021) (lf 8523849825) (lf 666609716570521612) (lf 13221798021)) (node (lf 55528894341157) (lf 1144009973803499566) (lf 7305739405685070168100) (lf 55528894341157)) (node (lf 4362592287) (lf 7822320301741961707564) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 1130511268676403222) (lf 1810587) (lf 1810587))) (node (node (lf 10671480971) (lf 3457327) (lf 78071231414286) (lf 10671480971)) (node (lf 59926403915789) (lf 1008922875703066708) (lf 9003074054247129382960) (lf 59926403915789)) (node (lf 127008023060679) (lf 116560312827956) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 1130533259983028262) (lf 876645) (lf 876645))) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 792714904183635988) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 8265060162915189489688) (lf 1099005860212703320) (lf 12148170899)) (node (lf 130305886871693) (lf 116561923440716) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 138002668650576) (lf 1925227) (lf 1925227))) (node (node (lf 101165338624136) (lf 918820090991370268) (lf 1098969576328445984) (lf 101165338624136)) (node (lf 11511056563710617616408) (lf 9371954881531346681884) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134705007206597) (lf 1130494775330652172) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041811574325428) (lf 74772696530952) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 1107962482066194444) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 864791188510081078) (lf 1107975676206186532) (lf 10847144912193109418018)) (node (lf 17114325151) (lf 7822230230848925761582) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 101165472088096) (lf 6241820749) (lf 6241820749))) (node (node (lf 3288440841) (lf 3391803) (lf 792711605648752654) (lf 3288440841)) (node (lf 130303739076749) (lf 1144037459110920259) (lf 8707800052675719594040) (lf 130303739076749)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1071953478740197424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118207768879251) (lf 3285391) (lf 1098959680724205588) (lf 118207768879251)) (node (lf 101716973740181) (lf 7895918118056491204636) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966988999) (lf 138552827412566) (lf 14966988999) (lf 14966988999)) (node (lf 130307900154029) (lf 1062977065811017832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 121506572181645) (lf 810737553727979550) (lf 1044936275599491104) (lf 121506572181645)) (node (lf 1007677) (lf 9371756724247253647390) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 1107970729880502284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144050110474928310) (lf 6789194527430081380360) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1204359) (lf 729145) (lf 9002893888271801679880) (lf 1204359)) (node (lf 18144022470681) (lf 878297596391964716) (lf 1062963868517138464) (lf 18144022470681)) (node (lf 1400987) (lf 9298113863140357341214) (lf 1400987) (lf 1400987)) (node (lf 48934106505241) (lf 1062934733740933134) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 13624254603) (lf 3391773) (lf 891789697939456012) (lf 13624254603)) (node (lf 11879620745) (lf 963875879145463872) (lf 7674674293757002055728) (lf 11879620745)) (node (lf 680003) (lf 116559910174766) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 135247849324571) (lf 6510338079) (lf 6510338079))) (node (node (lf 12013723795) (lf 3342663) (lf 936826793724870670) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 86871619387416) (lf 1062957271447437380) (lf 91277957943849737030778894)) (node (lf 128107132035209) (lf 116561118134336) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 936856480001851419) (lf 16443547813) (lf 16443547813))) (node (node (lf 48929945346069) (lf 774708756306296856) (lf 882787996242837526) (lf 48929945346069)) (node (lf 65424633159703) (lf 98966515908636) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 1130500272620437512) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 9076428662987640897544) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 2483200005) (lf 1139548161054572732) (lf 1107960283043397640) (lf 2483200005)) (node (lf 4362346521) (lf 1144008874291871788) (lf 7231871364596804927524) (lf 4362346521)) (node (lf 12953559213) (lf 7527082324569524437036) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 936833944576983060) (lf 1007709) (lf 1007709))) (node (node (lf 112711552966797) (lf 3326245) (lf 6051207674188580175886) (lf 112711552966797)) (node (lf 3154485291) (lf 1135017065582231619) (lf 8707755012281399296048) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 8265006135112823734324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338081) (lf 792724804284579878) (lf 6510338081) (lf 6510338081))) (node (node (lf 99516339626131) (lf 3408215) (lf 1044916484389994516) (lf 99516339626131)) (node (lf 4362477615) (lf 100065759117336) (lf 1107994367903858758) (lf 4362477615)) (node (lf 44535388872717) (lf 116561655005256) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577847527) (lf 108857557303323) (lf 16577847527) (lf 16577847527))) (node (node (lf 48932092846089) (lf 734173611149213724) (lf 90165859352608) (lf 48932092846089)) (node (lf 9076653869361651826838) (lf 8265060165114212745244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1130534357481406472) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 675614713043927048) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1543577607) (lf 8523620417) (lf 675616915825278988) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 954862087988478004) (lf 8707691955289546227748) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 9371846803936382615596) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 1130531059885998102) (lf 1826971) (lf 1826971))) (node (node (lf 783713206178758790) (lf 3326257) (lf 6125057700878335901710) (lf 783713206178758790)) (node (lf 90673421238059478307651596) (lf 1135023665269669972) (lf 7674728341350577111096) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 123157382692916) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 828759098861748272) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957885309060) (lf 3309923) (lf 828743701202665492) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 116558433779736) (lf 1108019656671527000) (lf 8929043885775664726162)) (node (lf 130306960662733) (lf 123158993305676) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 1071971070926241872) (lf 15906726059) (lf 15906726059))) (node (node (lf 221203) (lf 1008895937198424092) (lf 891809487940616224) (lf 221203)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 882790748511567884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1098953083653980168) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11208417415) (lf 3293449) (lf 6789194529629104635916) (lf 11208417415)) (node (lf 15503581351) (lf 963877534855512118) (lf 9002803832771928522790) (lf 15503581351)) (node (lf 4362575929) (lf 7379517380278345973806) (lf 4362575929) (lf 4362575929)) (node (lf 6241755165) (lf 107762541953056) (lf 6241755165) (lf 6241755165))) (node (node (lf 5436219405) (lf 3522875) (lf 7231952417295469838350) (lf 5436219405)) (node (lf 8707709976289488486540) (lf 17046986878) (lf 1098979471933505592) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 1107982275759226928) (lf 7047258181) (lf 7047258181))) (node (node (lf 118207768879239) (lf 3539315) (lf 891795194289324054) (lf 118207768879239)) (node (lf 101716973625493) (lf 9371657643955939688476) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966988943) (lf 9372081019704308629600) (lf 14966988943) (lf 14966988943)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 990895282651873420) (lf 864780749256523806) (lf 891820483057057824) (lf 990895282651873420)) (node (lf 417835) (lf 7822284265248361283614) (lf 417835) (lf 417835)) (node (lf 135804116164759) (lf 85221680873486) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913369) (lf 792708307113869320) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1335435) (lf 1040507) (lf 8560181037701221892104) (lf 1335435)) (node (lf 2214846489) (lf 878307491996762156) (lf 127550328864800) (lf 2214846489)) (node (lf 1548349) (lf 9298167906335885885470) (lf 1548349) (lf 1548349)) (node (lf 53332287332377) (lf 1130538755930636302) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1155085) (lf 3522845) (lf 8707800028486463782924) (lf 1155085)) (node (lf 15637717129) (lf 12886237248) (lf 9002839867066505691184) (lf 15637717129)) (node (lf 1728707) (lf 123156980039726) (lf 1728707) (lf 1728707)) (node (lf 15101321431) (lf 747687708499165220) (lf 15101321431) (lf 15101321431))) (node (node (lf 1220629) (lf 3391821) (lf 1107963581578280974) (lf 1220629)) (node (lf 131403519221903) (lf 8264916047727113371672) (lf 8707908145663846449220) (lf 131403519221903)) (node (lf 1044945627757707400) (lf 9298122889031309770816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274567) (lf 107762542116932) (lf 7047274567) (lf 7047274567))) (node (node (lf 31337759301641) (lf 864780748853870616) (lf 9076689879462610255894) (lf 31337759301641)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 1130511267736879112) (lf 15101206729) (lf 15101206729)) (node (lf 16443662547) (lf 6493893499862860808200) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10000343173) (lf 8523800687) (lf 6051171644292049518604) (lf 10000343173)) (node (lf 303139) (lf 864786790463569966) (lf 7305703376888051138596) (lf 303139)) (node (lf 12685058205) (lf 9371756731943835041836) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 1062934734143586324) (lf 778267) (lf 778267))) (node (node (lf 918828892453707914) (lf 3260711) (lf 9076473702282449567758) (lf 918828892453707914)) (node (lf 15772016811) (lf 1008918473160097859) (lf 8560226095687728234544) (lf 15772016811)) (node (lf 47833655336967) (lf 7527172400960118521908) (lf 47833655336967) (lf 47833655336967)) (node (lf 6510223393) (lf 1130511269750145062) (lf 6510223393) (lf 6510223393))) (node (node (lf 117108525703317) (lf 3539287) (lf 6125057704176870785044) (lf 117108525703317)) (node (lf 106114751783085) (lf 105563317338136) (lf 9076861042636729712710) (lf 106114751783085)) (node (lf 100344237589254090412032012) (lf 117661166649416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122774184073) (lf 783715955829489692) (lf 1107975676205760544) (lf 84122774184073)) (node (lf 3825655861) (lf 7896161312436369653788) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 1130538755527983112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 9076473698983914684424) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2617368583) (lf 794689) (lf 792710503452639244) (lf 2617368583)) (node (lf 12148056197) (lf 12080930868) (lf 8560172045895129923620) (lf 12148056197)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 1130537656955863062) (lf 2056395) (lf 2056395))) (node (node (lf 5435940877) (lf 3506485) (lf 738668410120208398) (lf 5435940877)) (node (lf 95119232770189) (lf 14362001475) (lf 9002893914660080746552) (lf 95119232770189)) (node (lf 40136939708425) (lf 9372080995515052818484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 1130512369932877872) (lf 1990887) (lf 1990887))) (node (node (lf 47830836387863) (lf 3228009) (lf 882786896731209748) (lf 47830836387863)) (node (lf 29140480991253) (lf 9371954879332323426328) (lf 9076870070726705397868) (lf 29140480991253)) (node (lf 130305886822541) (lf 9372081008709192351820) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 127551604064344) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269899) (lf 13087506460) (lf 1062946276330831904) (lf 1269899)) (node (lf 106115288703129) (lf 8264925058224903012382) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269653250196) (lf 936833944040112140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323415) (lf 7231862342004387381256) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1677795335) (lf 3408145) (lf 9002803818478277361676) (lf 1677795335)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 9076626837863919976486) (lf 8486322024707295297670)) (node (lf 4362477601) (lf 9297978763947629002798) (lf 4362477601) (lf 4362477601)) (node (lf 16980386013) (lf 114359611818016) (lf 16980386013) (lf 16980386013))) (node (node (lf 5436219425) (lf 3506497) (lf 8707691943194918322190) (lf 5436219425)) (node (lf 26941189316623) (lf 1144052852273938499) (lf 9003074058645175894072) (lf 26941189316623)) (node (lf 57730333745161) (lf 9371954895824997842998) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 1130512370469748792) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615985488007) (lf 3187075) (lf 1107967979624333334) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 7379472334386467536924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040681615) (lf 698134917183275016) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413930401964) (lf 1108015261108060268) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86440483642843358226989070) (lf 918841536971112478) (lf 1062957271447273504) (lf 86440483642843358226989070)) (node (lf 1564861) (lf 9371810767442782191646) (lf 1564861) (lf 1564861)) (node (lf 999917328870719638) (lf 1130494775464869902) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974905) (lf 9076590792574226530312) (lf 974905) (lf 974905)))))))
set_option maxRecDepth 524288 in
private def p36739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fae3f586df0fdd524e230848aa743076c9d08662a92352445ad8227162d524610f82391839523e122827f8e7e09faa10d42104562c3410c8b16a91b191c3258584a917126433d867d09712c56a0d8b14a913100c20586cd8686122a365c6cd0c8e1b2a47bc3fd120223da473c97d11cd2c56a448b0b04322c52a44c21f04562dc2a43c68726c95216a429487047a089c5885487a90a2c541128b3ca90b087c11c823717f10aee17982fb057602ea9f5c46b27d507de0ec81f6a90708f411c823316095206a408237044a08c45805481a9022c1410c8b10a903087c1158b68a8ff024c05d547d83be076405d45ab8b561ea2950c57f0cc54a6e950929aa8f7091c15d8026a8f34dc41f1814ca8ef0e44139486190c251d648684c4a8e7006437754718e5a131624984c4a6074c0c407880d25f14c0e981881926ad51be2498067098d51b61a6841ca8d71fe43fb92f2a8d301340a75467848a1cec377546580d250d27cbc0f701fa3e5a457c8af28c7260443948d592f22352a30c74704e2517e9be895a91a725fc469545d921a25fc438545b85720c92496c97d125951665e182191829515e3ca80d70b0d515602184b6a8a71bbc41487a30cc551465e58219183925ee1e683c519c9219e433897a894f124425344c189261302a27c8ad289b25fc486544b8c9e19842b15449847e0952a23c23104562cfaa22c06b011d510e07680fb01f241e2a20c06900de161aa1fc72f0e991e7e414879ea87b124437b84ef094d50ee2938562a8731a84362479f8f3e198aa1bc3630df200dc12b54358572026406b54338f8620daa18c111029d030e358846f109102fe05f800d018550be2ca8227020d4e0e2339382a85b1a0c2568562a857209c35487e3108d50a60ea845302ba080a41cc7bf0f721bba108c1db042118d641384630d46211c39b843b0cfe20e43a981568a8f1a8ca1345418a8218d42a35427904e118c42454258bde508e49c88a4a8432c3410f8b72a83f21346ba541d979608ac5ad541b847208cc1138b00a833348c428cd7510a235caa0bc6891071123e296882b0d5a1e24424840b0ebd055e412883710721e7438786ee82a305440078156891b123c1ff848ca82b013425953b9867e4ee2448c97d11214a6e961929b100a4b32950d2a12532200c96552a190322004950541388da212aa06c70b096142d602b805900b6015402980ed01de42d4865917723ae471c18e828d2412503439f921110060a248f4540d851a4824122828904fe47a41d6880324214fb637c8254a16b03b4078805700aa4fb48bc857321694fb607780ed01e2016402a805327da476486691c9063a0a349f38289242a0eb48f5880324394fb607780ed01e2016402d805527da50341448573051a43448678819218d504623488448b9f17242e78662a81f1e741d287eca4ff126c285873309a949ee93d880124fd4a3640c88032519448e1a683b0a2070b0c1a250fda1fa448c88f8819220543f687e9119100643ea87ec805100243f2425c827109550362b990c2a8171264121804f004d25ae2d486628beb25fc4b5456f8ad215bc2fa86629c37386c70c8662a81350144ae54078e32013c25a490992962422a02c981115d500e3ce87ec916f0444025837d02a5219643288b6813b077c04e5401814602945c3494192de25029ffc67d0a4e16742b153fd909e31aa9fdc25b004d22862b985710655050e0a188a0a7f31c4c3be53f7904e09fc39d873f10954fd6122827ea7e7045c0c253f1822206129f7c5a10d894db6340936c8293110c0fa4143931a253209cc1490272009a09ac1350286009a0fac68703e94fb68ec90c50ae6475a9f5c6af03b6035410953d983b24f629f4c8270d5a1e5442453e7848a1d0413f487b92f221ea9f2c43b09154f5e0ec93d6910f25bc443496792f2259a470c79d0f8d21b643688e0a7c719fc22093e1904a20e29efc98112094f764a68935931a24d29edc897129d231e4c188c6927b254c49e493990ce24e29e6c1d927994f6634593d7887207da9eac909129622d29e9c6890acd4dbe345936ea7a323744be8898a79b1a349e64845904e21129e7c905130225729e6c44703ed4f2e1a093b6a7930ae419353c78e621d329e2c7090f921b7c3a653c38da61fa29e0d3c1101a203c8f653c1a3de204490f53bfa3e6489440c9228a77b21ac4c353bb8e6e1fa29dcc43709094ede1f18484a76b104419753b3816607da9d8c247049210729d7c2b905ed4eb641284450eee20ea9d5c7f70fea487a9d4c44b270d21a64348881020d4e9e47e88979306225a9d2c3e523a54e8e12c843d05e14e8608c8210a73f0dac47e88db9306236a9cec49d093e198a9cdc34906d54e6630685a70b854e5e2d385eea72b0d349c9c2b9087a10729c8c1d30cf207a29c7c43f027a4d92437c86f126a17ba9c6c1f703e610fc0a9538b889a112c63b538986260fdc1cd538786920e6a9c2c3db03994e0e0ed817304214e0638a84b6a6ff22b49bec97f1171255643089550da1233e4ba88ce91972634465537b8222009a9bcc1db04254dde2d485d8a6eb23ec9b9c98d114122a64a988a8931726344c5537187ba10d4242536f83b202dc9b6c44303ed21ae435889ca6d7074c05081eb26d3041c9b3c897130621fa0fac1d9027e07d29b2c1d903e94d8e3af84170cc5) (ReplayFast.packedGroup 6 0x74c0f344a589221292255c491095524c61dd93a8840f0754103420383aa080a100c1d5040109b6120826c898f124c2634271848209c2137c24104dd210640f88408993124c264490189e65562455c9011155227e480889e9127240444948839202220a47cc9531261235e47c88d690f323e443c40099296002248ac94b1229248e4ba8922923725d448d488192ea220246ec97d11b923c64c188f090c7260c431491f9306247a479c98d11e5043e4c6810e91c72634471492792f2249a3cdc9770f351b464ac86d09287255c3684645928e191247ac9490c8923ce4a1864491e3251432243fd91ea0ff2477c8f107f9221647983fc90c723bc1fe410f910a043a004c863001124160ec8904a9e7019ca7943b789360edaa7ac4e929e916ae41485aa84ab1bfc12a547180ce51c2a0bc825282d505624c9414a773117c9dc540d893250329b6c1d926d904760ee811c8f5320a43d442c1848e0b02421c8271085211e41388469093209c42441f183b207c20f9c1d903e507e60ec81f884cf090c13344b3893212ca25cc49909711d7e415875e906f209441b4835904a20d2419c8251065135624d84d486af09241ab45b3893e16ca107c1db041d08560ed8214841b076c106483b904a20ea25ac499096912c624c84b0aa5b1ab4a96552b8e7a54aaa85c2472a1550ae234942a8187209c06153e780f64f9aa03c499280d4eb634493aca1af018403390d6aac3155425a555f8b5217f2aaec16d004d0bee297866285eb0bd420182faaab7192c2c5538189e64e02aacc0392701555e3a98778aaab191caa9c64b0b0d0dd63888374a72b11949ca489d913a0ff44a988f4aaa30d640a948c391f2230aaa7c6490bf955361c585e10315552e2938564a8c309041809460aa93517c3a355478e3e526aaa2c6590c0d550e3538600aa83149c2c247818d161e02495c98312554e0624886f72701499e9d384809fc33f849335535892654d2a9fc73f0746500aa9ec79f0cc604642d954b38ba252caa9dc241061609c2254c49109511bd637a874684e70904139455d84821c842ae550b8eae542aa76c441083949061209241061653b213fc077048a0eb413f55398e3e13127f0c8131fc154de01681ad010554d62f284c6a9b30904a6c55338e4253c2a98c6f70e3a1d1aa97c2e3083954b63ca94128bf3518c04145f38bf217ca2c0c5810cc554ae24d80790bf613524c0c7090e9925964c089648b1b149c33145898b12194c2c6496d92f225b2a8ac2cb0dfa14eca8a55298f0e549e46188f912e5549626b874caa471a8c36455218d5a4e72476c98d11da0ff2a72c73329c9547e231848aa9e30904a78551d8f3a1f9a934c5e524d1541e3839502898721e447c89170926130a934c4930e5a541c928c38f29e546d601f808e9fc346d47f09269054e4942a74c7ed0716177e03394e929e5176e2ed86490bbd54660339518a9d353a4461551b886e0bc225bc499096d541ea6f84c6920b1a1c0f948d3920a260403395069173234c45c497f88ba0ebc2008484911325fc44451b5a36a49a22aec38f04e50dd624c80490ab90dbe1ba836f0839546639494df28ed545e02d94eba9d6020aa3bc24128ed54563a88768aa271e9420e55118bc21faaa87c6e10dc6009aa68c493072e5344a7994dfa9be24528dad1b505464942a80c49b0e0e0124283855d8abe12d22a6c55d0a9a198aa72c70b2a0117ce2f98662921b5394486550d8e4a1e1a920c725098946d692080f92369542e18c82dd01320b02a84c05b098953d602d872887571e8420e43a7874e0eac20e5251a9ea4942a83c90f28e15416120805928ef1caca3b55038ea61df2a80c5070e9953fe2488031095153f6383874ca9af535c3bc54fb912e228aa7cc2bf0839518ea318904a9ef00c4a2a54f5902e499aa79c2410e5a09caa78c2ff04e153be24982410e5a09cc263838b0bc21fb2a76c91529be09c2a75c87929d323e448b94708e53124c39485e3098d51d6a3a897f12b61d1aa73c46f0d620842a72c97f10e2020aa71d3df121d53863f587ed0e6e151aa6fc94b118153763728796a9b70bac2af80bca9b30c0413854d78dca1f1aa2ac4910e0216dc254460589361424a2a46038c06194430254d58b521802a69c79d0e2a1bba9c0c5b90951244e24c938082cf015c0b380030105222e1cb888a82cb124c26381650712244aa68c7290bd2131aa67c08310ef252c43b43b78e7a01bc26a43b5876a10241db54cd807a1fbaa65c05d03fa0592a1bc23f286d222e120888aa993003c005818492df002c0c3488b8e42018c139438992de222a1c2c38908020e12a63c6a7099617f2a62c67b29871a7c36254c1827e1a1c2ec53e988da4fa2a5fc5110e161d32a5ec18d226206b48f6418d835606dc89a4189831a005c0c454bb8a4e161aa5cc11102991f3e33d86c48f971f3c36b87ca8f030074056938c8eff1e0436a877e930b2614464c975119152de3d887b51a3152d615b8312a967172c33154b1812602e2a57c79d0f9152b63ce87150f91084e20283ff0d4a084aa55c0cf004d52a60bd8117070e0f92a53cb3f044a2c5aa52c465075d528e3768026a94304440c3549f8da61b543cb4bb7814a2edaa4ec4610911526e430895a84ab08fc01982cf04a952660888152a92f024c06b54958d4e198a3f7c0930179)) (q (ReplayFast.packedGroup 6 0xa4cad941a3811a135cae1927103464cfc284850f264a4d6439095aa834709a4ae192710e5a068cabf82a712b64d640b2c6f90e8d04369aa91a92b7e42b4ae1927100d200f4adb92d1011e064440b9301051e0a9c1f181c525224d64917917100c61c8437c810d2b4e4cfc30184e70bca341c1128164ab4f572493d95a6ab9313e4ae3c573269157162f284e1098d570e14d829f2b655706382944927aa12a2adfd5b725a203cc91755bd854e4c02addc437090a102c17b55b983fa48baa2fc50928bd56de1509301054a20549ac55b592ee42b2599d40504ad068e0ac84bb0c0617949489301076a068c1c78b32ab6756949ac55a9ab5245c2ad8c6af042156be09e843f0d164d92ad6c13d087e15649b255ab80761be43a3895d27be501425394490a620b0ca6655a99032071498055a78b064d7aa2fd32526aa449ca2f92d10542569640c9300aaa300ec25482570b6a5542a2fc72128bd568e4069360ab4321cc438940526fa095ca24827104e610a41af82b708a2218c472839aab3f1cb403383012ad950eea1d85270c8e1612acec3232b371cec9fa53cf804e05ec06b50d7a79e4eca860c467076534f686b8d3d1fc20a2c860553580ca54d2accc3d909090b8e17195978eae53a2acac8c91109564e1a6837e8e9f1d3c3c3559186aa16aaac7c2bf0ddd435e86b8d3cab1b0c0c3c3558b8ba612e2ac4c6dd0ef156163ad94e9812a0b02a65c62b0c222d62a54c5d502a5493e23094a8a4730434a6552358a6a50f2872c4690839438e33f8832a1c30e740c5455d80c6157286fc37b0ba943764798894a1b7117c2444d3d9a7a135c870850f054a1d2415390db246a205c91c50dba49e436c86f90dd1022201487190e50f3a53a2927c05f249e4984ab09242a49f4954ab78817249d495640b923aa1c33f8492a958521c203ac92255878cf6175aac2d5851026437aac2d2551fc2204c0759242a8bf517c92c52558542561492a881724d5560e0d183932b05561615088151026494aac1c5e7166556064ad957fa89a51c2ab9d573098955f6a389573a89a256c8a255718d624de2a9ec38b0fd94ece01a93b28e031c0425453f784e6537c26350c1a7ee4302a30c161098d460e021870b096945ce021806f011d435e7f0828b01d203ac8d650b788724d9281fc461041934f68c1917321ba40fc85b90df0bca435c69e5173a07e435c8c18fe101d245cc69f53c188ce08328d9c38f0bbd45ce8b991b2a4df0d3c08e5183a07e435c937806f228654f4859806f27da0edc8c18fe0a37316e489f5183a30646e4603526fa8c2437a86bcfe127823f84937957121ae430415293f6aae301bc9f69570aa671cc4a8e526fa4de1c2cab99532a4df55cc7f080e924dd55ce7f0806f27da03a4ab954efa9c6131aa30c06f27da55f487053c1a9de01bc9f6946124ba13bc9354d3d9fc2430435e93c11a7955f61db880121c955ee352820ea2e746dc2f29172aaf31c44aa555778ba6244a8dcc1fd2371460e8b991830d7a3512abac06f27d954cea1f8588a8d71ac410a452b8a560272755cea91d56198a859c6af041d40fe7f090b3007a40fc86080df20b94f3e9e79144a8bf517c8a2546189f213b492f513fa28a1bdc01c895d27be12a2859c06b21664fb489f8fe1054a0a4c153923521b648ec927805f2ac21384929525980be54ca8d5c72104e1451637b8746a2871ce426a50d7a1c2138c86e50b3a27e4964abb8fe128c201acaba94d1022242cc8d7828f235542ce7f090d721660a3c929946b2285435e7f0926128d64512859cfe128c2435c859946b8d7a06a4a355575838655d2abbd13f1fc20a84abad0db01d246ba92cd13f00d654ac92c81c3011d46e68dc91b7100246faab9d1b909f246daab8d0df09f2438292cd25324b2200492a5569a9be53ca9d9c537287944fe9d9806b227e55a4152829327da46aa86bd0d721be490cab09238a35743048d991ab235a55be0309560aadb5564a38556b8e2212d2ab4d3b3236e20648dc526fa372138c8d9513fa7660ee40358fe1227e49bc9f691b709c246ca937c2ab2866518289fc2a505165184a95926f09f246e2859d0d7228242ccab0913eaacf1a949bc55658d0207ca81fc0e901ea40faab1c67d0d915186a30926109c649aaab0d4710e5a556e17f9559922e554e4618270aa7b50e4350955aa9df53bc93084d924b953be27684e124b5534e35094baa77f1abc2379378a4df437c935923924de017c9df9476a9a3061c0c5846729531abc9bc546b9fc24f04a308b46a77f1c8402f88c1122a4efc93084e309894ece7f093b327ed518627c84e124c550ce3a084d4a7ef03a407f90d8a7db1ccc26a53b3854a3f849d980e921bd4ece40c93b2a78350e43509552a77f54ac401926ea76703a487053a980ce53ba9c6c11129514dae9ce953c82cb01940b2536383b24e32946c42f26d549ee3909460a4d31bcc3a352418e4a4902928c06724d12636946927a930709149fb497d90564d8a4bcd3c1277d25de24c956092eb0164a7849598932534a4abc06729a1254e033925092971fd4a354949847e4fb20c6c1b10319251e41294328c6b18d42a341e983a607a20ffc1d503fd08160ea8204928b1a2c9d94831903a20c2129c23f04a5094611f825084af08fc12b41eb83a607aa0f6c1d303d907960e981e483cf) (q (ReplayFast.packedGroup 6 0x58de12c8380ac1710dc19f960aac6b16a42ff563389a21bbab18d62b04322ecab17c7d519d558b633f9628ac571a04b14c6a10d8d589e4268d46ac4b1ebc3d88cc0ac47117424556218faa0e6ab0fc6a5270558763cf87ccac37048c0f4561988220bcab0bc4852c2b102c17956138c76150ab08c14b26c9583e3b28bd0ac1b24b42df560b88be122ab04c681216d581e0b0839aac0b0d2447656038d3e1b1ab00d5f70a7d57fe214866f014e57f609481ecabf7353cafcc67b0d8d57de491889aabeb225c44755f38e2257c617895ef857a1de2af6c275064957ae34093d6a85f1a040fb518588ba0f642444feb814a032c19a8205285e3eee44088a69f7346147dd806700ca3ee27ddd1851fd6018c7dd518580ae016402d9184a8bb0164274872d0106517426355cd8e0a569aadfc1bf294155d62879574a6471c24385932283df01140aa81d903de198a9bdc07126f556763968270a9db1f343e3834d29d942b69aa841ca07701ccace405d80ba40ecadf90ad0af25732af4c6ab042142d685a8082abcf233418948858692114418988cf110905963908164a8c71a8c42345f98bf251529c0c02d2a6e518c9c047018b7a1c029fbc5e107164fdaaf2c8d906d5578e37287ccaba323b446282d6ab8f15c42b255c3805a13d4aad425186c60942adfc05d2ba240ea893c719224d22be4578256aaa31c14aa855b78d564de23d0c7a106ad55ce49b85eaa6bf012425953598df2569a9aac75b05814d263569324a67f00c4041532588d2211a948c6e50daa1f32938c6f90e3a1b3cad3517182220ddc0a95127809e12da856d1272b7e42b2893d29126b2017481d912709fe4d52893d171267e4c9489392712b8d4c9602e95b7207546ae18591aaa4e30174ae1903aa45f14144bb517180ba40ec02d935f25224d6438e9171009255cc99251a9832a020a8b8d35f00ba40ec02d929126b21c7491784c52bc64d2402e903b00b6245c43c9171010606cc9aa5171a5224d6402e903b005e00c40169271264a45c438c85550972174c8d455e380ba03ec81d55e18ada15dc33152d18e3a51d2948c05d20764a4496880f9245d577e382955aabbb1c1425394490a620b0c3f755db8e1614444bb5577809a55da4bbc04912ed576649188f4aba71c0cad345818e1656e22bec57d0b01536639394d8ab7b0d94ae9529180ba40ec94895bd2159575e38284a6aba71c0c12b475f8a521d7aae7c34d0765572e2dc95c0ab67044410853018e4e09c2948c2a32602572c9af828d25221c9c02e903b00b20a64938802f2b9e574c138830b224e15cc99f95b329d55756abf8870aba7017481d802f118221dc04195b32ba64cfaad9c05d207656cc26f80492649574e02e903b0ae65746adb9126ab9f017481d95cdab864d22ae5c05d207606c491755c98cfe4f82ae1c0fb245d56fe02e903b2b7b03b491755b98a0e12d2adbc0e1245d56ce02e903b09ae139426f95b2ab6b138c3a355a988ba4dc2444c8891159538e29884c529c6129aad3c033058e5122ad2c03906c6095aad1c5e109915636031838f04e555362e19361925a191291cc6470c0146a6ad193548d9f50143674d078b5252520d1c03b0e0a556c1b180e99216219412b405da6aa56dc96880e9267e068c938805d0052010c01f803d264a45c485684db02d316e416395c080bb4d54074933f0346341c9ac95b725a2017426b84e109b64d24992870b245e25dc07990ac80bb4d5402e80e9267e068c683935924e256dc96891a90de21c14381932526c2145491c9577052645c4948803702d2517c1284169a45e0b1c856897702d146a6683935924e25534ac691a9264a044401d91712ab6242c432825706c656f2aa6cd0726b249c41ac954d0386205c980555b8b7212a2aa6c06b011e0a4c28a9291264a00ec12b945faafe22b28d4c06b2ab622ec487958d264a00eca2f890b10ca095c8d482932522019c39694f32a9a131a8d4c1bf038646a2ac6d5b725a21454385922f01fe03ccada9348aab701ac9ef940528be4c9428a9239011e095c0df803722e1517e01d84a90b6a16e48b881bf02a548e60358515011e0a9c0df91a9a6020d8c8b84d07a4e2569437c84e70e3e0a3c94895810e8d1b3e4ae87468347570c9aa410d89e65702074c0e9021a449a0b4c0ff26910436adb92d10ae64d2407f922e81d356dc96880e7245d0176adb92d1235256fc856803d021a449c02e80e9267e01bc0d193590a1e0a4c9f6808f252217840c882a705fe4c041c7826d117e0e24adc816883474d54367872103464a42367c0e9267e46a4086912700ba48e43678d0725211b3e2f0806f224e4d54adb92d105fe517c1389143117a4d7c4b6958d0d9e185493d523981d24cfc03791a9021a449c02e95bf215a00f49aa95b725a2341c94882ff04e222ec45f93df0712517c04781912ab64c9491c81c52aee4c0aaadc9012b51517e26b945e9a0f068c9aa40e9a352043489395bf215a4d540748d070bca017401e95b725a20bfc39695a726b2556cae45239a45e48e48b855c98bca131cae284db2b674d24992870b12ed569e39684e72ab2131a074d1a90bca449c02e95b725a2135c07493590e3e131c48b88c32b4e53c494855a781d24d640d1c28f2b4903a68938517269203a4917410dab7e42b48d49355021a068c683d291051e) (ReplayFast.packedGroup 6 0x1c9c02c89ebaa5209c24dec405082e0bdc0ee840d03be571c51282430496502c5138027137a27ac16596e71bd637341938301149127ae32786610ace105c0ec840d1bd23de4b7883271d9a0c0452180a7138126f6202841705ee28940ef81dd0486009c36c826703b210340ed89eb137a28d474693710436287a51ac405082e0bdc0ef81dd144a090c0138a270496571c20696e7064e5be2512d5c7080a105c17b81dd0cae103432781df144a5b94b7d8327048a009c42493e11472213451a56fbadca5be650b96ed0cc2077432b81df1da20914013849b0b1d5b96b7c96e51bd15be616382cb1d613b46b7c830305fe3b42b7cc6610cae193c32e8dfd0602386ab76c1df03b6035a512d5c7080a105c17b866103ba103432781df03b63bb46e88eef1d42289416785670932009c12283271d6e285c18596e981ae3802ae3c405082e0bdc33081dd0c9e077cb748eed1ba2289c75082cf144a15942b38499004e091436d8eb72b8e095476e88ad0e5a019c9be827103b627a42bc80cb1c01289675082cf03ba077c51285390a763b8476d8499004e091436d84b50a2614441564a279ba23bb4202841705ee19840ee81d90c9e077c121940b004e159c76d853b144e02844e856e9880a105c17b866103ba103432781df2dd25bb4b7c83252df6090ca0580270ace126cb7e8dcd1b82375c6ed805f2ac2137426f8de5053e35fab7ec2cb2dfe285ab7dc40d080a105c17b96e92df20c94b76866103ba193c0ef96fd05965bec50b80270932159cb7fca250a763af417f8e04adfb37346e08dcb05fe0b2450b56fb880a105c17b96ed059628aab7cd6ed080a105c17b96e90cc2193c2bc85650b0615e40ee81df2df20b2c51296f70a721264a058ec51e66009c7f0872d00ce1b6c12a84b5115a218626b8860adf315e40ee81df2df2372c1648a252dee12645158026adf315e40ee81df0486502c01396f7158d28960ee81df144a289c01356f7adee14e429a8dd6adef377c29d8f18addb101420b82f703ba077cb7680271bd2090c75882c703b226ecb7b80a314495bde6f486610c9e15942bc96f581ba385aae3c6610c9e5bd4ae384b4adeb142428382acade75bcc2b88f40ade71cb403396f2addb101420b82f72dd23b346f486610c9e126424d85671e523d0401a872d00ce5bb475882c70e0a289ca248537115a3d549be96f3a9e215e470b56edadda3dbc14f96eeaddb3b3424d8f4100ce1cb424c8f2909ba5bb448a84c4addb019c39681df03b6230492c82711c2e0bf406b56e98cc2077432781df048a009c24c85672dd237a4b768eb12de30a14b77c0ef1b615bb60ec82c7144e028c4de56e9add25b9ab75c6cf12915ba61648a2eadcf126c24c96e7059628bab73c1dd03b2375c6ed8dcb0dfa0a0c14282871ba635fc6f2803109ee016c38f874712ba25849ef88770952020c2da81910356053c6e14a1783ba077c50b8a15004d5b961648dcaadc7077c0ee940b1bae00a4020804b1afe370c27b874712c221dcb7181ab0506374ab71c08301c6016c6e096e18ae6376a100c15f0401251e3428441128d5af611e96bcadbf029c0f556dd8e221c3c2ea56db90561d663ac8662adb3091c1228324adaf19b4b0d56d5a79a0114b4e56d382fa060401356d18b52175ab59c37d2d655b3e3dd87c10ddd5b3623386ab03060842b65c6df0da61f32b64c66d04665afab63c6ab02ea083ab62c6ab02ea0842b61c7152aee12dcb60c0b303f10b6632c86530c010b5616c83eb05a9551635395450b1d5afe21780a103d55af6119822716d15aee11989c6ad73169c30785c2ad3b1a34b4e56b78d5a211ab57c42306665abab5ac68d088e20dab30c68d2cc15ace38b8266ad431a34b50427987b609e4154432d8d4e134c2c74329865a102c19456b1827e2412b31c43f2cc55abe15b82d6ad5b09d41da56ab8d021b22b40c7e32d015aa609f85d6ad4f1f4cb2d56a588da2122b51c681271d5a8609e969cad3f19fca91569d888e4d92b4dc447279a156ca0b569990aa352a686c85b1a8d342e685884d1a195a5e3d887b51a715a562319684ad27214c42c8d4a85a7092c16956918b6204729e5c45f27955a3e21d9184ad1b10e48c2568b8b3a1b12b44c43b27c15a1e340964cad0b10d41ef8488ad0754aca1983b0ad0305e41d9567f88c61222b3ec6a9284d59ee297809cacc704f40f855ff885e57fc3db889f1312598ab3cc83727c259de38795e3abc61df2a6ec6df29b959d63d185b2ace70e8403b93f0ace310d4244566fa77a0c4ab36c6ad284d4ef645488d083db598c9de81ecacd719ecb0154878872521ab34c4390911599e465831291f31c5c389883a91bf0d04245464386d6236446f88ed11f2190c2e156658976163ab31c7650cea20c2b30c44727c1597e2938560acbb111c0fa5659918e236cb2c565b8b4e18342f7565985ae0fdc1b556578e1e540aaccc45d2b3135166a28c06acab0f5c242565386861232b20c67f088a1a8c23493e1108e21243b69640aca309641bf49338e2212da436c86d1265593e33f8836ac971a04b25564d8d461b1ab25d36d26ca01140558131004d59261cd964791ce2292b22c7150969590e35195f8ac831cdc0ab563f8b5a0472b1ec89f126558c61f1848c9a8b58c41138d44ac77118c21b848b2c734f3434682eb27c1)))) (q (q (ReplayFast.packedGroup 6 0x129a4bec2451d6e019c39681dd03b64df4a269535098e39242f0818f071653ca4b4c1dd03be543a394c97d1db600a40868707082e101477289bd0ea61ca46ca8041007e0bc47508e2b0efa1c142dc85310956242c43282a72b4a3b5a394c9bd0e5e0434383801100261d4c3778ee512fa3b6c0148dd109ea25a42b88edd1702016c27a887310e24f7ca2694f70e523bc43ce8ef692d325a46e849bd92fa3b6c7728b7f1b2a13d4014810d0e0e374420b8405137a012c1788ea10e0a2e0443993df280a53dc25384a904ae3bc429885b506b2578a5c0cee5216a06cc73549bd92fa2dfc6ca8dd1082e10340288287064e26f25bfcee512fa3b6c6e88417080a193c32e8041007e0bc471585d70b720a4c777841703b2103475b83272dda38041858c2f01422e224bec97d1ba128d6a7988c1122a13224dec1df03b60364b74497d809a38ac0218d9500523b940d689bd12fa1cd439987311d6e3b7477b85e328b926f60218d950a2225a24bec0431b2a52fc7728ee109f622860ed85679a8a39aa086c9bd021a3bb46e8856711423b6a4b4c0f11dc122860218d951dca228427484fb1dba3b842b980d91c0122860218d95009a38ac77281ad009e3a8401485dd92d209522b3c10d1ba23bb44de80290dfa159c1678ea10082012c6ca8e2b1dca13d40d695c3121621e485a45678c9e19842508567021a3744776853b137a101420b82f70bba36540768e6a8bbb07645c0803f1c56078c735410d937a00a4202841705ee198432785dd1bd225f42b38f29146a36c4020803f2dca3ac471f88a116fe03dc7aa85171ede3d8c2dc810c96ff3d0406e8e1716fe3d5429b84d918992dfe20b81d9081a5bb42bc832718722dfc0518c4c987313741498f6e9853076c58d48a18bba37a445085832de922862ee89bd146a36c40208eb112fa3ca46f48f79185222847b784ef187137be2b98e16914317744de8a351b620104202841705ee25f47948de92dca00fc71f88a118733d542b996f49143193c33085670a6e2282614c1db24e23dbc2878b1b9a8a3a3251ac5dd01de37a24becde900865bba3c2c57901ba38122eec405082e0bdc4de878512fa28d42ee8a3981e6362a51ac5dd008628d40798e76946b193c33080430ace0b2c29d8c5c944b39ec26e8e88943707645c081e301ee39fa450c1d9170200fc0208405082602241538b1b06fe048c61b45dd80521984202864f082635fc0218041007e159c6eb96e51b96286c6f285dd11425bdc04482a71636374c1bf83cb186d22863978517130117766e18dcb1bae101432784130cba37b41c385dd1141286e37e8949116a5014484895d246a377c2b88ddb09ba1c7c3a3497d81de1e144b8ca1b01fa15e46ef4969916a21dc85a496388f6312a450c5bd06d230e23c2c785137a00a44b4896312e20b2437f9449115a22c42fa8967114236d40218f2c914325c437f82c905fa105c20687510f0e1da4392897d00865bdc4508f1292fb105c2068d7f1b4203dc4508da492c7101420b82f705fa103419586610c9e12842b3897d144a1d4451a8d7f01ee54546d28963114217d4a868da0946b01046e580f31cc528966da80411d6525f637e802903b20b24a2488ad116222d42fa8967121225f46f58db50a7600fc5c08a25095525f637e84a10ea21e1ca8a87690e4a5b84b7b497192e2013c0218d8c92e336740208ea692d31e144de802912e25b944b486ff289222b42fa8417081a0bf407e80ef1bbe37ac45087510f0e1c946ed4971882e10343c2832b05fa07740ef940b01fa03bc6ef8deb12fa22843a88ddb0e4a016c3c384c5122a25c24becdd709be25f2513c5731ead25f66eb8ddb09e215cc6ef496981de372a1d0c1dd03b606440d581951d4a39141d081848f0b25a451a878512fa03bc6c6497d8f0a28d4202841705ee26f44b48a272dca076412a88b112ce545451c8d9d009a36144be8d8a947303bc3c2497d83c62e1a3c2ca35080a105c17b89bd12d2289cb72864f0cae198432e897d0052372c6bf86ff289222b49be87851b9a1e6602c94d88f0b1d446e586ff0052512445889670ed250144ae88ad047e00440098405082628e46f2873505224fd46e987851bae5bdc2488c2912aa1e6437787091bda0e041b28c3c98531c945ebcddb0ae6286e0718dc08f0b374c6e5823f0022004c2028413009a1c2c6e1837f0dde0d8c3cc8a1b1852255439187851bde1f7461f4a398e3a1d1c27f8de0946b101420b82f7137a25a451396e5146a07640ed96ed1b820c0c5bc8bd70432372251ac64f0cc226f40218567080a105c17b8969144e5b940ef81db146a095445889672a2a037406b8e04946b010c0ef81db1d4e14ec616830301ae37ea513d6e51d661bfc6f58255116a2424513804301de36d2513cdeb005219840ec864f0ace3cb429d8b81095603bc6da803f144b02247208125163525a64de8405082e0bdc33081dd03b2193c0ef940b0096159c4b48f2d1bd6390429d82cb1702078c74749698c9e19840ef81dd2816159c4de8405082e0bdc025804103be0774a05802904be28944b480ef1b3925a616581d90a761bf4a8a8c2d170230dc4b483011212129c25581291c4e361414384f71c7528963a8804103be0774a0580291bae35fc37e8a251b9a0a1c6f284f70e3a5b8c9348ddf12ba4f7c91a4a258602) (q (ReplayFast.packedGroup 6 0x4344b189a10e52105c20685790ae20c9450dc29313fd1e162b38a1b0f0a5bb407989d181ce37023c2c1db143635144d0810d080a105c4b1878500820bc44e895030e52159c206832b064e15cc14980f313fd286e4d0810d080a105c4b1878500820bc44e895030e52159c2068dc914360cac19385730526372c50b4a1badda03746fb4a179d12372473192711d1d27fe6eb8de509ba376a4e8c10d0e1e101420b89630f0a0104178864f106e1dfa4e0c9d1138213742798f3893a33c4c79284e71e3d27065bd8f3c8f0b07740ef87850db21b6c0134785821a258c20b81dd080a077c6ef80270dce1e1414f96e68f0b37ac0ef81dd1bbe009c24d810d12c626843948567080a10343c2950313820a3c142848713fe27446e682c71d5e3a9426e847b151527fe4ff8a1e9383105c0ec840d064e5bb476889c1142e029c52147859bd6077c0ee8ddf004e126c08689631342159c3308417080a195c20682f1050a384c5208a1b0e521e12709ce330af203747094e338936198420b8657081a286a520c49b082e10349d483272dda3b447198a40a753126c2bc8ab51c67137406e8e089bd7077c0ee8ddf004e1b9c24d810d12c626843948417080a076c6eb8ddb0efa0bc414f8de509ba4ea26efc10d082e101412186e92dcd1ca638880430a261ca26e5ca251ced2dee26d8f5c94370c9cb76858e9343258c4d08245151e372c6ef810d1bd61d4c330864f0ac6159c20b81dd080a077c147828505e238cc50d80270db21df250dcfe11e0210140ec8413007e38dc1bf8a1b06c6028c5bd4dcb8ace03dc6e55359a7aa129a367d3590df21b3a6e5c963134209145478dd703b60a4c14782851bca374c6e584ef2896022c9d4544b80761bdc27781dd03b2077c013849b1bb61c7cada895d27be50142548257286e16d41ac81551b8537ae4b189a1048a2a3c2b381dd03b2512c14782852afa56046e58de51bd6375c6e9803b0df213bca98895d27be50142548257286e16d41ac8dc3007e0552ac0c56712c626841228a8f28960a1407b957d9bbe3c647ab8f511fc249c42798f4ca897258c14989a09c67377c1638fe093a327446eb49ff88fe11ec73749a193fe2684b7485672de203dc6ed4dcd8cc2195c327865d1bb60b1c75549ffadd2159c07b89fe951f07740ef84990086009a4ffd6e90ace03ac6e049a1880a105c4d082f12dd2258c2b3810d01ee12ec33086571b9a372c4ff944b151e379428a95e30b092a3e2718165ab0205924ffc9ff1bae1c4402184b50a2a37944098de093ff1cb426c959f1bd6541cabe8de493a30b1c75349a192c619840ee865703be090c02080270936161cb7481df03ba502c330864f0ac6090c4b18041004e26842b380f71bae373426c872d00ce077c0ed80d705fa55b24d0c49b12c610140ec840d03b6376c789853713a227fc73d81e3042e086c71989a1151e071424256f1882e10340ef81db01ae5bbe2c18326add3377c2b380f31cfd5b9e178877cadc312ec79655e38e0e50faa87d50f1e3e13c47a6550f89ea13ec78c53fb9a8a39da9d4cd451b91258e4b1950e92e315cc709496392e2578cb708417275210144b182f118de090c0ee81df09364feab70c405082e258c17893a9081a5bb41438326a94700ac0188dd698df198432b858e92c7258ca51856692c7159c9d48d7f1b6a105c2068963050e0c9c14e82871b220c046cc8405081a121c23d8c8886cf0d9c6374963adc2363416382911b321014206848712c55b866c682c71b6a105c2068d91064e0c0461956b3a6fe09c29d4c10d27525b84b5956e5adca13a426f8f1eadcb3c4c27a8f38adc700bc0158dcaadc31c1ca81872f0b361d32b59c9712bc7159c6f280ef1b59571e02596b2aa13105c20687970af20c929d4d5090ace15e49d4550992e2101420b82f11b5a36a414e8bd7902e366251cca3909ee13f478c4a399b4a13bc6ce4971aa1e25c42b38a3909d603bc5eb4a3992e2159c6bf80dd1b0615cc6d084e71b5125c62b38a392a1e571c0778970a8cf015470749718ace25c40ef81dd2816375c38e953128ce256c6ed944d2a1125c64b88deaab8f543c2b38a3901de372c37c94671bb61c7c02d9474aa1f159ca878a38aa2b0c8c74f550f81fa03bc6ef54a381f203bc6e454678ae6159c9d4c0e301de370286fcd451b1528e62b38a391afd3cb633086570b093bde033927a9de3016c2634e458ae23682720c37d02a938ee3a994669c4f126424d851e987307740ec864f0cba053c86f814c985f3b6c7708b7f8e221ca22b3cee50ace204c7744ac18dee1be476d804f1d4125f60ee81df0dd6528a394c5530969159e6e8866103ba193c0ef872912fa009c24c8edb0ace3b842b185371dca3b8432b864f0d861aec56045679ba2077c0ee872912fa009c24c8edb006a126c76e86e70dd625a40868707082e101477284db16fe0bc4750877d0e0a14c4253890312164df4a2688790ace3654a7a8b811dee3b5c14893a91d6d159e0ed85170acd2e0602d89bc96ff126c76e84991db63b9426d80350dd61d3428b8d9500b60a741438ed71d6e26f4a8c88711dee4df4a2693a8937b06dc041497d9dca37441218ea10066101420b82f10dd21ca44b4810d0e0e53f43be853112fa3b84a25851501e236524bec4d704863a84288850b1db63b74382897d1206) (ReplayFast.packedGroup 6 0x3d545108f6f0a2e142c6d88f631e8200c402d829d1e120a1c0db80832baa3b32512c79d27c21f1a510ca211b623d8c14d89ca944328944848a171eaa07640ef8de90b3602ea0e8ca171eaa07445208de883a3285c7aa89090a2636c47b18a211c7e06b40e88eb103be0774a05802b0a0a3d0402d85111ede1c7c26b81db010621c49be944d1de254d42f08e5900e201dc70b8ecd24b253cc776838b052a073c0c44a2183a23ac40278a171eaa24247b185111ede07740ec880d1ef6174c72041d1942e3d5448485131b6200ac0e88e3f009a285c7aa89090a2636c401585111ede3d8c510880d1ef528860e88e3f142e3d5448485111ede3d8c0ee81d90ba605541bd89cb90323c220e8ca171eaa24242898db10a223dbc37c85051e82016c38f8f6309ae35f40e8953710e2203440c8801289a3dec7848f7f1de254d42f095a12a7e3b32484c9091852272c70b807500d23d046d884e91ec5272e4e58f29142e3d545208a211bd1272e0ed8b1b139636c427a8f6293972424005806900de385c7a084dd1ede0a7c20b840503b2077c5108de901720a94179490992123dbc5218de9021a272c794831d1c2e288606d8e8c863b285c7aa81df03b615cc06b8f41063a1c7c26e8ecd00ce372a4e5ca431bd224247b78a171eaa105c0ee840503b2077c24c940b05f230b40138dcd1ec6375c2b88f4109ce272c0508a209baf385c1228ecd082e07642068f79065e0c2c4df80a114293736521810d185a24247b781df03ba126401382451d9a1c8450b8f550ae63d040338dcb09ce3d8a6e5c1df03b6372a616c1df12123dbc0218db1148604346f481db185a3d0438f84eb00b6036470b8dcb81ae0bf418e84c52ab23b32616c0431b62290c6f48a171eaa15cc06c8e16948724247b78a171eaa076c5208f29148600f46d884f71635290e4848f6f142e3d545218f410ae23de438e849b14823ca437b81dd03b2077c05c8b7b004e15cc1618ecd0486385c758805f061600ec6164d7fa6fe5122521c9091ede076c5218b1a948301245204a43942e3d5427584dd1b623ca401e8a418aaa51f2511c417080a07640ef80bb017e011c17949099212288c6d84909942e3d5452095db1e5224247768a431c7e35fc75887051b963b341488f092b4a22b4a2680e31c2e15cc2bc8f411ef2016c3928dc09b97105c5208909080a290c71f8d7f05e63ac47768a171eaa01646e5890326fa5364b798f789b97285c7aa95db1e5200c40ec8dcb1e82137caeb8531017d372e50b8f550ae6038c70b4dc189be13126bfca171eaa576c794803103ba077c1218047050e0a740138ecd1e12126c02c81ab1afd290e4848a171eaa576c7948031082e077420281d903be011452182f304860a1c12c80271d9a053424d8059032235fe7a084df29d5290e0ec81df0171242650b8f552bb63ca401881db05320a8c7588f09148622d44848d7f067a525c70b8d8b81c23a326bfca171eaa576c794870503b2077c05c80451c7e570c7b14a438e0a07640ef94492b4a0b0c71f8045017129066f48a231b6228960768e8c91a7234caeb4a23882e10140ec81df053e0a940b482f3007a02e250bc6610cae16445128587142e37a45118591082e10145218a411afe0a947b784f91ec529065208d7f0a1230a25bdc1dd03be091403d80269483164432786610ac2289470b8a171bd251f401e8a40944b28945bd4c2dad6651225bdc59116f63bb461680691aff36c407d8e8c985b198432b81df03b6035c18f8584944b285c6f4859116f63bb451281df03b601d419e80d696f7288c50b8de90b22105c202833114870bcc512c66103b2193c0ef80bf017201242b04a23942e37a42c8866103ba193c0ef8047144a288a520c0e51b61289651285910cc2195c2c38a171bd2011c0ec81df14823bb417280b8948301a407e8db0944b01bc03a8db101ca385a511d40b0ac251f250bca1701e236c250bc0df1c2e1644330864f013e159432b8069142e043418f831d1ef23b342c28a231e52289439384ef21ad28961528f6e944701bc0218a8f0a121b6c25a4a1b8d3a081250bc1df03b601a406b49ff902636a24e8c8fd0901268629d8c2c8a6714cc479496389d249423c2c1a10bca51722b3c56702d21e146e880ed01b636540348e008f0b03e407980e71afe01a46e0456782d239ac6e480dd01de37dc0348d8a82d310140ec840d03b604342b3896313421ca43c284d70a2e02342868169050a0a6c24294811b9239dc7448e7b1cca037437b8ef71bee15e4747416992c626843c2808d0a2e135c2b3840503b210340ed8169090a52046e48a1701ba15e46fb41699342258c3c2810d0e52023404584d70ace07640ed8c3913a252046e48e771d06398c710803502d12746202840d09151e16086896313421ca4202841713a20bc412d896904ba090c4be87850ede1bbc24d829f0ace27fc55a49d1821a258c4d087290ace077420681df13a2090c3898041053e099c013849b26e2286c4ffc9ff01e6372a50dca8b0672288a4e8c56713a203cc086896313421ca473b856712c6268408687290f0a27445128417081a037450d4a258a62398c73b8a1f80761c149ac95cc943737dcb7685790ae60c9c1498a2493a337242b381db1a8a286cb7689d0943704344b189a10e52105c2068a1f06560c9c2b98a1a943f))) (q (ReplayFast.packedGroup 6 0x1984005816914860c8c48587070b0e156ca8182c3008e011401480e31582289a512cc29021a0ddc6fe8deb144937f60058a3901c637f2614c90b001605a40248377021a09a402c96e5185237ac51c8ed11be621c49be94d904e21cb47a24df3801605a402280290106038c51381ad1c1d37be32b840d109137ae00581690ea61cbca848795148530a600581690092242cb72810d06ee1c1c03e8c290a3650fa6f4c0fd1e653796396956c985309a40058a3901c63824acf8e189473105c20683272dd9242e005816906ee04344858971008a012451c8c2901fa38da614c0492a1e01640238029185221cc9ef80fd1fc2577c7a64c29aa6e03f47a64a438022004c38384050c9e1d4c3cb8c290ef202d43bd4a3981fa3c62485c3770e660434383890b147214741bb800b02d2011c022804901fa0a445214dd78e0a5692521cf191c6e3f8478081a31e9928e61bb810d12e2289607e8ec492e31ccc383890b8a161d3228ec37709ae1ccca7e810c86ef01f4086856706ee135c1ba8a430a3a13ac27b8a39144a3c4a28ec3770ace043426b837514863c9426f890b1e790dde1bb851d1dd1242e07e80e312e23d42432c6e50ef9147607c8e888743157ca3e43778ace01f408681d903be147424d8865074200a4018802f005a2dec6c58377018237341778fe08743219428e8dd70ace147443283a10936242c5bd80491e323b6c512c0e30ae63812485c5670a3a21941d0890b021a07740ef8de5281637347f08f571dc23b1437c8a249bcb5bc476d80e31c093736388922e921704346c5800b28f90e86432851d0ace04341d0800b00ea24246e643a190ca14746eb83a10dee219428e856700fa242c7708ddb008e0ab26edc9090219242eb7880e31bfa242c512c05924f50e86432851d0936159c5bd8045144a038c1d08e370ae637ca512cee10ae638040708e6a8743375c24d8b7b008e01ec37b810d03b2038c4858a250e3a25744b0913f27be501443b85b90742379404180bf28ce0b0c2b989491fc1375e2c185711b9b3b846e5c0e31c192b066fd95cb1c1d289e71580e31be52896a98890b8cc2195c327865d144e386a432c51d0ace2194485804914490e861d0812704ad289608681d901fa039476d8e010b063bbc38e914512ba4f7ca028dd71b9a02fa510c0e52de23802485c8650ace242c08681d903be03f405c8dcd27aa375a485c51d09362dec2b3807d021a07640ef80c105de0ab2432c51d0936159c03e810d03b2077c0148031005e00b45bd83770e22157c25c80c105de3ab45128e2486ef3a9c717871305de099c1bb82b08a3b159c03e810d03b6372c5608865005200c4017802d12161644510855f0a3928860ec81df01820bbc753852106e9242e08681d903be362c06082ef1d4e389438884b90ba628847564865821a07640ef8ddb01fa02ec48480b91bca0b0c177890b10ca3f826f2c5311636362a28ec51d27f5376e086800b1bd2376c2988de527be2c6c07e8d8a9bd3011c00582c31bca50144a480f91cc537966ef890f01f254e473d4ddf83be076c02d805900aa3b04704832301ad376e0ec80be95832b0476e4dd78a62156c2af8ee1287a3b6a6e6c10d05860bbc4a48ea09afb07640ef8d7c9583016c08681d903be35f408681d903be2b0405d8909017214c42af8ee105860bbc76d943d1d42242c432c86512912b0638f81d9008e3a846e680491db62b0438f94e29b97159c0868dcb1dba3bbc02d8dd70cc2195c48485849baf2b049684dcd817e0b0c6eb4dcb821a076407e8dcb00b61c7c6e68f570ab6242405f8029008e0b0c7598dd79292513c2624dcd8e3e04340ec8dcd1b1651f405f80290092011c1618ea70df25baa6e6c71f00b6526ca984dcb821a07647a28f330ab6242452080bf0052011c78982c31d5254c4a0489489b630b0c0604d8b8ab6157c78c4d7d805200c40178edb1d42157c616c2ef018130a60ab8657081a211a58dc6f7094d25d6396897494873ba427b8eda944b174c510c80d1d69285e71585b91db5272e0ec81db2d7924262ad947c863b07640ed89d70432280a0f7c8531ab907463308657288104364848a171eaa07bc6d8850d1e82145c7b7871f1ec6135c0ee81db021a240ca269535100239647bf881900d63c241d281c3030904364848a171eaa07bc6d885171ede3d8c0e88f29021a3ac4382803b09ae07740ec84a92ab616d471f803f029e07144e541ef9ec607bc7a0805b03a23ca40868eb10076242426b831d1cb20684041890900fa07bc0e8851f1e823ca40868eb10e0a00ec26b84050c9e21cc43893df289a53dc25494f51ef616d47bf870914490c76484807d03de074428f8d8b1c2e01c418e81ef1e82016c48484d7051a3b343968dca863b04344848a171eaa105c20281d905e605a42cd80be83df0744794810d1d6200ec48484d71ec60c740f7808303663a320f7ca211c7e04347588a171eaa24242858f6f03a23ca4382803b09ae106c33081dd0cae197443993df280a12a42538257129216d41ac81ef014a37a218eca17063a3d52510ca171eaa24242858f6f1ec6074479484d727020c7602a8dee821b242450b8f5514863d042858f6f144201046d8800b008e04346f481d11e52036418e8e16948728840058047021a242402084bb03a20a6428f4a2183a23ca448484d7142e) (q (ReplayFast.packedGroup 6 0x25c601d8705095125a638585072b7201ec25b93ed12131a0c2938d06920f01ac08881bf0315234e88e880722311c7638794d6846b08d44ff8dac8743552413843678b3652ea191cbaf0142313211acda903a20a8c5eb41d1846a07441b38da51b2a0c8c0758d8286cf0c8c11a81d1082e10341b3832b1c8a08d40e8871d1b5a0c8c20683672db20e846d4856703b612ec27388d30092147c86f48d383ba077c0ed80271c4e437a38ec323082e10341b38325046a07446d4829117ad0d9e191823503a2159c08688d30e3a1cd41438367148624221b3c2910ace360c6ca86610cae36d4181858f1b32576c6ce87351b52101432784130cba126c5bd850b008a26046c285d706fe36e42dc83668e3b234c11a81d1064636a42b3810d1b5a241c6da871d12d2368424d8b7b1b9a01146ce8d8509e646e24b4c6610cae5992483c23503a236b446983a10ace04342ad8da90cae10343a9873b0f2e4fd44068db90e1e540c17782b30746211a469c23503a20c8c6c18da91b2a04346c8805f11a636844838dad09ce5582483c23503a204346d483231b06364402f88d31b4236542b395db1b3a136cab048d39b22159c6ca8dcd0ae236746da84cd12e236b2266c6f709e649ea1d0c567021a002c48443238ace0434191800b121208d40e8832300ea36846d480711b1201cc6c8872d0cae19742ff80531b2a3694270959f2b8a255c6da89171b7a230c39b94f30716500c4048db8864708d40e88da90ace076ca4b82fd074236941918d912de236842708a1686470e845bf8322874308d40e88da90ace04340ec855b121215cc52080bf005201140238da11b3a0b0c6c28d8d09b6572a191c1d1046a36a42b3866103b2195c6d2858509362dec0148049008a011c6ce8d851b1a13b42dc87052b8212a41618907017e249c29886bb0b310c761f182a883a32c1408681dd03be0c740b4890928fa157c0e88245004e126c149832283a32c140ef81d9063a05a405c82c3021a51f42af85311852074426b81db0742525cb7882fd144a242c56043a1863a05a4582810d1852074426b947d0abe234c0ef81d901720b0c2988909099a242c1d0431d810e07462b38b05021a195c32e890918520dd40e8896900de01b4034806b0bfe34f418e89c10e5e31ba18ec1df03b202e4161947d0a62043461488d312162c020e8c10d160a077c0ec80b928fa1dd41ba8c29147224240ee86570c9e272c0e8897d011e0c8c24d8b7b004e0aac1f083e30d8a1f2418e8e931d1220347414323a8fa04340ef81d901720b0c2988c291382234c1918eaf1e4a242e382890a83a32c14086890903a1272e582947d021a077c0ec80b90eea1d3218ec9cb06392c16005803d02d12c067898ebd2ade3812191c1d903be02ec29880b90586198432b864f0cba076c19186f712163aac7f0871f2b6a256c1d094972afe54542c243238cc2195c0ed8f131d4e1c7c37c874712b61334abf94971d7a0c8c2c24ac19e26285c75e4a258cc2195c327865d1d563a7c50bc0671bc9242e01d890a91a73a8476d803b144914760339240899b3c640758e0487433f840758dfa86ef00ec3829448846b04341bb823509ae578c1d08a171e590e8628e8235846a0e846ed856687430e844698de9046a126c5bd84cd2de22c141d044cd86ee04343998707099a1d32469c23506ee07740ec88d3005600b456096e31b860a746f08dd3185a05541be8b00985b0ddc56088d3005600b46e194a31bc25b8c14e8dd30ba62c064088dec958304341bb823511a62b0401783a11602043411a8c2983b2077c17780b8958300bc01881d903be2884a518ea70ab630b2469c235021a159c48496e10ace12ec1d0810d06ee1c1c32b875315821de43bd85310ab60bbc58094bb16fe03f476288d31b152dfe0ef81db064601cc06b4b0581fa372a580c0fd1fc12b0611a8567021a28e60ec81df01761ddc05c48a1803651ca1d0c10d07422282512c10d03b2077c05d80b90a620b0c1778ea10e0a242e25393d528910e8650b890b00fa146c2b3810d046a0e8250bc10d046a24242b348a1846a242c76e8a17114128862888b7e942f135c26f84e5185d242e48580751c0208d408680d91ba203944848ee09217126c11a8b7b1d6e01641bb8733021a07740ec81df02d2009c6be950104863b6c75087051216376c7728a171c920684041887327be5014aeb94490a6236c250bc24300fa0aa47728ee10cae193c32e8a210382175c50b8e6b0d8a1af45674a219dca077432781db030e30e4b688e2b142e06b44d1490b8e0e549211ac00b02d2012411a8edb121613d4772490b801605a402282351c56011c75080491db60ddc48582911dae068c772490b846a242c76e800b06ee04344b88a211dc1242e0058169008a08d471580471d42012476d8029021a0ddc02d82511dae0a4475b890b0e5e290c17e8de492173adc7778a3924823802128cdd70356533c45a423583b2002c0b48049008a242c128810d144a198432b85850ab602fc1618047005203e47418e211cc6572c73b4229846a08a45804a27843a2c12512c00b02d20124b7242519216002c0b480492dca04341bb8a250e6a195c330800b02d2290c191890b0e0e161c2ad95031bbe0b0c1488047008a01240148df310e650145138e2f1d4e094477d4a27821a0ddc51287350cae) (ReplayFast.packedGroup 6 0x5cc09e969d27812916265851a85ab4dcc0658efb0c7a08120b9c17327d235d20b9cae910b64b5c9e08a451aea0f541a684411c6e05cc64f82d51ada30744518ea882e711a40ed81730186359620e8a390eb63d52522c85b25ae2ba49e08d7517960f541a68e3708822c047948425148a327c6b68c1d1aae3aa4a7d8ac0948b1094234844107aa0d340ed8c2f018630e435893b1083a09a439f87830eb60ad45e782591c4219941bf96cf023e29140f4844d1e820c3a574c3e115d12f3e9ce815695d34c94744885b264a2ba46b989471d6a4fa467f8bcf18d23594225842509024e9c6c84d5984be0dfa62fc11f028a07a40f286730142317a16ac8c7112e110475a8c6517964e4c05092510f86051416a4ae9a64a216c96b93c11ab239146ba8ae9264637443b6877308da39bc7804d59a64a3a246ac93e9179d3a269f483c319fd356621e885b25ae4c949e08b011cde4fa42128d591d124f529fdc42519f6355c22593d5a4ce2b029e0c85b1ae54ea63e8952ca64b4c9442d8f291dba35cc5e584252752225c47e932309014ea64a3939398ca36446b052518d121a1492842d590760e143b082d4a7031f5c6a95325979610f47948edd10b635cc580932326494dd60519368a64b109424088fd112e2b046ab5323878633ea981c40b05f14b5e41388251aed4b460a0837ea4e312046ce8425170949462128bc11582364462d5241884a2b02097cd071aa504b60c781ca800704bc001812ca1af05141a790d6a45f092c1c251b98a764b5a8d5c40906fd460e41582bd08393bee0ea937311963bec4764d4d8d3a353289fcc691cee2f3a870c1712ab93cb67968c9e9def02dc77b50df88de0314ab8486990d2229a86bc16d2c7d430606994aaa17b096415550b58b5253027f5c34711d93eee1fb83050731034622b8204819b03440664f7f828e5b02754c0cb08ae3aa27bdc0a11cee5abc7bcc8c911353dbe0628a3899e72e745608cf29ec72e2c5608c909eaf525c00587ee9eab033c1604f518d624e0a7a6c6ad10913d163e383829e83232c44a4f3d826e051c0134f39879a0f0c59a45618d0615825efc44d089e2f7a799c75305e53cb60658c1c9307260c03995709e530cdc64f4eed8822100c20b8eec9e4b10442018380819b03340134f1984224e840c547a986a21ea2789cae515d21bba784c34f004d3c0621e939327620d443774efb861a0e540ff4ef78d1607e2756c7e11d593bbe09b80269dd34d9477481f69ddb4ec4ac7841c98630cdc19c8c309dbb113476e4ee9808a02f2772c1f726ca01143f74ee184b20ab276ec44b18f53b6e078905e9daf0d4420e4d4d819608125e0cbc1158235324b3c6d70da61fb23b4c76912ce22c2768d37509013b3602484b89d8b1e8c3774ec18d5a210a75ec0691471158625685609d6f02641604eb586723192722c43d06620cdc64f82591c893ace358846f10953ac60a581f89d5f1e443774ead8fba1bba6dcc6871b713aae1d282109d531a6c1024ea7889e0812752c59b28593a7e06293789d27032c0ae81fe9d1f1e2c3af4e8d88ce1072744c44d0896328c9ca8cfe9be710fc6f94e7b82c61a6c1014e778cf25afa16ac24b05a939961a690c09cb310fc9b24e4984b20aca722c2b905e5390622b8fea9bb7374c6ed43fb89ba0fea5c0c72124d126f602c89bc8bbb13a45c040338066177271fc71f2b691e0600687809b2b1c546ca4d8d8a4e3632637c69318dd25a65bd89689b83016c6e04e3788d25a0213cc08504f138ce2d496a89c5f08bcb6b42018d360802715c4452c71389e215961a9c4b00ac85a4e21887a58da70dc0592355386608b90e09c2f0124a6d41d780be53c2087c1d7021d1e6e410879a9ba30cf46e84dcd885e37326d0c6a11b41384e3508d8297af10cc5eb4b7f8cfa2dfa707c03b2bad3836033959c9c131c1c9914e05887659fa700c4f529ed1c0601c87009bfb0704b394dfb80d656fa6f9c6872c2137b633f964c9bd71184ab34de9a6061fd4401880125ed25160ec89449bcb10e40fa47a18e261e82089c373022525f638a897c96f7126c5bd4de1887657226efc515230501ee03d94329bb71ac40618c3927061cdc3f64dd388c25b126e8c46d0f2209dc9e44dcd8cee5b7a6e5c67724ce5b7a6e1c6a50d8d36f60fb96d5017936e69b281f7012604e26dac671024a10cc0f44db1888205143e183829b5b09d4a524da58d464c926d0c5270b3a162a6cec423067212026cac4b10d165b0a6c8c6732d7d2b0633b8ac09b1b55e42b14d8b8886592a6c4c453078a05740ff88a7114a233c47393889b0b060c9e04d838cfa5a2a6bed425040504261028fbb021134f634d815f040531be3049396989b1194af64c398d6211bc4234c2f82e6119c1d74c2d8822100412c82f2985310f4b0c838097af19e40f54baf8bc642f25bfc5270b3a1592521ca430b152c1602694b312652c063bb94169583028c0f54a43a92e01d42c24a41991e0cdc6844a3988de51aa512c3f7089623d424049ff88960ccc15b848107fa23d61c6830c8f43011c177826687f700c437b871f07f6020c439887127be5134254860d1de10fee38f80310dee189430c94ef09510fe61fd83f911e90fb61f783ed11e9044e08987a093974f7ca02955092fb0134ac5458daaea1a9c287870b0c0a460c34185a90b19))))) (q (q (q (ReplayFast.packedGroup 6 0x307467f834f05aa10fc6348c9f091235cca4e8c2908ba312406582b7066a07540c8881d086233ec0ae88f5218e45d4038949727e207c267fc48d16b60b5421f813d2d0a10241bf8297039d319e45483fc989335347498cfe979b1e0cb374b5dab2e107216ac2d517952c2e19b833518910b561a78c9f05aa11045858947106a20dc3b0868918ca10bc0508335056e57545a7cf7905ad0b56af68bcd069e0b54239817318622d3cafa8b5c969f0b54a168473069e30c4585834523c62d3c4178f7a969f0b54239944a918b0f0424042d59a460b540e98b0b069e10d464f95b91fd6319c5a78b5d085e0adc91788c5068e0d347388cfc9fd70d3c64f95b9086a2c2cae080a1056e3fac1a6922ea27f01c40c24e7188a20f1473888ec918b10bc44a88c503ca44fc168522f885e0e041c1824b023e48ba7f5c2b7014210bc1a795b903a6207473b889511362324168824b19f60e042288feaa72b1cd49fa522fab42079289fc11f245d3bee355821485ab0b546914c5f9df63072610c4612d090b56b4a8435193e5274585834f18524e542178335056e30841a3834d05aa0adc21781d3103e23b44318895114639dca124c21814210bc1a783810706092cad08c5e85ab35dc89f8c2105aa2252585c34f2bae56745d3817318622c2cafac3cd068a474a5e6cba710b62f32aced5d7069e57d441284410f861eec3e0834528960284ace96371a463ca48e98e6b20be3ce405f846929da565ca0b5637ab96348aa25c34f068a31240b98f2928962c7aafad5d7069e5674afa8345193e56e48e99637218a3194050905f2962011401e912f1f8a06ac5ad5637818a4efc796561ba92e002ca5855f5a832575eaf68e052bda57d4aeb56198a6a383aaf6d5f52bd9584639e87e8abeb1184b3855ed886a59fc64f834f2b7e35caaf1c45108b233faaefc6af270552ae22b93731196081418986912955575e64f87c3069e30a460e8bcb1aea3534451889727250b569b982d51a9a33faaeac42f1b222f02ae6d55d2cd957263eb85a70c1a058c2f755c59cee22549b98ea91ad93bee218881d08ae032c15b8e77112a3bec67d55c1869e3192adfcc69185230745e58e77112a4dcc6a68d74ab730cd463255a19ef20b4247ac8a3114e218c46788f4a72b0d3c634cc67109a31a24c4c89f131130a622b845918412d3e63380a117992ba644a845926e635321a7cc29069e5ad4614843d04b22d3c574959a969f30a41a78b4f272955b65ad86251ac14e56adf956d2b9630a41a7868d03b2209421e8469276254849ca556dab7e3ca4ad08c29069e3ce471591d2a9ef1ac49ce5395869a10f4ae284692305391639794f6969f0decb4e434f979630a44a38c29104a5724adc8761067a07449ca843d0572096417895bf1c8a4eb4ad08b4f113222441a783b916b6358467d956d0c4a06e40ae93eb18390d3e12c8e21070a0d3cae055c99852251cadf8c291e52109472293ad2b422d3c44b88fd2b9238841a695c2ab7330a472295b8ab8301140a74e45985257047228ae98eda1f043dd952f15d2348aae5c8551ae92ba642a8ae91ae957066148e450eee1f0cad0952f1a463ca4ae055c987a6570a722cc2904b210f4acd8b011c895716234834d0f825b3c756944e9c8b56fc61487c32b423914ae055c39e723b7424055c1993e2d6c5e5844d079a10949338b4eab7f54bc69155b9887a20d2adac7d72b4b169c6bec69b1af95686a97959d82e6348aacdc2b9067a0bcaaaec7892ab9563eafa81bcaafb19ccabe4b4f884a2d3c3398bc0ab17525c005947e9a2b5a741bd96b4967b2cf45d3837b0f8644bc0928d1482e305c48594b4f884a2f040f48ac1024a2d3aac0c673084a55f609281e8aaf3209461c80c30d621cdc5e7552f87ba594a1b8c825087a1a34b5a966106f60dc4a9781f8aae30494b5c556d979604946b055618d5a212442387891d5955763c796ceaab710f43e08773106955662048488aa93028c0f3547388662b02614cc2928e6118ca5d553fa18242ca9c8c433272151cea0f9472aa6f169c6be55258d525a92a8ac34d075d543e040862d037530a661494bba782348a75ec06b1d7926264c48830985352ec61455098d5e5406108807126f1051e21e8147016207c28f0d1c1218a0c2c8f050eda1820832820cf9f208203c487654fd8c8e192c2c740df9f3e3e3406f8ff4a9ef1cc44255435a86a525c17b54f18d4e1612a77c81523d9538e01e808ea9b71cc43f454d7801a035aa67c7832cd93ad6a6e8eb4a9830d3c20e4dd18d5e08446e89378a9774f041a18d22a9571e0c42454a580d6062aa51c73729ba1fa2a4dc3c5167951ce9e08d2507ba51caa40c03d05e130a621e848a84cb0994614547d86864dc2a39d3c12ca63492159c2b3055651ae036948ea8cf01b4acd544f84f60ec2a25c3cd23a5510605882f0a72f183c9cb543f82ba0e6aa1ec15904213ac63438eb0a8671a74a14542d90b63282a12cd4d183d502ea04818a93071ac42378982a8130d3c088837ea7131ac40618c3904224de43c187d102b203149c453fb818655c43c180c506254f563f1884aa74f2324453532588120d3c991d0c126f14b5e2208b00a4a3499c0f24f55a7f62f2a1f5c3eb09013c060ba81c89d6b1cdc3f84e898fa21e0c420417390aa05ca6e8c16d21812ba66e88f1282e7) (ReplayFast.packedGroup 6 0x4f521aec81b1cda39a415b81730142417cb0d90c501962fa45fc8bdf189a23f46ce843106b91eb63d987ad17951eceadc8c9e8f5b05cc66b8b8b193d1b463d687b30da12ede09487b506d52e7639986ee971723345ce84630d5a21243c18f2d1716115c60e4b9d9aea0adc4668c2918f6228c6a68c1c919b23346324b8b856e31ecaf348cd976e206c0b9834518be11bc35888cd172a2e2c5d382b7089a0f246ce91d311f64efc46588e3018a0c4c3c18eb30fa23aac1ed8b9d287a24c2755ceab07c923360b988cd19ad32b61e18cac919b233464f4e898792120263dc0a1112e313431b96be919b317c5db881b11990d76050842f03a65afc0f2863706b92336466844d1a4523360618783056e028463d96bf0c6e313446690df062531ee15b846f112a232c9fd4c5f976e58da1aec36306ba56541684431885210c25aac12302522d525dbc315087631ec0ed882508c24ec47bd8c5f0876118424580bf176e0a8c834881320cd317e2308c5f062931ee63d8c6499471e74b6587e898f72f2c18a8e891ede578c63d845519453dbe58f8f6f07c6327c050842f056e35d440f81d316b633ec0918349113a07927b7c43b29393a2618a846107ae317e21d8488989b10bc0e98897118e218c0f2835f86be0b4218ac3151ae530ee22d869d0682117c13a83d7187622a44c784870802100c1d88e89064d0c5618a8bca98770f5c1a0845b0d3a286c10180c502b23dbc626431598ca4f0418a8c3b283e4fa464f833518bd39de05f907698770c5461d8e769edf10446d64c3b9a460f5ca158f6f1876327a7b7d5c5183939de18a95bf193e50641eb8c3a8b17162c44c4315862a52ea621c44b1b3902661908098862b0c546b94431912a226c47688c927350c566218bcb18ca0c5461d8e77113223744488895119610c464f8335056e2c7c3d8941f0d6250ac06193831ada1e0c5ad83cb024618641b581b907e205647b78312a7370fdc1ad82d0988731940b98cd727d60c54246833119f60d2462180c3277e1e0c0628bcb1cee327c44a82b708a2599a621cc9f2bc60adc5e58431103a074c44e8e7698770d042464b8587960efc59a4315963e4fac1dc83e307ae2f2c18a8431014239dc44d88991192237464f8b5b066a0adc09182d719f620bc9cd4b1f82e6335a18ac173170a310c61d8b1f0856565c09183490f6253e2188c31507e60c42ad0c70d05e930c622b8c30ab2f19e4acb559d885619cc09481e8ab2f389c73b8b1e9cf7114c73d556d82c61a6c1cd9647040554de00a82c0aa431c243e454f9a7a20daa4c3c98710d6389a4c4c679086626245eb4d59803e004405d4d1588823454244417382e63564a2554ed81ca3f12a4dcb5b286635d2a25d3e92c6d35661ee8d58a85b1c4428f4eaf8f163aba844d08710264222a12c00b029d4e4e026837ea6b3005400580bca6ab008400980b8a5a3097c96853258d3a116c101532388821f0c342883a9437116c50d4f39a77e11ac245831f01853b5e79c8ed6a4e3119483cc43520830f442444f399e72526a7f5d4c928893b5e79c8ce29ab305cc21a90da98b71b9436e87ec84ef09dc1944793905653e23c6c78d0f261bba0bfc17f02f6009a59ec0bf2cf5290e4148ed6869f01146ac417382e60f4c1a7932314864f340b98feb20820d1482f8bb70d12110441b9041069e0d140b98feb20f24c8c52193cd07721f0c59e8edd24e223f444b93931795290e0b993231a2a05cc820834f26460d147f580bf14863f14344853108820d64a0b88370abe156c1bc91d523b246b4018870509e24d6412b4a43869e02fc0b9904120f2316c99183451fd60a9c01e91dd296202e49df8015003e008404b808f0d5a166c521955d23c620348ed5323a08252ea4b5c68312d548be231937098b70d3c8208345208241e4917834f02e63fac68a8c5b017e2edc82f4c5b9a2a110434488372b962cf25dbcbb7170a028c62d409981324d52917d041283141e61f08172a0830f740b94feb87ba206a06fc0df2082036407290789eff1a340ec96612af21d4c0614f7b8d12505c3b59578976f02845db4f799d7a023a777c68b087e3dfa749c79d27861f1a746c7d72c0d39c62d886629a4f1a34412843f03b21184b4e96d5276204dc643c6af273a4c8a618d373119607fc186815904d20eba585c8a50b1722440dc45899be610fc0ec868b2b5e25143c08eef1cb10dce3d5811f2d710b562c585890a5a58ca169c6a7148505ce169834f068a2c2c16a96b52cc230c4413881b087e07649e695971a4605ccb4e91d306e6439479c4b0ba7822c2a624c37f0e2e0e0a618c2d31862572c6934c3190aa2c2e1698d22930b1abc99248f588620b5c4c2883090cf0d34746481b98622c2c64342d385aa10fc0ec88f5104a1a34b5a82d308c64ec441295212b990b4e16a843f293a30741a78c9f2b7223d416a96b50f761eacb30870f0ec21a349c78947104a10fca4e81d918ca39c49d882d3069a53b4acb8757058207e400a80210dde09eca8a83b10fca5282169cc29056e2d6c0658c4919f6228c45388a5118e233c44888e710ce0c341348d75078a057415b87d52ada206c1cd81bb0e8a0fa403e82d3055d39c65ad80cb08ba33ec0ae83c5279a431c8ba8071292d33fe34d860f2a6d23d616a843f2cfe23d2634d42b18f523d616a843f293a)) (q (ReplayFast.packedGroup 6 0x10e42318343284e026420e87a5091244fe1eb83dd06ad228642588a10ddd42b603494d7011d3dfe08b841c9ef735d489f4f63803a0d4c85643a5825e0e945ef8455119a52ea5e5c25b2881233623781d9104e111c9d88f7e875302c409d81f0874b0e9422a846f025e076441383a908864ec47bf94ba87530e944668454822f0ea408b43a588aa04bc21c949d07ba0c8661c8439293a11bc3588211074a4efc06181d9104e045c20e8343013104be097832117953d56a218f9101e63fd24ebc9d704622a62190c32127aa1152794c7b702523ed2762d05f1f8a03648624d75803a005c06b4d73a73a3b1433148a19142008406b4d658b0615e428c4d238d5a15c4a13432186422f2c0974bf985560aa4046874c919b23341a2439f83b6209c9d88f7a86430e7c22a8321025e2c541f18e04910b490c409924486431154231839f0876209c0ed8c3901861ac470293bf04220c8404c841d1dba045e08b888486430c845fc439f873e52ea64fc3e104be02241544bcb9a4608c45e548858f4a0d5a1cfc39f08aa118cb428cd71ae631941cf812f07c612341a08331085a207422a8bcb28a2327c0e980c30d624efc15b8783270603144428cfa983b114cab6439fa83a04ba190c827073e0e9420e832114712fe6413839f074a359222ac4551ae92e9e1f1848896ab10ac5aa445588aa58da5aac6732bf924c61f1965288ab24c421d881f16aa2e9c8c28cfb08aa0f8c21d918519f61234244833108c2117ca288c1d193e598471593cd2d4207543b08c65013e335c15b8429069257425d3d49116b608ac5808bca83e71a2c09d81f296e32e9c118822516e12e9e5d3821917f13bde357943c9dbb0f74b384e6988863bda6a9ce2b17bd353623095b099b311646a641f3816607ca656c2eb068932663438d06992b4d64a714171a18205c40134c918e7a514a638c593021531a609396b8981f303ca194c67914a239c5c24c2990c6228a607c8a511ce1f545c24863856e10a44314bdf8872524a5c2c349077a50fa5aac93116aa58dc097844717be0d0cb11963102e6335c6ba8b8518512f7e2238c0f17be117c1a0848707720f8c6ba8c2982e6335c60e8cfb16b6526c1a4845b0faa0574b244bdf981e2f7c6ba4c0f888e21425f4c3bd06d52f7e0b98cd719f60d2440f817318ca327c7968cd7183a10a415b8c29143607546334b95ad3a5b540a94b55825e24c4b1b8b01acc25ad4223882503b21184a4e93cd2d3a122c1eb8113131f0d041a18b5c90a311741eb84888d231abc0ec93b10d16251429393a1190d02d612d80b4825f04bc9f48850862b111420e412fa8320c540978445297504be0978bca8b9b15e49df412f825e0c540b995790b9a1a446388337131e216c5808cd8931f05cc6388be9019643145ca93b68d2355e479488510b9a53e4abc831516023d545ef84250d211736abc8851062a05cc2e68cd7084a4f044c78f63113224b46488677079235843428c9502521ed446f9399069231a464c498fa7823584342898f084a113419b889711fa3a2258fc073292d237e21588de825f2f2c0b98cd70b9a04bc19894191eaa348a46fce692b3904be0b98cd710a250640978331085617346918bdf0d233a2421588fb11fa4dcc44b8ac11ec6263c60780cb1d5207fc1028d5302b21a44671484b803e006406b45c988d21ab49e98789109504be5e58b1f10a21ac423794f9062a0cc4a0c8173085655e42e48edd025e17346568cfb09020d2447d88fd11c6225c560821102b205d49c0839a8b9b0c5458094f8825f10ac358846f03b6209c0b993bf042205642e695c319f623f446f87d10fae3acc2bf889708562b044c78685025d173623786b12a02076c41393ad0d1232b41f285271e32198c48485cd16aa44c22e4cc9f089a17226b0c46f104e076c9d8941f27c1172621583310792120447e88972b3a2b046b085c91aad55e6a0c8d228b9311bc41381db0b9153e6a0c94ba8d9b10dc366544b877a0e6aa0fc76d2af1506642893d506292e2e2318b8aa7f71144b0253d5886e0d0ca8f53d1a7a2389a9e9c6ad0dde3ab43c7884a99c71f8ca6a4cb7808a053205ac0b505e121464289636995b338c6568cb699c70f241df8ce29f770d541d84ccb8a1a023a5cacb950146332a6bbc01d001e02ea62fc01d01752146428960b062921466ba8bcb193e214462f83151aee30a46a688a3112e05cc5e08d57158210ac66b4d7798be30725e0c4451601263e215959d1781214662f831510a2507c6bb4851993e3eec428898e9f7705cc4268cd8931f2f2c61481d3085621346928c1f086e0d0c34e8d4d1146229445488e7131e3eecb118cfc9f77207c1a483bf0faa218c7dd8840a76f562c82f45c9a762172262fcc5f2c6d3d5667d83bb1ea94e6e12182450555474e7948d229cd304a4a7c45c983b6209435786890a4e198c9ce93ad0eee16b42e48e6927a517362e681509edf10dc1a196229d5700f405d4e69816a02bc0bf90ec99e71b4c3cb4c7b88c24eda188c2690621317e18a8c4d868611845c5c437091524c6a0f8d7291bf23ec47e88e3112e24c4679435d82be06e218ac35d062a512a466c0c3063e4efa40dc34108be59523d9c79d0fd10c561ae831508761eb2090c685106d043e090810e8f5b117c46f435d98ca327c46687ad068a0d745e5443188d2) (q (ReplayFast.packedGroup 6 0x103c20a82430fa20ec459186ef0e2e1fe47ba4e3d85fe160c70a4b239d960e4420c840f0e720c9c7b9830118ee133c0468c7916463d842f381af1cae241c71e553189363b2c783882b0832197c414841b0caa103c326841504861c642848c910dde3ddc1d8873907220c9c7b9830118ed3df6415865f0836195432682432dce126c7be871919225bd27becf7d1d763bf439091449efb126c415865f1052106c32a864d04863df464886ef0e7254c44018f30aa6354c44018f809efb1c4c38b8f7d0e425bee4078ed29efb49a44078f7cadcf5b9cb7d88151dfe3aec77e86f71c7e3c0c2bc956f1c055bf638f87211d855bee41588290486126438c86ef0e6e5bd2b7ccebb2def200c76a56f5ade25bce40c88011e215bc678296ed90063db2b73d6e72dd73bfcb74c8191e755b9eb7388151e195b9eacf96e69ecb3d943948f4eadcf3aec40c8ec8adcb3cfc79384df1b5d5b8e39681d726fe0ddab70c43b106d5b7e1649448adb35b6426e84e7211d5b6684684f3212d41ce1649072adaf1c549bb56c3887207c2b60c72f0e760ab2b59c0650bd213221d0c72107415aa6092858b2af95a961188ac0ad171a942308210ad070574a1483bd1615104e209840d075d22e6033830129b222e419d568180d2023aa37c72d28dd59e6a2684c8ace70ffc200952b00f60ebab38d52b039959be63087651a9d599e2cb85951a61599621a95e3090d59665ab8b5b0c362d22a12c0172849595e21b9616acab102c2435653886a578c244564b83ce59269ed86c0ac8f10ec41a53778cf64ddab1fce2729f634f2b1cc59f287135ce23586b1277e08440b680cc891f149c35881db104a123c0618c390ee21dac3c78d72ac6711b4422475f8ed61d7ab0dc7710f7e20eaae4c69b2b91552633b954887f7016c1fd45dd805e17723c0c1d90f0157f611095fc840f114c103560788725272747c2bf1d1d38be33d8dc293ff10ac7174417882e07443b0840505ed234646889feac0b19fcb3c55dd80765772a0ec4292cb14f3e03893cea71b05b49c64dcb885e372a945c0792d0509963848264a2374044277902ea1d34a2c874911b060243ba945d28b283a49ca0a7c01d029d306e21781ea825b003c005812c8d2b1a5434b8693183557f62278d3c80ef01dca5040d1819603427c8c0df01c603740758f90abeb1a9c2ff4f8581fa03dc7c253a58ca24e92a7cc07909a9535e00a800b01711d063a086ee9d8b3b14a6b8f9901de40f2a42c04909693b362af8ecca19b5214a7c8f9901fa4332adfd5b9202256fc81755ed8da61352af3c4411075578e20483ff0701575e00e800f0179419629d9064abab04540a755c38486570aae8c68d1075573632a865f0b093ac621f8eb08b570d442d555cb89ee4c42433c1db10cd571679e9364ab7356e498a84df265d570e12382f2ab8356e480895bf89ba4072adcc4eb09ee4c1a687c6690cce343aacbc80d23b956563b081d0aaf3501c25894150e2a0e126dec68d279a024c6de5443824a06e2a1ec7d517353d5622096cf10753b6e76d8f55288603d407f8f8c9db750f476d427f84fe17f25b2c0a316c955b61a68469075d547e02184b4a9f3521407180eb1f9953b63e283808b571ef42d5400d801a002c06b51b98d5a3acc237952b04212da649585be962319ac33686671789289e8dc92ee84774ca49a184eb204d08a61148a2704522c441178b68845308ec1144a278446289a766c7111d99535e07180dd1f152d4e3158b52a937050c1015485a18a53b48ec5453814a02845b54b538c222d4a872c827069a4392a28c96711c151060df8210a87f1c543e3543da87a41940778fcca87b03dc07e8f8a9db7476476d8fc4a83f184430e8d1296fb028c5be51cd8b52341c2b485fe9e1310fc0ec93b11e12107285ec3e121790c0e18182ff23994a2e18182ff2515507618592c6a8331b7c36987c69aa341ec1679242967718ac59d4c138cd619a43338d50980b30143108c129677187459d53a58cb2163a7a2c3830f3a31266248f4496a718745a951d38d2617aa103c69b02c6081a868c6eb0db21f321cfc46f073d123e34286ad091e20cc9f0883907fe1e3c4244f2d88ae34f276bd6b52cae5982715c3b909112d763428839106d237e3da88de88ab18640af8b0b1a790c861908bde83eb0764715412f83ea0cc4097845527d2474c21c951e874b10e4b2a41f5a1a22d741d2812f283a506476b96a1074a2d74868941d025e5064b5a96610e1e076422a86ad0d1a4fa40fa88430f121e3c9d28f2d21ea1ff487753a58afe1e7c45041f59dae1c3c223879d03ea1f3276bd4851dae05cc9d2541d88aa1ab409781d9104e11a442388490fc21e24a0c84470d1a4ec45e75419a97643465ae812f0872547c22a4e2b8d1a2f3a633c45318cd2d765ae812f21a2115471593e906892d7609790d12d6a59842238455104e118c5ae8488a7a70f140dd4b5d86820d0c22381d907ae5a749e6811316b94f062318edca1a352ec8688455276f118cb5b50d1a1a24fa422a53598e2e1f22868d0d126b20f8ca5d4e338d0e38ca9acc12f08aa4e04a5d425180620942868d4bb26b20e949db82a329223cb48688813219d4ede22a812f270310e4b3f52eda5da202c9a25101a202202c40b911ca20343ec4049100a6b352ec22a83a50d5a35d409781d9104e) (ReplayFast.packedGroup 6 0xa6cb7a803480030a6c00084d704da54ac01a96f104da000426b829b2a565bcc01a426d852e0a1414d8001006a09b420a840f0762135c20c8407094a1c642868eff1dbe3b0c7a58f3b072213e479a872912ee121473e8f4305ee377423c82cb1881143627396f084db129437d826d1dbe139c77344a5894a13742738f22894b3cec2798f1484db1b4c39b96eb0832103c19384d7080e137427384e31d923c147a78f671e460c0439489771eca121474382f71bc611e41658c2a806b000414d8297050a0a7c4138f071d963bac01a8f3f00ce1cb4252838b07223ddc13687371ee6536446089152b461faa252ceeb1e0e101c2078825104e12942428e8b08f2339c4268ce8894b3b2c79f8419081e10541d8826d0fca1cdc1938f731dd60c047838407081e12147458479190a18547b0426d8df63c9c26d8f60806b0a5c14f8eeb050a3b2c14d826d006a3b2c7838e57071e105420783af083214342c18327094914367658f071cae0e3c20a840f075e106435e426d853e0a14765829b1e0e000426b82970832103c20a952b1eee0ec41c8826d0a1a1af619284a59dd63c1c203840f09491436136829f050a3b2c14d8f070002135ca958f770722105420783b1052e3bac20c84070b060c9c252c4851d1611e463a426d852e0a7c77582851d9600d618084a480030a7c000803504da3cfa01ac001053e00d4142957f1d9509b6000829f006a4df414d8f07050a3b2c14b8eeb0a1a395c41488270d7a385417f805f03ae09b4a3b871b07161c047bb46bd853e0a1414b829b00023baca98849b006a4df47838ecb1056106432f841b0caa103c32682430b060c9c7b98727060209bc35e839119223dda35ecf271ec2193432d87171eea17542db8c968a1b018c4a9838f29b23cfc13684a59c7a3dca000c035289a4df414d8297050a103c20a8b231efa25749ef8001075e14343909259094a018cac694d91c063c3478295350b063bfa252c8290caa209c32d8e4d1bea395435e8e61094a39442ff80670fe2536439b8e5c894b20ac32f841b0caa1934121849b0e7a324437d87130e2e393c72d8e5f094a15cc72946bd9caa0e44a8c826f1ca20c042c18e5c8a1b0a140008035289a391c28696fd1d860194262450d80020a14723829b1d76105420783af0caa196c286873d1daa3b2430085e70726560c0468cea8a1b126c415882904861bbc38b96fa89831fa476a4001850a0a5c14d8b231efa25749ef80010e361c8428696fc80030a5c14d803516464df441488270002130492c827307161af4362873d0e0317ec3f846c5a89a4df4a6c827307161b1441488270e021fc439b94711e8d1c062f084c72dd11b1641488271e1a1cdc3f885e10bf6131c77f46bd806a4df4a6c829b0d7a380c78685832afe3bfa35ec03526fa5364a2694771c3e3e042c194711e9513060008285006a513426084c51d851306142829b1d760a5c5918f7d12ba4f7c26096f68a1b0a1424d8041105620a4326865b04861bec3778ebf0e2e098476987011c5206fc08894a88983126c415865f0836195432682430e7a54ac64886fb1d92143438987171d7e3b1c76784a51da5000614f8285052e0a6c01a8b231efa25749ef937d1056197c414841b0caa1934413824300021af4260849b0e7a17eca958c910df61fc4286871707161b147648ebf28aa3b4a362d25904de0c043628e111c0e515470e46c59aca3a4407f8f5889831af40008285052e0a6c01a8b231efa25749ef937d0982019c70588b712020c047a387370df63c542bc8b1b0d8a14c491a93b31e86377417794cc9203019c4c68407081e121463b8479164a06d479d48b78832103c19387370df63c5437b84a91e7616d448094551c6a3d240df88b689830a1414d898d0d7a000414b803516463df44af88d512ba4f7ca2680410832103c1218ec300c237fc26082fd064e1cdc37d8ebf163614c463b8479067603cc16194cd1b9d13066418ec3131a101c207848518ee11e454580611bfe01ac6468d750982061a646c0611bfe20a441396cd02f6430437087e699073b0c4c68407081e121463b84791cce2cfc545c40f011a35145458dd0964b320c0468b248d7b0a1414d86bd1919382e92c80671c1532364c68c8d2ded399e0d38e29120e13062f084c0991b019c4018f4a98ef39f40338e66931b3bfc0338eba8d8b3b1c0338f348d7b0a1414d86bd131a1b1459acc8d1e211b161c888191ed91af6142829b052e00d4591937d0d7a5be492c8e1f1006380a35ec415081e0a1414d83b1052e00d49be84190d8a09bc75d96ef0d7a31da362c285052e0a6c59186c51daa0c042c18f808d8b0a6c64646bd9d921954326808d0a1a3b1c73386c50d7a06d459a4c8d90062004782403585360a5c14f80351dd62c8e76c88191dcd00d64ad890305360a1414f8f7d1e0e3b2c01a8f3f164654647b04b23853e0a1414d895b1efa240c01a8f3f1646285c7654b23853e3ddc01a8f3f050a3b2c414882706023dcc2ef838b27751bee41588290486126438c86ee894b1bec2db8535094900d614f82851d960a6c14b882b0832197c20d8655081e193432d8243093654c47938b231eee324437887130e2e09747b085d51ee23dd42db9455094a00d429885351bce3d4ca66850d064a385417f8c8c96470a7c14282970536126c783882b1052)))) (q (q (ReplayFast.packedGroup 6 0x38e21c7c829104a4d621c4c389036e3c8a1c4c8071e5e13ac38f805b098a245c48a887912c2020c7129269005a37647958e3106fa1e82193c73f0fcd0b9e025917085cb20a44139610806b000417382e5006a201c6dd4035864e00d21bcc6f709ee53fa173c035105220941738035052a0b941bc838901f23a521c4c80705c90de619388071de50c9e414882505cf0de49ac42e5806a0a740008daf052a059e77580f91d1500d6173838902ce00d44158829104e090c172832709361bbc38b8f75071e17ec3f3438f8ff23dda193c2e707120b9437d8ecb00023cfcb72841b071d0b96193838905ce3b2c00082b1006a1b84369838f0e7a1cdc1728de701da3a2a172cf731e7e000402382e504ce11e470a851d09ae1394b7289771ea511e61728047080e1934121807101265714a58438f87120b9c0b387ff1eed0b9e1938167081e105414c82e70e621d2439783b1071e101c207848719da0f0c684438f882a103c1d882430e1a0e3c32a865b08f23d2c2fe895688f313a43ff8f6c85cf090c386838f05320c9c0b38035000220ac41486fb0dde0b9c78a80310e0220a4412882708f21f9c3f481790a1a3cea23ccec31e9654144608877137a3cea173c47909be13043ff8ef91daa0b9cacf8f80898311e426f8829104a209c3f387e90bc205e41c584c11d9214360db89b5109a26c2260d56928dd11e641488271d7e1cb43ff8f310fce1fa42f0838b0e0253cca6f8ef0864f0e240b38001048636bc14c870d071e368c19386fb08f10c9e6c9872d00ce365c20c840f104e1054398872f076236fc1938db728ee0e4418088c112022454ad14479871e368c6c987ff1b7e1c0420dc72d00ce20a441387e727ee1fa21c7c82b1052126c5ce4389902a059e0b38efd071e3bfc37d873307123c1a1c7c1671dfa1bec0008d9b09760e2478382990e621cbc76c8f110d7a230448a94f51e090e264098f0482cf3aec0b38eff07123c1c37b80011b36137c396805928e90e260008d9b02ce3bfc26f8ebb05323b641c7872f07110e3e76c8ebb05ce0e26acf8f0c85cf20ac413879705fa285a0b3c82b1052090c24d81671e0e1c345ce41679d7600d40008d9b02ce3c44395849b09ee0b9c39c8f0d228a256c9be8e1b1c0639cc07d85731e050b9e415882904861bbc130838882cf20a441385fb0e7a1f9a01ac001006a0a640b38d9b1d763c1c72680590e420b9c788838f08363bf48a2896110ee0e4c0d08f04883700046cd82991e0e0e3c02c882b0cbe106c32a864d0486126438c8c911dfe551c0008d9b05323c1c1c78829104a1304787847904b24d62260c7210de911e632a824309321934415865f08361c646488eff2b8e38b401687851e090e3e27b84eb1dfa3bfc39e86fa85cf00040b38d9b1d760164726803505323c1c44588c110ee0b9c1c787f51e1e571c716802d23510e2641488250fea4d6478742e7806a0a640b38f070002366c1738f0b07120e3e27f8f0487131bcc75d8e4d11164df44ad87210e8d059e3ff80350532105420783af000220a44138167071258446df4389893620ac32f841b0caa193412183891d96391c76a8057033e1cf464886fb0e2e3afc76983931d920e3c439438980b20e2439e8f771cc215740cf88c110ee11e427f8f6c872713dc99f438980b2126c4158829104e090c37d86ef0e2e0e2428687f110521954413865b0fd218021c4c3891cae3c9c7ba819f0062020c4398f61071f4f7c700438987123c9c27a8f60871313fc27b8f2282cf00d414c8415081e0ebc00083930df61c047dc8829104e059c3f48dbe82cf0e240b384c0871320a441387e91cc1059e1c7819f02ce254c2ae8f3e82cf20a441388bf11820e2443b81670106178401887f11e611306414882709810e4e0008fb9006a0a6420a840f075e209c38d83931d96364c7238ec31daa13ac3628871289a544426346c5833e13ac71280831b9e00b41728e292b8e5bea1c9c0011f7200d414c83930e6e3ddc6df8e611e9613ac2ae819f118221dc23cce250106203c6f8802d1f060b94ae38e42872700d414c8415081e0ebc3628742806b105420783af0002106432a8825104e196c1588035116e1c6c3978733064e181c1c98f111daa3be47308f81071e0c0463f884d19010e4e7dc840f082a0ebc23c839312af10642078327104e3b7c7618f4707220c0448043938832103c19389571c8e0e4c2f48cf892af209ca3b839111822454b598e5d12020c04725490198f21f4c64044798832103c1938415075e3b6475d8e4d1dfe3c341cb85e908f122de1218415081e0ebc00082b10e1a00d441588290df61bbc32a865b0936181c20a840f075e240445b895712be36fc7a584df1e61257e413895f07220e5c72649579b263b0c26f8ebe9203126c20a840f075e101c26b8901090e255c75c8e471daa11ec1c98a7092af195432d849b0c0e209c4ab839112bf2a243e98a7692af39841c78a7e92033aec7268eff12ae3c4245bc6550cb6126c3038415081e0ebc4138a73155e2aec3ec8f111daa0e3c73047018e0236ac79d84df1e451c063808d9f09d23c52380c4db09ea368a01ac829104e536a000c829081e209c20a8285053600041d780352c22105420783af0d8b1954413865b0bfe1faa35ecebb1e1a2634a6c450d901e3e0a23cc30118f109b6b5e8b70806b) (q (ReplayFast.packedGroup 6 0x56da0fec1fd00c2127c0fe80612c5219ec3108a94894b117ca2d449f8c4e2a721c6c2a70e7d07f6030873f093607f415082a7071a136c27992b508fe48221c6c49b09320e3427392a308fe47da1c6d2a908fe47f2182c6a505f31a0436341fd80c21cfc24d81fd050a0a9417c929508fe47a217cc285054a126426d929308fe479a142c499050a136c27392da850b126c24c92e509e64b520fec47b08fa07f4142849b05f213cc90442f9893612648fb42858932136c27391fc83fb126415281fd09b647520fec49b23ad041633f94c280c3126445f80610df6203a030c6fb00c10356164837680c3035445f873f09ae1b6424d801b00261264010808f020a13748838061058607f492e829704ce4a9c06e96d9017a56b49aa41fd80c20b0c2ab8499117e041426e931701aa441c252849b13821cfc009849d093e008416482cf254e5b6414580bd25021564331857526321d44185950d2a4e3832030c8bf0932035408284dd220e018438f801309ae006c39f808f050a49740fe8949115a513426488bf0932137439f85e105f24c742f491970386200c96c41fd8932441c01b915f037e465c85991fb03fa282a142c8bf09ba1c7c00984d700361cfc047849905360a5c14292d9254e4a0417f81d7145e22f485e88d50e02298a17cc49905f24a04147895685f322b49be86e10dd654f4a79410581aa129424c849b1382155c45f873f0dc2009400d86eb262a44649a580610dfa041496182a1052e0a2c979926b251200ec39682f9289222b49be944d2b1a53cca3b84c923460e2c9a885e1031e4efc3f842f989324c5401d86fd0026127424f802105860b3c85080bd0a6215643318575269a0c2c70688bb27be501425582572b7a16d41ac90d1269d041606a911901ce487a06ac2f901aa15e49a640d58aae0be49a58751117e1c9439f801b00420e3455180d501ae0bf41a08787258625cc37a88d725120cec14288b681ab0be400984d700361cfc047838d15460f8c979855726963d6c7af80c50b2201f4370857701aa4e0c52493f514fe11449448301060a4b0c14b810524d50e3639f855705f24d2c3a8801309ae006c04784a50932126c4e088bf071a1b9c06a8a7f14920cdc96182a107864bca373ca0b044a487a1c6c725003600842bb939d071a035c17e82750f0e4a244b980672aa50e3637386e10db21bacb0f85a31e261a24184c85d15e90be600984d700361cfc04780c5094a126424d89c10aae164445f807d004213747908f1d262e1cac06b85770af24e7498c8a49122a4a04180830506124a9c150829725b24974082834515460f0c53f961f185e168c20084110ab20be2082d383068629fc517838d059e0b34476887d02092456370801b27064fd2395c8bf09ba1264395857926311cae17e8557093222fc26e93170e3e1cfc3a8872b2502019c4f5472b89324c5c147828b050a09d496c92a724ba29fc1648a2f2b3610dc21e8aa30776298a380c3c906751bd639287008aaf135c2ab855b0e55155e24e895f0aae127c3b089150e7e1bd44bb86630aee1bec850911901b6487a4c6c5e920ad25de37386d9104a101c20c80011ec21dec15282f08deb257c2ab88bf0936126426e96d90dea15dc88380db23f5257e26b872a92af205496c44a5893612642528f60922b1cfc24d849913820a940e8472b8e56168a45fc73f093622fc943828f25c60a4c48a48bf893622fc39f84d70036004c047895f25c6255c13486e10db20cc45fc495f89360a841f192b3240e11fc5514957a5660a9448ac815265d22fe39f829f0536126c997881525c522de93582c92695222e16390a2901f203c98884dd2685203e27184d926291cfe24c849b0e7e1bec3fad5b909d213fc27a93088e87136c27390128e7f1b6437084d70e7e126424d95c10e9a40ba39fc6d90dc2135c24d874309b61cfa3a1c4990936135c37086d9201a4044273874d20251d06279901e8e7f13cc3a6901e8e571b9c36c96290cfe1de238dc57920651c668d991f48deb126437a470180ce0c04a9494d88df7135c37086d90e991bde1a6843d2ca11bd67918f1f27391bce29c91fe8007078c0d380028d8b4b2c2f491888d7b1b4c36e877c84df0e44180826e8bb3015c2ec465ba6fa5134a3082728bb300bc0cf80828b7716ec2ec8fcf01c6433a2ecc0f901ce3e8a2ddd0ef1fee03848ed45b7887236e22aec537143d14768bd86bb22f1143628691770bce4842286c5e50bc645fa262c4c5226616dc89d44c58b7616e490044c38bae59142ec44c18dfe5b7a23cc6f91c7d106e3a98cf30ef10fee33f96e0874301641d0439380c254e21c7c38b0bc2241a1c4d3dd0d810a0e02d802d0356020a12fc2390d81059e4818035a89a3702000c16704be00d41408edf071e00020b3c001006a0a0c140828704860e2438b8167072603e474a880f1ce50e4e76c880f1de50e3e07c8e7c871320ac414849b0e81097e12f8001800200d41438daf050620546cd425f84be00d4140828702cd0de6261808284bf00d412f86fb0e7e0de440c96ec86f300d412f86fb0e7e0a0c59a425f89d61c7c01a82830502201c1bc8ed91dfa3c3c1c7825f04b24514018895d27be2c6c29880ef01c637543f78e0286f3201c1c483fb1ed6016c41488250e2e0e3c1be841b072621cc9ef87c70b6a0de220dc3fb0356) (ReplayFast.packedGroup 6 0x4ec272ed3eb0689396e3d88af0946328643d88a309caf0a847c549ad93361ec44d649bb9432265c09189ba9cab294c42d8a64858f394c8dd82c723bd394e16782cb2359394673182cf0219393e53287b515ad39361ff83ae95471ebc52b47f98692512a1aacc7528210d4e3ef8de68657119415c832b03b2110c20e835306aa2a8c05580b1004d037e06f8f911f0a3e8407790428fef1fe497a87f725fd1fe63fc880526a50c961958c2f0649392e3a1900c9c93005400580ba86cf1a9c26583669c8f118435295012d1637ac0ed8825087637849f284892a1625ca721c163077e1f5c22993869c7f1834ada4383869a0f541c14e3d903a19c44784e3ba3ea47b440091ee9c6b216c6724cfb88d6559a3afc2bf0ebd29ee71a8cfb14f638e642f8ce49c6b29ec67296871c6321546814e2d8e12238270fc45f06824dc26f1c591287129ee70f868d14f658a467d4a7b94f62fcc1138e1f279a027cb4e811f0d2e5ad43d596610ec210e44298d0308c63814b1d848b1a2a378c1dc8c45066232bca0e88a29c5336bc4234e1f9a0238a4b438e1e9c53216467d4e1f909a340a53dca7b1c0e33ec5808e1d90b23402703c4390d0250bc70393649c37214c6814e158f6a170a708c7df0fb61bba705c94719ed381eb458dbb1bd5380e0508b4f2d911a4623086909c03132cafa4aa385720c949d78aa305e137fe31283cd2d5137d63518463108d37c610f8cd89bcf1aa44214de381a237769f48c7c9bb319fc3634b0b8442113c48acb0b040507a648a81e89bab110441b4dd18996161a6e7c6a30cfe211c6d7884892af19cc094895699ff057c67f4d7f8f1e1e2437742ed805e01646bf827285c30b84176841c9b7f1cc43d286ee9b77024c02280129b734de41ff81f69b6f19fc352844726ca50bcb6a95670422024c0094daf8e6e4f843a981569b571d4c39c86ee9b47487486a80e51fb1367e080936703d5366e10c94729b2f1a7caaf47238d2e526c360426f8e4609ba6c9c7ed21ca1f9a6c5c0491d9a12e438a883a8027004c9bd45b7802616da6b9c0131ae5123e009848e9acb004c7aa4cf380263c225aec01316b933ae0098f3c82ff004c0bf4171802605c2673c01321c1172600985c89923004ca9f478d80261e32646c0131d5d3216009955c8b13004c2c442d580260b52641c01321d932060098dd0930b004c4c24c7f8026558263cc0132181033600980cc98ef004c7764c7580263ab2620c0131b7130be0098e3a985b004c6c54c2b80265b4a09ac0130269307600996ce8273004c09c4b9d802659025b8c013279d2cd6009947a9073004c41c4635802618d20abc01302ad1bbe00986ee804f004c0134b2589e258624bbc43512ed0bae17587ee8c0b010c037850909aa181448484b4964700d44384b1b808612ca57dc02f00ae020a4e5c111037e00fc4e54af599b630f43b28ccc95ab0bf48814a358e5a019c51a4ac7acf222b255dc03f00d606fc0474ab58da61f9a557d6972c4a331208ac11527420ffc9b245d58b5217520f3c12503cd07b621980a703d92a8e00987131c7525be007896e871b17a49034013871a004a54ec92d1241126e35188428027004c24d4a9588d2212200dc0c500352a2e358942693d711744f54a8987a2448a53fc45f067e4f22181d1d124620c2c86a401b86064782009c38d025e004cb36801a94ef0f447024a73823e07a2505c42f2af927ae1e895ce93bf116c69e49739c321072380c46310891bae21c95988613106418446e7880e122a347c15303f1161630f86e68aaf0f7ca4e44a58a6e14d4835449b8b0a04ba24cc3431c9112168fc9065242d0c2600082f2840b0494aa4406190d20812012c33f0949004e009838d025e006e4298afa80270e3409780130036089c505401380360e3409788270d62004c4f5823313bd004e9df8061003615e423786b1071a04bc24d84990a36146404682a5054e004c3808309004310e4242401392e611bc1c6812f004a004c3758499290638149b8868f029a54842ed401b80c200842cd8021003629fc909401b871a04bc24d84990b22155c28d8519054a0a9c00d89730d1212341844557871a29cc09740218aae0e34010812e8aaf29dc2ab857914ff209c3568e7f273a0e3453f812e8aaf1e5453b838d025e1ab49df88270aae37dc9ce8a7f90b2187456a868515e929de3ca92130af24efc2ab90ce8b0b217c551449d8cda287a184c3091545006e2c8801a80431654563401b8d5a126c00d849d0042515c2c24a738b2e2ad2538d57d024a563a531c44527c125ce0ed8972943f08bc50f4a498cda08cc9464a2f824e5a0a50fc6c127b627fa0a1c1430d8127ae0ec868b2739270622b963e936b048c0dc49b1a6e603424bbd1ab090d25ce41394f692bf19cc3da939892af567448ad63d0b85235e2629134917f0f7424648b7888e07e2407c46f2d891fc649185408e7f0d241df87d718391cae34285d68e0320940ec868d27391bf66168e208df70d341e8845d075d1bd691291ed06ca46da373c22f024a592a370c2330d811b6685285bd2a911b1636280ed01f241f2362cff901e63e522bac5790d95155e50580cb14910e36365859f00c3018455a42858a1a45ea0fec6c52565018600d801309ae1cfc04781fd0e7e0184152838d0919018603081fd07c6205c142449f88c2))) (q (ReplayFast.packedGroup 6 0x2b0e3548ac293e7194c4f942e180020b82472c45311c9079e33981e683db19dc0f6495f8252257a3a1c4e90e852b0e0bc8ce294631a5c5184a9f8cf658e2124c2491b7d2a2672f8db6950b08b4ac045d588ba2a22173c67b0ba907060e082e68727138c1c94a818d12586a534c4252d49299638494ae940f102c5034a5b94f62e7a184c4070611295e0008d8e94a300047514a4f88a24e22525d5011e3123fe4128bce91a323fc46841f5904a07d2523c1db190d28961f48a24947b10ecb024a3b83ba3d8a16ac6a705a928de1e28e8c86e307641b84a31844e3902132c70704c90e9622e83a4943b114c5c24a19888a3582508c3e125a126161248984941b11a463f4a07883231da3afc6a928261d7c70849ef8d52384442349e98d52275e21d8463135926de2d48e00935b38a4a134795aa5a1e543af8c7493330cd44cc49a39be60c824cece67072e27da4cdc2470492209c231841c862b209418a48b7909a2bda425c397153d18fe3b0966081af58b44cd863f1cbe035c23789ee81af58b431f93cd025e027c72f899b134622dc23680d726de267450640d7933618fc9e68a111cbe22dc2368cad109658b44d180d713da431231fc63f133658b49f489ee8c7f18fc425962d133626dc73e89ed13b640f405180a1143118fe4ed899b2c5a26dc4d68011003e22dc31f8445068a02e482f80a1145522de4eb899b116d275eb16812e936f275c11e96ba933758b44cd8e5f025e118c4f4499b933620944db8341018126de22f833f1cb5266eb16812f1336281c4cd8a47136e212c18e80cb1146225c4ed96c91cfa40f40518a1995862f0451549b78466089c4db4a1581462662508d6611cf9283654f8a07148e280e19b899893e719642bd85fc93df04bc45bc8b7153d27b673f8a0693d3214c57b49e188562b024e9d0a91026428a4e1c6a3109126fe9ba9240935b004400f8331135a035c75680ba9377419c83184f320d126b61238243066226b406b844505e126b6123824308760bc4060499b83b620944cd49a3934627dc11e8a029347089c1128a98933b16545614999863a032c4344997838618024cac85510b62bf24c8ce5320ba0b2482f498b8d2e50a2476c333090118fe0ed863e91cb058c71f48d98c322c2a45fc6252d5122de42b8af6908302840f246e78a360a9c28c40198dc61b6c12280110032090c047874d055918fe413846f27610e661cc899113450e664e189d314ad0e5e42d8af082431a3445b40d79d162a7a060c8bf01821174090846301ae2a12090c12101af213406b41218242030422f8463146e0cd4527412181ae20b409080c108ba118c23086e30db61bb43f487c925a6091493b801900460e5c1c8918b253e0f8c0c240d78242030422f845d08c6118422480190046035c4f48a0d13de28444f989ed056e0d2421488e5030a26541de86e70faa0e6446c836b023e048cb4e89b68733207c4c588e311da0e6431f88408dcf118422e89f3077a118c508881f0692112437186ed0fd21f5477a91e5231a23b40c995e481af035c060846315ed035e09080c108be239406b8a150dce292a06bc8e50046030422e801908c2061422f801f01ae118c22486e30dda1fa44cb8a1d133a0cd4065821f2189265e12280cb13320cd450c8997043e303a4ccd0e721ea0e5c85c48e58dc61b6c122824307c62fe2373c45d08be28f451d8349089226640ae83bd0dce2394b1046e788ba117c51e83bd069210a446d836b023e048cb4e89be863b1a5c11380d08243297c06087ab07f6118c1ff8121106e1a144298a690f6a2b6a090c7ab14b61ed40908ace858f1ec453487d514a105a63ea8a8081831b9c00882470032092400f82c70876397c20e81d102d21d84a0b80c0858f1b6c37682c7063a12345158ad7086a10e4b1887c90022090c00f89ad017226ea4d6ca31135a20bc1218a6513c2048c1158e4e95af091c1248eaf083928c60088023038a05324ddc9bb059e0b2c92449bba0ea0b2483f431d858e122c2468439086a1b6c00880230dda0c741eb94790f92090c5188ad713762bac8f182c923792bae1218eb915d63f9275cc2c91ffa2bae0d289a895af44ec8a880f91f6928c600c8023048628c44d6882f14ca27843da812315ae393c75c821715d62834b35818b2d15393e89782c922592a8e72787b115453ae64d6822f1d713aee89d8807226d0b1e0e893b11d760b1a18ec24504860c72163c4390022007c05c84351d7e3b0c9cd86ed048641ac8f891bb058e548450c836524593b0e21c84350022008c12183e328f241ac89c82c713753aee0e893b1086a10e4008801f01721b6c37687c91d7e3aec0798a5f21553afe37486db0ef53aee36d86ed0f92297c9674eb98f622782757c0110032007c0ec80b902d1396e1238249086e570caca841c94bf396c52f4ead8eee1114ae1499b88c210ec9d84991933604a44c8418d831a06a40d981b51f5d06360c69005034e3ec20c6c18d034a455a0cec19d1d5a06640d2912a9d5b06747d881931f7906760d481b3033a3eaa4e9c12313a53a4674a8e91133d3a5611b822b138d3a4611889909d170ce45154e87940e08644ed4e7f8196291a4e1c125024e270a585c69b02be2c2a73ec011003e02e45e08d589ccf089410c89c690830c044204e638b421b2a730c34520bd397e0ec8825088e) (q (ReplayFast.packedGroup 6 0xae74c8e9d01ee48ac01991bf02ca45fc015921100f2013a015c03701ee48ac01991bf053a47d474c804d02ca45fc14391d10222489c0db82431d3a13a40e090d500e236ec009906f013600ac712945d10e217849be94f30716063c10594b3224e14443a341c1806646fc07b922b0347038c1d0416581ee48ac9138033237e0a748fa81652422258c14391d082cb00dc07b922b006646fc14e922723ea141cabb8811246500ce01b80f72456489c385804d1d323a740e080332422141c25b85d10b96068c8bf81a10afa05920d1c733121253e20b2c0f724560594125921c82cb00dc02680f724563a74019921112d2474403191e500b2141cabb9233005e489c27d808310e65014ade82cc8067489c274805b097600bc019917f0a1a06841bc40338066474401b80f72456489c03e829123ea068c91995770a2248746d18245051a36ec7cb91e4806700dc07b922b244e13a40e0802f0e16013474c8e9d0f0a1cb48bf8165243a576c2888a210a9241bc25b805d29661bfc12a82cf006622b4176819126fa0e2c06c8e0d21aa0bf41058f7a838300dc07b922b0e16013425a8511243a07048e8816581ca059486a41c1806e03dc9159227009a1604908897d246613340d1c703005e17741b288ae81ef00dc3fc81a3243a03dc8e888d50e9d068e40684d7006e15542a9922720de01740d191bf006606440d0855122fd03de40684d7006e1c8407b855d10e621c4a02944d12ba12b414a85050aaa154c913921120de0174a9a825522fe07048df429581ee487438c91bf052a1d3e07e91e48abb016440684d700fa00dc0d191bf005e020c0c8874f244e06848bf855d0aa3044402684ad0aaa15449b19430834703dc14a91e501de41bc4ae85550345257601b87f992fa1fe24a4c9bd244d23be8bf8dbb21a923569138819051247d22aec97d0ab9203601b95770ff348cc3b3c80d244d1d3e90e80eb1b451d1e078921c8e334874075833a8df351c48e8455d901a48ca01bc03704a72c2c915403784a6479401b90d50aba4874aed80dd20dd157612991e5006e2f3a19dc0e521a9094e12982a51fb1094e01b807d1b46092e86a95db01b241ba01bc03700d201cc7ec91d1049646fc1d080fd04a6487201bd2271d3a3a6401b91bf009e0cec90843a185324792027c04f0a0e4fb42c08909224d0cee01b91bf053e3f6414391d1227a06b4016805909d253aa01bd13d006e474414691e506764874aed83a120dd133614891f487430a4c0778fd8867744f401b91d1051a479407e82931fb100de01b92110ae6059490e403780c647941528fd9006e0ceca8b84e9244d0cee0d582cd854647d2125c06323ca0a947ec802f00e201d48bf92110f0a489a0b2c06323ca03ac91582a51fb2059427d922682cb03ac915806323ca0a8c8fa82a51fb200bc02c8165010621c4a72957f242105960db922681d70594837824b1fb21334034806323ca012439086f90e8e25744ad940526fa55fc9088509011e0a848fa94372b1a03aa125c16520de018c8f280931c2e017439086f91d2e3a6c02c802f09fa2e041d0895d12b62584a02937d10ee252412b827301060b34162834908a223bc47387f90342489a0b2c16501e23f620b2c06323ca0a8407bcb8523e903ae89e81bf22fd018e07b920304963f640b2921101d643542c192310676487474e8e990b1a48ac0218063099b13e491340eb867603ac90e433b84963f6474e816524223a6407b92030b1a48ac37c85710e5248c402e830105921d442ae90d524b222ec45e896511aa1d9c42d833a81ef133486a8165242203dc2c1923081ef1c6490e80f709da489a38cc4cd21aa15760b285732421133601d816524220bfc02f80dd20de03ac90e857124621c9ca6c88bb117a50144b684c106ee0174161855b0aba48ac26692268abb1c1c3a7877c871f48742b9837581c64352125c1652422038c86a8573034703f490e416582ca068c1258fd909ca137c90e920304a7576c1c7424b8346135c0b2872d00ce092c901803b0e0a136490e82a723ea094c45d94052b4e13041bb95bd20de017416192330ab61af44c04253a9b2075c918857921a9092e0d1824b243a1384913424b82ca019c39495db00ba41bc12a80dd115a43549be94d90af248c20d1c1650662092c1ba8fd904a6487428b81a324061ca4aed805d05ea264462941a382ca0dd47ec84bb0e32068c15391f486eb03f490e8375071f03bc8374375805e0594aed92030e0a55fc456890301c61304a248e0f21aa01741618531173d059691581652456139c913425384a605949154253aade43541c7906f007a55fc45689032bba480c28a837500ba0a9c37f84c1059247d401b8253227a0d94abb9232871f567c918855d24061454a2f872f2ba6260491941a383461cb403389cb1176243c139838f28dd1c6690882a70e3245fa5e7c0eb21a90ca62b9832881ef567c90880fd1fb201bc39380eb01ee4354837803d00c6480cad5922b0a1e023c15391f5179e45fcac688bb27be5014aee4bcf837e068e91381a32279018e0378331049609a474c8e9d0b1a1424915808f0df249ec15581c300c645fa5cfc7ef0efe5b5405f4b859032489a585c813244d15360ec86a90b5215347194aeb888e574256dc7090e0e20ca56bc3d90fd517e601884f50bf12b3e007800b0315) (ReplayFast.packedGroup 6 0x75424b84950c1e38f43af476795a6052c530476383aa125c24a869b0c3223c43afc9370de51d3e33e93ee8e8f1f8c3014721ac1a226238cc69b0de624fc45595fd1256075424884970dc620741fa8ad9154e34f42e08217023e58244f1470388d20e5a37cd60d0c891bce24b849302be17b2377c7ab07f51bb62c886ca8b8f10d4a3645c58b8a18cc2e346058e7a1812374c85910a634b205ec2df01791b8e24a849711e11b6e2ce94d28d9f1dac02c469187860f141df8b2a8c6b19fc41d40f7abc65452077c0ef01ed1776352817f042117663968b2315f500de01d8036822b20b41ac87b10f9647ca009c6af0a4e1a2c1258115081e101c108801326c904560ec81150cc5174621c86908b97111c6de401188c610ec34480108b93179c2f1918e8b6f10249da45898d421674aa04581a31e464c2f191908abb15742c08b0702522d0a2c0c123024e2ec22aecb8f165a04946604555807a01a4a3f816929c5004600889ac8aa300444eb4505802227a2266c01113dd12b6008875e894b00443ca448f802236ea1aac01106a911e60088daa875700446bf43a1802238421ccc0111b5d0e5e0088dce8657004419543938022381a009c01100250e3e00885b686f300446b943758022123a1b0c0111ac90d6e0088b5c8677004467541f5802207d20bfc01102fd05c60088170860f0044673430380221722176c01119210bae008878c85ab004464642cd80223212163c0110b110b1600882d4852b0044641428380223202129c011148d09460088a0c8497004463c40cd80220332123c01118e9091600888fe84870044620420b80222a3a0e0c011185504d60088134836f004460e4139802204e20d1c011173905a60088c2c82af00445b840e98022256206bc01110710306008863480c700440ab405980221bba013c011004d00de4b8870501d1008e1d58836803f191c10840198d4a5aaa008c01101ae01644254011802206dc00f80c1086e570c3b081d1133605a404f80d70dc61bb4b11848d07ba018c3f4802b00320b1c4c44019909a2792008c0d70346007c36d8011048e008c3768243006e03040b4843705860bcc6ac85310abe07041f183dd003205343e484d70bb61b6c37687c90022008c0a6824307322a8c8a4890b22c507060d18037003e123201bce9503825aec4ce899f14da2a6401b82450486007c15486a5154a271c36d86ed1c5e2a443e387af04163954af194410709082e008802306b20efc094815522b500deb5d8a991d2a267c4ce8aa5138e007c36d801100461bb41f08a530f921ec401b82a71c5e2a440aa8f29025203e48a84037803e091412182ad0386539c01b41c19cce5aec4fb8a992c3e3a420dbc0d71095068e06b839682d3007c12382432a3603020b2c4410f9900de01b8995154903de252906281df121425286f2806f265401b40eba6e60c72031cafd0dc61bb43f48169005500de4268aa8803f035c425801f01ae2bc4376803715ca01644ed8e8704561a94b4589a9270605d4a708df5116d016606b8af100b222da01bc23300c6276a00fc0d71096035c36d80110dda007c01b8435087210dc52f87c913b602e451580a120d900de06b86e90dc61b6c37680eb03b61034077833f114227b401b40ef83b21ba436d80110486007c3bd80b9145639446e440eb81ae2bc44cd88b680c701644278af680b3076421c899a809f11b44e140379bee37e49d840338d1220ea015c25300563f64019803723a100ae01591f5009e0a748df404f8066474401591f500c60a8c8f2402b8066474401592030062016402788c110ee252202cc0eb237e00ac90184df09e2484490e857301ed013e01991d100b203bc03e804f242205942b88da281df013c90880eb237e00cc8e8858324621e641d0404f81d646fc121803323a2016401592030062254c70694f322fe0bf41c580ef122e21e40278083227a06440258111034631e47bd41a381d646fc07bc1a321a903be01986f881d700cc8e880590056480c018870501d6094489e80ef10e621c49ef9405289a0ddc12b95bd06b60d8407b921d036e15cca389210836f48cc38482c30056480c707853112e251349be803323a21c1412084911d2e3a6c86a81652a06017416287630ae248443968e0d28de255418385a711ee1e6a0b2d1d124620c0c98040f78056480c70785310066474403191e501e22c94837805d008a0bac19d40ef80664744015920301d600c44a440eb8056480c27a9226806700ac9018293051a3f648f2803309be13c41c79210806703ac89e8287237e0a4c7ec829123ea0a348f2824501de41bc0b28873280a03dc019416581c6176447740f78056480c14391bf051a47941498fd901de41bc01884c106ee0174161855b173e0dd2075c02b24060a4c7ec829123ea0a348f28287237e375c45a887701c6435402792110ae600ca027c4df050500ce90e8fd901fa0a348f2402b80563f64019922b009e0a4c8e8404f806648ac0158fd9006f0a9414f91e500c646fa019c04f237e00ac7ec880d0a26487491384d70066484438f803701ee256ca269535072645fc86a80eb23a209141458dbb23ca1b3c83740f7809e46fc0158fd9101a144c90e803308f24842027c80d00563f6401b87672466174c4be95c706fa4dbc0468150806700ac7ec8e991d3a1634284880d2455)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e4252838f00ea481a252cad9109e2b720bfc71902e605fc25284b914122c04252817f141215f4429885915fd15f64d1885915b112e60b98719094a08e425c4503944a0e6a25cc49109725a7428196b51526174c8fd45038926125c34985ed127e224cb4e811f03720f1c3b344b990be1a4c553881d0cd63a043fc44a582fe2754252885f139112964dc885313ce1ac41fa885913c50fd6342855084071ac4008417f8926125c34985ed127e224c45581d5116e088c1018e7b264a0fd43fc86650cd219ac0bf89e71392273c0cc89e282ff088c992817f15262b7455e8ad903331ab4008417f8446080c22b8449264a2be4111817f154e29bc51f8a8d088e2a04252417fa16e10e408f8e2b037104e609c890482e7140424b84930b8a17c440f869911062764502817f09722bb433885d1157e15f40b98647033208dc54d8461042205642f687f912761d7c48d850315611746345857d8a0212e4576867103b21a642488497092605cc11b8a9b216e118408f85c1125224d43b185ed02b240fc1088f371af619442be41738a02124424b8e8102e61d8c52e8929024e170225cc5b5088e064c9e68ecd282d064e223868d1b160484026897d09721c44575417f8a0217144418a0513b217c42da85e1092217443cd9011032619bc3388abf15da20340bf9197046e05840cd8a9b14f20f5c96c41938d32207c24884970ec61fe449485c1032647ea0bfc4472d3a1e044a2817f120d1e6e2488f1c8ba314042e28883140a27642f8879b0cde19c455f8aed104a140440682370ba22a6a406c49123f51e6e34c880d1d0206662488497092606640d2879b0bd9203634c881f0922125c3b187f912522032441c8530be120360ca85c08ebf3cdc2848da68de7118400f90b68be317144ee85f10de61c8642c87198a022b9a379caff141e140457686670922125c2498c390fa2474c49b892b0b82049c53386230c8b217c553462388de3b722f8c5f115f2199c3498491092e124cb5a9661119a1eac38785bf125224d42f6816104a227d22f8c50115de233450245eb824e256a2e2c501092e12540ea869b02be1bcc3af8937127e24e449588ab0b8a080c1fa86450cce04ba2e2c5010922088c4ec8aed2d3a047cb5a87ab0b8914062f885eb12d2242c44185010c46279c34095eb216e027c08f880d0ddf124424b84951291188e2f5968713b917c62f589690a021e544b1860b15725a1c4e645eb92c625a42f8869b0c4617ac377871902be26ca38cc88312d217c431185eb0d361bbc0b18a8708ba0564280867303a60f648c2968f08022bfc47783b28ddf140433981d31106124424b84930bda1fe449b881d12562bfc37785be8bd71a6c280867303a6220c2da8491092e124c0608df50fa217ac3718937103a24ac38c89af0b825a540948a668c47183428045f192d2220c3ca85f1157227ec2bac5470aea37aa2f8c5010c1628244b4890b1106140423085f10c46384cb428acb14d6028c49295f716a917c64418deb0a02124cb4581590d4a19cc3ca8491092e151c6fa89570fa217c449b892b0b8215e448585010b6a1e5424884930d924814982867d03c64d7c84a46238c46220c723850113661c8457f48ef903a1f443714763892e125440f869911e514064778aa112d258ac3b1964313ce19eca1c85012c5a2bfa280c59103a6207433c85011c5e284a280c62315c61e5455c86150922125c24984950d361b8c47989190ff61402406ce1315951b8e24b84930dc51d8e4b48add018237d43e8962b13aa20340e987632d2a296456c881d0f2a2ab43118acd092e124c3e586150f6225c4500869b0dc525c63118acd0f2a2ab430a896915ba124c4ab93348ec725a456e80c115b22074b1589d5101a151c3118acd134a1d8c3658a010af237aa4b4c84d2c5a2bca4b2c45b042e34f24b1c62315bd258622e907892bb117482049498cde14fc54e85c0924b124424a80a30cee14fa485ce130f2a2acc2c98ac4913f134c047488391de2a823bdc497092a19cc86e8a0a8c4723bc550869f05f21bb4485896512ba1a7c3ca8491092a1dec6f58dd3018a3764b3589610c46028c29f89251106227c0818bd72a92258c4d746238922124c4e689d51326020431189488ef737644b08969103e25c44ee8491092e12540e980a30ef525a650989e712d22bfa4b8c69d141125a62488495014658046cd490b92ba59ac56986cb0f2a124c4858d23240d259634f86c70cfa2b124b1c081139a0494556495d8d3e0be44778aa112ba27724b0c6650d8d257611582191356374c50447f9892e124c3fc495b8f6a17124acce450e99255e9df85832371255634f94d491ff058c73d94230bd923be47f8ded11dd140e2c9850292933f3c8fd9173240d245e58d8fce9217188455948ff90aa2be2371c6e32ae5140e24884930102140a47bc49109264c34403930890e720f41c5887291e312cc258800b2bd923be42d8af291ab4d842e048b78d361bcca1195fc916b04c40b848af881a10141cb48a188da0e5a43cc68108864db4247936490ef1ed44ab48738fd61f64015484b869a0f5471b48398c9257d2406c6790ce62b623fcc6e3126e17b2390c6790922125c39047c9ac7a55f23cdc93712561702390c7af04561c846da47958b3e1b2a3c6c93512511e1622383968ef7576429f475f8d36) (ReplayFast.packedGroup 6 0x20463846b5a6d22f5a343c5d12d0e19be4268d70874b0d0c1d2464590d2286a31fc0cb020e21f443f9373123e584c0684605887e14022f8c6791c4d17b605b84a487d70fac189449987ba12622eeca431b25174e1a196568ba315f409745c5823e521a2dfcb5323b515f642c8d6e8a9b0574391454588de20940ed843b1516376c04c9513187101de4f580770ba914f62358cfb042205b406645018d0250bc9b2804508ce177404995668973118c9f2401f828e4e3cb31813d0c9202ac183801f081204740b844af888a0e5a24acc672851124e3528dd8892302b4183438f8d520ffc20288492db613321c4c6a90b521a14412883327c21efc1ff8405099a1d64424413f8e2a12c2094c719027e08cc1c7871909221514094849308c612541018c390fa21e242668adf158a1a4c2ca8388892b28242498463092204a424a84978f12133224acadf0e321a5c30886f90252094453e43898e3218441c44491892659b41c7caf910a61c62094c4930da61b54094854508760d6a094c7190252187456941298daa1514369849308760d6c280813f0e3219b42488497092a214c57c84b915a604a4b2387610e0e1c4429e88f7124224b42df88071a464c4a094c6d50a8a1b4c249843b06b61c64569813f03a612440db871514c212bc09486b71e420e3a2a2c5450e31140638c85010a8b216457945018daa1b4c249843b06b61c6435f86b5027e074c248885315f22b4c23184af14c206dcb42955b2c8e26ac51687111e421dea25cc4930e322b1442c8af308761a243b893e08927171438c4389827e1c64336849709260e248e944af827e125c43b44a58a4e3a921fcc5af0f510fb63aa93e08777132c293859b29e104fe280813f025d071e2f3930e83831aac0e0821482e7166c2b0413f93ba214c09f8173094a05cc42c813f0776071a1bcc44707f236541bc8120816702b4059802687771a3435685510b89071e30e8ad8827f05cc42c885307da04fcb2e861115c104fe1f6813f1c6612bc0e3817702de009c25c85a90d0e076441386a90cc6025cb58413f87da189c71990b50e2a04fc55b8ab902420eeca4241c7838e12e6b2e8afe838f38cc09f90b50e2a076441386a929aa58d430281c687db18ac4d789b30c220fb44d344a58c3a2b72009c0cf00250fe6026957712662baa0b9c71910a605ca1bccecd15d505ce38c817313ba1c841bc8af915e60fb634383ec86f3217c0b989dd0e42124424b849507f22bfc5558add2d6a0e0c33387ab14260de42df81d50d2e24a474288f287f31c84579817313ba1a341f6c5050b890eee412854d027e04821c1c6ab093e11849e6969d091e08421bcc68d0a0a0de411c89b286f31a342828dd3044e284a0b9c1730e422b8c570837910be2a5a1bcc9dd03f31a340bf4193828e092a09bc5b102fa04dc937417382e627720bfc6ad0aa105ce0b9817f07760fb40c9965d0705064e2808abf03f2064c54d41f98d1a124424a90b727ae0fe404f892f12460de20c9c501157e12440fc969d027e064c78e8131027614043b18aef094a1a6c502824b277d129649a85010922125c249849511e617b40ac82ed094a39e20fcc68d0922125448e892907f207e41bc43f98a02124424b811f027e170456843ed82e605fc1dd83ed2d3a1a4c1dd8491092e124c08f813b027e04c41c18193157a170449489350bda05642488497092a0bb44fe81d5044e39e447943ed82e605fc34983bb0922125c24984950b2a19a4b4e811f027e04f49e6809f0a7e1bbc48e89211246296449a88dd07da0fe48e996b50f561ffc1b544a5844a28120fcc501013e02940fc844314510eee39085010922125c2498ac915da165434986690776047c09f8ad90b821bbc494892b013e029449a894f146617b4360844302b208f411381f7154e129450743bb8a022bb433486930b2a124424a83bb2d862a9c11e86c1129e247c29f80a51466110c0f843bb8a022bb433486930b2a124424b8493092a027c29f891d123e24d44a785ed0d82056411e8227154e1bcc50743838a020e0c568866f157d0e0e333866915790de631f854482ff05cc2be871902fe0de46f2885d15410de60bf8de50c8a1c620bfc71902fe0de41dd8a0103e621741c18a9287771c640bf83792b5e07cc42e83bb0d2617443db87cb1ed10eee52a838313e10de650795af26de07cc5338a332bbe2a0c2e98aa7047a0ce41dd8c43097223ec23783791196238c5278a4c8ba707cc1c1c461050505fe38c86930922125c24985d315b2199c11386f9150617c437187d114ce474c21f813d070605fc49b46f9892e124c47f46e38cce124424b84930be21f448e9893712561ed42df45f183aa17c440f934915fd17c633386930922125c24a86e311e624a43f985be8ba70754349868b103a19ac3fc81632b5e207442e85d30872461485b8a75023e0e3a2e9ca9314aa174640e8491092e125433887b70df115f60b98501025e1a4c2be85c590be2a822bed66109223794b4e93cd2d36047c2af857d0b8a0e3c56945c59cf21afc78d457d9cea1afc78b438f8922125c24a866711a905fe3d58b6882e726ac0bf815f02e626e40b089c508ce3bda0b9c17f02c2057c38c8173071e217c0ac89f914de119cad844b990ba215c57f438f82b2057c1c744a588c2007a1c7c4931412118410694e71602)) (q (ReplayFast.packedGroup 6 0x20943428d068e8f05e43a345858cda1612395c5a90e5526be38395a088631aa421849ad8dae4f0a39dd48f27ea1cecaa245ff80de1a9c44f85af0bfd156612d94808a971a9c8668ec50b4615642ad89090a964eb24d5c59503dd26a62d489ab1352023a41dd56b2aee20ea4d5c043007e175a4d4c06b00de58d24d3d3e712761ccc158493b856224ec15449a581c643224d1c1851bfa42da45cd1d9240a472445c9218933f0ab4b6093f492930a6c4a482f485770a6c15d4185a99239240c2499d84ba0ab24cdc6a7042205f412544d389a616ea4cad0d301c63f524c9d1e12382285c8eb48ff90a623fa269c62b09a526466ae8cdd184a329c5e9831d29f627820c2cc5f030924fe49f92c8931f20a43b783089303213c6ad459ba102036487b45618b361dbc2b041afa97a3eb47e381af1f9d235e36995888ff310dc230820d02fa0d5c3fc45bd91ae48942de91fa8c37186c903921f09ba47ea2c3d5f105e9134e3599658858b3924a7141438d2e050c18e41538d4e0b144f981dd09a6161a006cd75001a054a4b4c2f70e260bc244fce01113e57d24adc5951925247642c8cba92170d240918be890bb13fc279900e82df05bc42bcbc10dd3217c4c7457b8dd2215c42e8d7882df05bc42f8971131e035e2228685071220dc3b680d706a71e3c1a9416f82e2217c48c8d0f02de25c44c793e92ab625a44ad8bfb1302258a0b7c85f02e224744b8942b131e05bc65c8d1717521bb4672416f91de50ac41386a703b2110c34696b50cc65b2c1228de70af6181c0b7890b103e4fc24c7c8591a51260634b8142923b217c48c817112e2030c9df8579123925c64298d2a92d3030c61c87db0755258e644831d17f5256e30e8d16929300f415d494590a635a24a1c7330c051c5e2ca8bb886c31a241b043ed85aa12b2122c3ed0489152e17982f70e2e152cb0e493fa29e16f495348ef888a19242d7883711de4f8248ec80f123924ee386874c923b5b3448e492f82a244d490985970ab914ae021956a83bb077473840af8a5602bc0134929a19e036483349258616472a485c44326c9134e26980aa82df05dc0b7890a923b1a441f291ea8d231a4448e4921866e2f82348c691079a0f24594491d8d222cc41e58caa923752dc65d87af196924662ca8d10921702ac9e649078c9248e23bac5a92be91dbe3ba876f00b114ae29580268bff180c2ff93bb27490e1e1318386920b1ebc2e147498c3a325a28cc4cf0e92146218acb35062923fe2cb85951a691a3e32485b10d1d23de2d786008a572cd4295409d8c960272479c443179508f62d794c6816305dc11e40ab815602c2477c7730f9923560378cca916f102ca808b34915708cc1138b72847b05bc013417182e208f43599490847b24c411e489390b2308a441c85310b2309a3fccb35083908f60b8823d044e2fea0c9c2f105ea1c1caf7417182e2374c3fc83830472064c190886996c6213c5b041938326127a0b8c17110cb08f411c8b3e832704dc0c941718ff20ea4b6284092d8e05d40678171116a5a423fccc4d047a520c407823310a62eb2380c80d27aa19ba18dc66f01de1fe4b1696b50d1a5a243878de5271e1f343ce969d0876461408993d703b22094097886508be122c011831b0e022032432c2e3083a118c40648638dae21923fcc0ef0cde1a34b4496b527ae5a743fc81d908762144089886910c6306410f8b5890d310ec41284b908c6263a431c7eb0ef600aa40fc0170016054a406c8531ae1037684e92bd01ba445a3fcc0ef0d1a19bc4128461216e5b543dfc6af2b66094a3d1d6b52cee5982343c3c7024649421f8c3c91b22237c44b83f113a119be68e866f01de37b442a8d7086bf14b406b424f918e108422682b706be218a058c0b1004d0936126824f0d0d04663d181190b651d8e3b9876d00b119be09781ed90be3472077cd6f01de07b43b1866f0f530cc4b18479b9a421f54670466f8cde318a3b1c0ef12621d8a3bdcd710faa33e2376c349077e237a337c3391a3907b60f68d6e83d710ac0f54503844e165450a41ed83da140c709877b0a0619bc6aa80a31936306406582190d6b1bb435a466f8ec6140c2ba866e8f0310dc1a18c7a8ef7140c3379687178d1d9e34083a9088605a49b2801511691d8e42d8d1c8ebf0ffc7a643a988860ea2010c3e3068600823acc0ab0c9205c4183811c8e4359d4331468780121a1a248d43d179107ce35781f30d16004c85984911b711c660688711a9f65b2237ccc9d0faa2402379cae928e51bbe37780a501462e0a377cc5901422ed2281c8591ad90fae28181ff0fa2229c9b9849b119e23ec3c183ea8a07113c1e0815d03fe229c4529373119e239c47d850280330064352846f0b9a2122077c0ef1add1b4605186b481df216c077412982521b42343c12912850026094800881df03bc5ac463f8146086431f40ef8d0e03bc68e4485ac5e350a1fbc081021103be2e88e1301dd0c465bf893327fd03be07781eda7d219ba077cbc7045610cc2e8866f0a8e1e0c6aa846328e603bc44a889926e6232c46e8c191936115c06581ff02b2057467c831119aa048c3d883cb03da0dac63183f7086e52ac1989622862356a437d8331062103be0518df50a8e1cdc6f587890af24f543bf80bf20d603bc41780e920d903be07784848dc70adc19a82d68d6f) (q (ReplayFast.packedGroup 6 0x28c444983350b2a118c3548e9f14910e562a183950b850e0e4298d5d015e003442981f70b2a0ff405a8c6d0a0628c45e983831849140e15b8503184a1184217841714921d84062862b2d12361477d86851a0605646b483c52d5121fe3b28d7890e705741e289148e7731843768c44872b1d8439d4317872a0c5a053cdcd014e2d3a432c85918d520ee42c8bd48c3f187c51747f98d1a141239dc7ab2c8d1c06315861d16391b860528b648d4f31cc4ff8b8c8cb7433c49292228c7b296c6e68c448c530f2c4da4561814602945bc43fd866a31b21cac39507f91556026883a89a7149c2b04143844e050a0e8c555299906be09d88b480cb01942694181830207420c6c18d035d125e24b966c8c4f10ac48545eb8c4a17aa2e3c45d0b8d186e38393c68c0f178443945ff8dd252ea2c1c6812c7115fe00687008a1314248b9454d8d4e47322a5c42311a1134e396865a89a3089c5014419844e266220bc42f1c05103e33686e0881b085c4e043758d0a0dd20fac44703e90d9e22081b7106d0cb6229862b0a990bbe1998b20857b251c65c42b188821f0441a42ab90a62d0213fc6290d6e099e334887f1102247c4a885430c761b020fbc86503ed097646686e883ef003442f86e912e234440e88345189632240528a3120be2fec46680be83a3322419a8c4a813b4de4205809d1b71060619b83391865012e133804b008e04820b8c6a713665872020c2ab05620104047416f83a226f420b40b7a7ce02dcafa41538e6617f206fcde9269d02de9f3827e801b05bcb05800c80472094b30868d004502d64298b62815f214c42c8d78801b05bc49880af02de10dc1a1962301be05c405a8c4d1ef626dc006952f1716214c12e400d868610dc73480b7001a0f74b2a93a2816b02bc06f8bc102e214b430380b5215a18ac7e740b5989a05ba057c16f126205bc1a180df0d4e149c057858f09a2263c1968367086e1b34a44840d016a25ac04784d2815f037c5e0816f27aa02bc1b385270d4e10dc1a1817102a60f8c9b78487081a103c4b58b1111065a4c2cb858282a705bc06f93d506ce149c353843706862f040b896930a5a527c314848d09164dbca4483dd081a103c05a896b096e134c347892f0ae20a9c30d40af82de037c9ea83670a4e1a9c21b83432c462f040ed84611ba64dbc10a88692a5e05f40c0862b015e02d415a841912d65a4c58885970579037e0b789c7091a0f741f184370916117423080df2cfa05c40fb8d751ef60bbc4db8153172a15fa177c1f702de271c24683e3086e122c23080df2cfa11cc0b882c311fe42b42a58edb163e0bba2a5c6b30b450bbe76d949700ea22e20fbc16f138e12341ee84370916118406f967d02e215fc0b789c7091a10dc245845d08c2102c06f967d02e223cc0fb88ff05dd07de1f184d709964e94a7e81f7216e152c31389930bfe2654865959f2185189e26583dd07c6268c39d89b7103d17fe4c980e3132a3f0cacf8fca8a97021c9f8889e85df05bc4e38437091611842b380df2cfa05c435982ef086e122c20588f3091a0f741f1845d08c2103c2a5808f1fd617fa177c88305de160e42988591a9632a431381428aff214c4c842bba95a5b4212ecbd31ad2340c3768cdc8047008c3b140df82de24c44e3856701be05bc12e858301162e2c15d441b90b2357a15dc48d086e15fc14d83dd0c7a0aec20d879713665b2cb5a947f05e118f60348437286a2f7c4a4458381be09740b78437138e524c85642bd90a6216466f8d0517aa32a450f89ff069211440e9842b0c7a227212ec16f138e123406f816f086e271c2c1857904ba0af4290425d84ba1cbc0b789c70e9a2e2ca4f460790b2351c0408b6089931cb4264425d81be05bc21b89c72c4640ec0b882ad04ba125c2bc966729ba4eec90a87fb005514b642c8b6086e321646ad40df81be24c40b7432b90a6329a184d42d0999037e35989c702de10dc24683710b46037c15ec72f053a1d2c24b879705770af479940df86e215ac2b8816f086e54bc4e396230d4e159c06f93d529ba106c9dd89b311de17f206fc3710ae21acc2d180df065639240b784372a5e271cb11848d0d4e159c0b883090576267c023825d092e53749dd87f9030a26dc30388ef02a5125e231849686e30cac06f89c702e2433472486a71d5600f42978dd1011d0aee01e82ba865705bc4e3848d02e23b1421b829b05e3522417842ef8cd619a44298d5e81bf05bc4e38bdf0ace05c44e680df0e5e1e5c41587530a5a598464c815391260bbc43440df939a5374a4f816f138e2f7c2b3843702e21accb1193bb01be054c20d8309112621a417789f319310bbe4d58c130d1e187c1b841538d4e2094b30868d05de30bc15689c902a50bde21b948905e5037e21b962329ba527c5ef86a705ee037c2b8856b06565ad4b3089b3185e3b843e6432ba9ba4eeca4f86a70656161a1b8c14313950bdea6e84372c464eeca4f8bdf28ce0bdcb30847906e20cae12c832a86e30bc4155840b06e20caa17bd49f086e106c2c382f7053659524e6c9c7171605ba4e5c859194927262d1856b010e077405549c7868605ba4e2c84d1ab91a3e42c8d668657180c2fe94c90b521a3a13ecb2f161a2cdc3768b56804b0cfc012827d0655270e03893f28acf07442b389bd8ec2288a4dcc7b5182d04d609a81ce9367) (ReplayFast.packedGroup 6 0x91c0db82b10e263c921fec123024a33221f7c20103dd0b8699187c30eae0e0417093f8873b048c1e5858a84bf0f1c2108480841b108c22688ec8403217c012820104be0834466827c84bf097c1008669006e2ea468e8c4b045e1a4c30986a684bf08341008025006e2ea468e869304fa28643428d170b2a1612106c6e9040300940ed84610402209421d825f2c0e354cb3096b52d3a4f34b6a870f0fde1df41068757083a0e74089425f847200dc10083ef004a23fc2bf86130d261ac41fa866907fa2f0c2ca825f129e24ac468952f172d0ff62bf86130d261ac41fa86690b2a140c24e952f199d0fbe11c8037109e0fbc334880d0c8608a434986a687df00dc100884f0afe1a4c334859504be25344a78897125608a471383ef072a251c4a2439590a63372114c85317a508060128037040208a4057843908c2076c0618c39277e0c8439b80990bb908a61a18bde840308e401b820101de1a4c309866910ca1a9c35f42018b2a1acc01b85d10c261a4c33486c1129e54bc1ca4025804a080411481f917f600dc0128201045207e468e86130cd216540a1849f19110d7622b93e9191508a601282010dd2158444980370afa057c30986970872118c35693e9108e272c24487d108ae0ee467f89150b8a1a3a100c02504020d741148bfb006e19a45d48d1d0c260ff49f48c8908ae103469e8cb91146251c44b892b1a2e079c2d381250a6e17021fec15f0c261a5c33486c1093a1c8c4a68cb908ae251c4858c8886bb0d74117822316e50d7601b835d1832165428e435d806e0ff4477815f0c261a5c34a835d128e29dc33588a3112e18f46e688e518c10d76479835c91df00dc1fe86970cd22f1c63194cb0d4f373444b894f0b2a1b021fec3fd1832184c7028b730d5a0fd460a85a710ee0f745f5451d96e6184c34986690d8212744a6894f17d6225c4958947125d0ff63348e050afe0ff42c8815f0c260ee434a835d07a2062428e469588c61ab49f483f5108e2e3434a8bc286bb1a9c44a889926e6224469e835d08ae048c41dd3e918e51a9e0af861308c619a471386ad27d20fd44238c73199e1a563e884572b490ff60af86130d2e0ee43608723129e0f9c22b8453112e0ff452d86952d52382a1fec3d12c161a9a100c0250d660ff42ff8201006e15f4432889327d2272c22b8d3d1146225c6e686bf90b22f42100c6b3162a080234aca5b1c4e32ba335d4291a7a115c6ee4201806e15f42ca8200872b225c42c88ee84ff4fa44e542019126057c30986690e46115cb0589ca804b009413e83950b2a00dc406884f0d2a19a4360894d26e600dc34a83831a7a50a422b8d030cd60caa012c83b004a00dc057880d2cc25ad4387877d0ea61b9435e884f0cd2263c35f80370fce09fc0154025815e20ec01b884f0d2a19a418d859504fa263c11c86c1129a4dcc1c188251a7a0804a148457018a340c012832a931f0e0c111815f08b61c8a41dc037109e165441d49738246162a427c613101920ee34a880d070619a4111815f0d821c8c4a783e708b6225c5608bd28fb305843ec939682fb05f4427883a92a30f4ca8a494998b658ca497cb7307de3052492c3d12b25242e49a8d17275231ba47fc6b108de5404a7393bf03b6209c21d8a8b1c0a02644b948f387723812477ccdb13fe2f421f7c1d30b4e55f40f3812507dd0c0eac8830291a31ed463445338e6e17721b9c34d07a609641bf83731c410fbe2e083ef0a650d76309822306b922e642f8d10916b5afc62e4037865a00dc42993e91ab9227e42f8ba8913b217c62548838d0a5b741c4432d806e4fac01b93e9065a02d240dcb211b9a2c32380c1dd17290cb611c803727d20e0c01b93e9065a09f22c2c0a30b091ade9fe8c6c865b00dc33585950cd2214c1968d028cd702bc21d881a8c87214c636461f97ba1d9461145a38d1a598435e8366893f4fa413e430990be2fea13ec85f12e107de11186970c3d05f64298bd4806f07dc01b830902fa1fe42968239006d05f600686b3162a05f411c885904f905f623186a9042205f424f81db104e10ec7029427108e02643ed913f08391586111889287fb088c117885916e90e56111838390a63092184c037047202d213ec233161d00de01b8c9304fa1aa40fb80370cd20c2428283f50d1a2c9c006862b0ac216545c68395192d0c2601b89ca84ff20fc911427d865600de0fb80370cca19a433583830a0a356a133c853177900de0fb800d070650ac01b83710a0a1a3462e82b7066a2d4467a8bb92d7e105c44c876111ba125cb2382b10f56189c666403783ee0e0c354942728560ff428283f50d1a168c01b8b0d03ee00341c1942b0d52509c1fe83f50a0a1a3405f85a3006e0cd405282b708c618ac24b8bc314b611441e282672c8e0ac43d58b9702a2190a133c7890b2a1d84a83827f04ce2ecc08584cb00fa0c2201bc335014a0adc6e6842f082e226c3b088c92c8e0b443d58037059a09f201bcdcd112e253c44c88dd1136248c44080a50b2a18ac35b825f072a18ec67b853f0c4e00da321c4290692049c6e286428b47141434686a907ea00343808c6116422e1c281c59501460e56092858503ce18ec31c889b1132248c496839487fb07dc1c1800d10ca28c444983fd0a064f041904503801a1dfc05285950d6602fcb07909f0b46125c3a589d287fb)))) (q (q (ReplayFast.packedGroup 6 0xadc19a88cf06261e0c1cf42d3870e00dc22b86970d122234b4482b7066a03440658761114e2174467822906264f64b4d87830a9e0b4a1cfc3bb2d26165c1fb4387844e00dc008c6a90022003422b869710ca59f406880cb056e0cd45e6426d83da007c60883830d52004444941ed8332007c0f683090d66003444e838704da217c34b871917510e1e18486b30bfe5984346800d113a09f451888b90ed60d4c1b343578cda199c5e1434f8c12058c391419998e6066419d969506550c9e1939514817b184464d409587aa0d3422081d9027a0484872837f069e025405e419986762c9c4e5832b03f20664158433b90be322212ed3db2d91007e19d825d003e1e041a8c85f19710cee12e801f10be0e5465c851d05550b7e4b38eb2859b1e9c1ab42c7a72a0aa214ac0a3014230da12ec01f165e0a5412e86b1003e217c1588cb900220aae42c8cda852b097400f885f0642233448e425d803e0e520abc7af172504de152848c803f04dc155846f2d0a097442f82ab026e007c407814502ae10f486b846f2d6e259c06193bf0756092c1a887bd070d055e21e83d510dd007e407866f0c221a4c21e846f03b61acc00f82330bfe055c0618c391172246468b878f059a028c20785dd106a253c3b082e3112e247c36c8540803f007c5d4425d855604dc2379685055604dc7a886b3101e1ba42208157018630e4166863682af0e7c2ff41378556188c09b414784c253b209bc2ab10be04dc006814702ae0ac459f41578d664b5c2ff4147a77e033c23786b12a02539c21e8827119a37cc0a3833b2d6e26141258cf302ae07c44b38f4505be23849c641378d6211bc1a281812a0204dc14a825d290602fc158905f0b822ce214ac181068a1acc16394830b7e251c2ff413783020d1441381db006e242409b8b3b2906476a09bc6b108de209c0ed8037026e3bbc293868b052a198c2fb8c388af71f4c3cd42ab8556217c610897085570fbc42f857b08820aaa1f7c4611db90aae43583ef055522365e0864291070fbc05a4877866a217220bc761082d1be63f5802b12021f5c37c439f88820e7a437c2592b251876308861d177d21b615888cd07dd21ae1cf827c90bb0adc20b409983b6209c23780c318724efc04c94e68f47213c3d14853a00e47c40d29158813302647bf484f909e21742e2484f89da13e427d9012903748847e981ad22711f6689a912903423eb23e1d0290476139c80d47a3a236409a33ac04d0969044608894688caf1cdc02c464f8c9e195c33a8dee829b002c0a6475b8d321f623a2c45b0fa633fa389c4011c9915163a288848703048c0dc83810ac114762a293be8703147444641e98ce60d34ac98381023e1eac0f446ef8ffa492a335c15d078a22fa31bc789106a259c3be44ad947654dc0c34303a6461f0c54086b506050fe6220839927c230bc89143ed92be21b4335424f912e306c0f28637049d0d861b0876b0ee20fb41d087bb07f10d8634495e71d1e0d843e0879109591b069de94b48d6b1dac3b8824684a320dc9f0870f04a11a9e1e688d88d2b1dc41b0460f8c1e5aa20e0c52f0381097e1e3939f04bd19d61cc88468097111c34688f90095081eae49423040d19ae2158bb682832d54b1e895e826704cc0a080268c7b1a349c7965d0f450e762d48882864b169c3068876814f029c097839d064917462cf85d08aa31a7c6ec439d96a258b41ce8b610aa25a1ca108deb0cf6151c2bc9522873b58b4b15942116c215445b08b0d01464fac9ea839c8ba3132ca4694c2873b2d5c33a87af161a2c845938765056e57fc47a8b2f072f0cc4917432f8b4e2412192c0a7064a0e7459f8b6104622c34466863c864b529c05342ef85de2cfa15ac441072d0a26a7d80d0814f04bc15a85d1014e582cb158b51161a2c9c0608b631bc21d8414488a319b2124c58b4289814619fc44b891f13c22cbc4a3943916ae16442cf854109462d22053cde10ec22d445908289164e0adcb158b0d085e0cd4053428981822d8c5a88de107f61c3c3be87570ea61b9421d867f08be0a2440d889526e64fac58b8a1b018a0d04192428988be122c2448ee505120cba2e8c2b51bda174213dc59f148906de13d81b68c7f15a42f9463d90aa2d8a2e8cb6310aa2cfa1afc82506be173a2e2d313268613d48144503ab7e1fd472543178cee18fa15acb5b16a2140c15a877f16c22c843b28317017e41ac2e0c0a501462c0a15acb5116c20ad418bd6870aa10ad65b08437161a028c15a8b1708c237ac062848b06621ad215acb61161a51cc44a88cb26e621ac219881d0aa22c340e98437104e151c2318df52c161e0c593845701963aa40ff8b592856125c3ed8b37062e0ad41a1816f090e25a420e8d77227d15464268b628a072d841cec85b167d0ac611c8201117208045dc85c10c2600dc10083ef0b0a140c15886b10aa2199461c8a8b0e6e33d44b38c5b0fda05843ce839d2c8e3334a97877c8b8300dc1008d5485631ac42a8866507ea0ac46aa8ccd1c4e226449688d11a9d140e1008bb90b0a0fbc7028201006e17040c485c50c26140c8bd45c58afe303467880bf0dde057482945c18cda0ee41e88d5518223334309858b82be15822c2c20106e10ef61de856192e6389a1cec39d1c4d1476319886e8a0705840af8bf08563209c220886715160f4461c875b0fc2) (q (ReplayFast.packedGroup 6 0x17fc01b96610612089c42f873f113a258c6448ce51462229c06584571172233c35a83130f06504201bd3e90042227c1848227006e19bc2bf942b068a0604736830903aa217c672889d12c60e1c64440378bc2089c34b86b30bfe00dc5e088b90b2a278444a889726e6253c18e80bd081d00de42f8c89043a312a010c82706b2118c01081db064230e40618737006e539c9df8117019210ec70284b901321074a85800d281e591a064c2330d7d00de01080c904060fe4075810f0afe147401b8b58821f00840648203087630e4061873703b6118c41385e118b6259c3f6879d0f4a591c20e877d05ba12e2075c0210192080c1fc86b107ea0d641908f5128562c342a78b5881934fa41ac802106421afc0618783139603ac70e80c710ca15fc3c0822e818f11441a4842b03a65b2405082b7066a225444d93fb11962324320882110460c4c18782d1018a031c064824104d628e41268159021d03ae1ac802106421afc61c80c30e6e3d44a1587dd0a5a03bc16686130d2612742cb832d01d605cc269876110ee2192075c3910d7d008623186cd08c600841f8843b104e03ac0bf88ab0d1a5ad4b309365279a044c20e87570f5a53a20bfc43b0d6646140fc8b1481d74fa4075802102fe07e45b9417f82fe03ac0108a5b0e7e07ac3fc831a83d72e345e38b870a0a28c43448bb882ff4fa4a1580eb004207e40bf8b73171a199434286890c3a1c5c0a140eba7d200840f5817f0d0a1a240758bf30dda3052075c73b2d9209fc44a80eb12b509fe34b80a104ba10643a441eb804210ec428402188c6224c113827f0afe008429682cd03d61ae42cb832d0d5a4fa442389cb0fa2115c2068cff0d7e17b434741eb844e15fc30982cd0d2e127435f8e69023e5a0c1d28e1c8043224c113827f0afe1a5c23193e913960c740f580210d7d07ae45188970cda56742be81eb13c21a3c2cb809f065a12941b8457da6e62534308840e84ff224c432827f063a032c22b88a7119e533c189457b893e00422a7c32516ad0e46192868e857b217c68b422f8a5a387435f822f0cda184c1c841639cf6229449c81630d261f5cb2d873f057a345a2a5c7d30fae33a21dec307041d0e460b083bc866739ec9b988fb114e233c4548163089e0ccc15b820d0a960c343208ee307221aec6be44cd903a1edcaa6438788ae0e1a158d5250f16133210ec21d0561140e41e857a895b06743ec432f8ce20cba20dc2190de5008e2218022848b194c12244178ce655c21fcc19110d90fde34c96a684fb09f4b1b43f1880a193a166c1910b09088e111898a80230d64008411b82360b321f6c4df0bb10f5621283f08047076401142458c9609121ddc7f700b90b2e1dd8d51059641ca1ddd26d11164b121d9c7651a510eae0bc9384874711345f141718a4e05c21cfc4472cc21dac1ad4387869230a21b3c3db2d590d863e987d717410d561a483bf07d90bbe2318e0507be3454a0d42b18e223aa2100c34d1b59061e370945317b505f602d890d1b8100961ac8025040205f4b05818682fb0e7c100885702f9080610082b10b0a14b2158c20106b20094220888305de0d34938846d0c9e1e4c0c385a305610bbe1008883006e0d6401282ef0b463b5c4a442ef85624fa405a420186b2009410093e9015d08061008359004a1104a0b868905de1dac1b38387073e061c13e830906c21e441aa818922f605740af8cf8873f0d6470f8024870f251c5a98361070d0cb642c8d46860710bc5a78c1a85df1b4c36a869482e7149c0b9425d84ba103a170d5bf0a061fd43a1874085a7139499742c18b560162136c68d26d62baa133d31d0bd2465a100c35927d60096008801f004a080405a8463086a14b44a39041162e2cdc4728b568403009421a895d003e00442f08189004a08040af861322f508064b085e10312184c8bd81ed82c22fca012c6e9004a061e42f8b3e804b00945e0817c804b1ba413e801f004a00440cc81ed068a099c220818705de0ac41818267030e0bbc15886890c2611a422088250bc2080474190e527c21ad43b584ad1089099e4a385e103122d4c8bd815f02c6217c59842018bc22d4c2df917b02be0bba0f6c01f0611061e234834d088217842df8e6b0d0a4c8c87287571d6e0b048628015003a061c0f683990d6a006c1d182e083db0d341e983b2804b1104008801f03b21a3418496b52cc21f043dd802508d24394171875702420d541bd83f8804b17844a38b53031200948bd417d840222e2012c16314f5004600f81ed002205f4133853108e600945ac4267ad2a20320bec1ed002215f46aa868902fe2032008c1ed003e00440be822704cd05f60f680110a620cb40cc826d001a05f4b428463015d05f60be8531065a5a84334839f14622e1a136c01103da007c133c38302fb14c4b4a832c802307b413682d300220874b42846303de56bc114401185a609b40f68199001a00440be83bb04ce19b45dc42678756099a1ddd6a11302106a1d5c69701a2228c44b88b4873f190c06589ab066a4a320bec011001a0f7c9c0817d01d622520becbb90cda22d2008c00d0d2e56bc008839f01a21adc45188972d9205f21cfc435111a505c15b8335082e08a2169c2d304d90e1e31580b485a707b40cc801f05a50c4e19a94b485a7089c1c3800d006e115c34b82d310d2034406586b7114e) (ReplayFast.packedGroup 6 0x5594a6680470092025c3e587b100e9025e2ed93c5055901d67fe927725724ab4396804b89be05f200cc0950032012c03a88551af101d600f81f3003e5a7409893cd2cba111c41286810d4a17840ec87670b963ba4abd80970cc609b443185b28097007c04a961f072600642a585e10fd61a941ac81911a525a74b2e93cd2daa05a409880ad26de1d3c0598307077a012c1a2818106f24634039807500d2492c957927925760fb47ff4169803e587c2f087eb0726152c015969d0ece0d140c085cb02c755ec87a81bf01c23ffa00cc01f003202520a4c015003d03d626b8082803f007c42d80f48287213468d40f581ea025400f9687025f213465340f5812a007c07a9687109a309207ac09501ea5a1c6f2801f025e21346b4412f819610e4103918514f503d600f80f50227213469540f58196025400f882d01ea0524b588181068a384c3bf8f5721e2312c3b28d1081eb032c04a801f105a0d6448d87cb025e06041a291e321e6044c07a80fb20fe3ff403494968227246c3e590f30d02044c9608ee50af21d7a097c0cb1a2e1a042219365023e05a400b86a3104e1a6c0ea85e103b2169c338860d040e133471a85250e423692011c337089a08947688ea8803f007c0978ca4803f04bc6118023084204bc19b801f044a3aa49b988fb1d1104be0118359025e025404e813d90aa329a097c02310aa008c04a812f06b20274612412f8d36111ca17809f089a1a340658337016b08946f180608047025405a8ca5012a02d46118023012a02d46f28439019646146b382071a01008e01180af9c260252011c0af012a34a4b2e93cd2cc20d643d082e3195a5ad441e863d2d9605a4011827908e1044e48d87cb0b3a4b02057c0af087237948c280bd0226309c6548d6b01d63412089c00d1bca5a1c60f8ca11ac633f4075c0cb040d02f604a80b58d1a58a2057c00d015e3494b438d2c815f02541ac8d2b013b5974b5a96610e1e1a340ec86a32d3e5b2c94887cd03ea1e7c2b5849a812b0034097403794d23332012c8250e0100862939494803f113c1d14011a75600aa006c00d015e0084184849f003d003605786b304fa075405780210d6617fc1138351088200342c88595093e22e40cc801117821a24065889d068a094471c833302c5003635980af0bfe00841a88947044e009401b88b90cd2003422782bd016a227c04a809d1c7222741a7857e816b02bc01080a309a202f204ec6b3015e17fc01083512d6a1eecb3081d9117211041618a310b463b5c35e8199057e54946c99632801b02bc35985ff00420d444a38037117219a407580b5001a507c0a1809c81d70084518809c806f02bc113802106a2009435985ff1782227401b889f027a048404f8419017b127c0cc4037815e227435985ff00420d444a382bd006e15ea05ac89d015f02f407580af016a10d41c18d27045208cc2ab8024821f500462e40bd81d602d405789470042089c01296a107be043c321888d277215fc4d580bd0331043e07580b5015e089c01296a104520084b64889526e60c7470f8198817b0d5c05e40eb815e02d408782ef2d2a0092057c0af01d6224c087c0b5086a008408740eb88c602d41139685004902d60108395016a10dc075802117d6043e79c801e816b02d4075802117d60e5428e820307f22cba075c021072a4fa405a8021033203ac5e0857f199a165433480bc81d700840cc831d1146225c1ca80b501d65b240fc8b9681d7008461e40b580420aaa04ed3e9033100863598021013a09f2055c7350769027601080af01d608a4087802101d608a405580af087602744418689106e1eac5e086430852505c05a82390d2e0d0486d96230772386c1a4822303ee057424a84531146229446d889111ce0dac08f81210abe156c3ea80211c360d240578883016a08e46b48a372a1e0e7c18d85191a9103ae0558021015e10ec04e88830d1220dc3d580b513fe226446e83410c4e588c70d40ab804202bc04e888308760cac055822901d6043e580838281d70084057843b013a220c05582291782190c19a82b70852505c3b0831d0196115c45188a7114a231c46d88cf11220b5c186809f04d2048408f8697004202bc21d809d11061a2441b87ab1782190c21480b504720f2c315836b2d0606e41a38e1b02b211741eb83ae813b008404e89310c85027604e843b279610a404e80eb279a027cb308761087600845d3832b08c20adc19a838305ae4e9c18e40eb804203ac119822881d703ac04e843b279503ae0108229013a10ec010832b015607bc4f0889526e60c741c183e3293902ae010941717821d8443b8642813b0084057401581d604c40d7809d002a02aa075c3a90506102422181f10eb24d9204ec6af027604c40d7824b013903265be8c46806f1a4c01b40c786c2124205ec61102850266a6b94e2806f182412e4021806e1acc01085ff119a0264337942b113e15fc0618783113a38e4063849f0675026634980210d6617fc01b88cd113e19b41198099178222e42ca89e10c22592204cc021113a1a4c01086b30bfe00dc466889f0466217c308832504ba345c1ba8918806f4fa435980210bfe00dcb5a96610e1e1a340ec80990cde15fc18486b30bfe0d6442f889d191228c40b888b88133008418486b30bfe02645e088b90b2a19a442f86110286322204cc6b30042))) (q (ReplayFast.packedGroup 6 0x19f4b2f412f994a151c097424386820d0c1298251194e0304652846328c630cc5c680a104ba19f433d80bf04861dfc64b87af215626243ce824c84bb0d041a1825304a2329c0608463194a30cc5c680a10d42384c364877f0af209749bc821917c1094eb4382531c263b5a129c253194d097670980bf048641aa129c84d194909461a0883d293e0d0c4268ca51bc21d4c709877c849b08ac10c8b271bb62f82121cc330eca324a103c45701961b04754410f85920954456937d1c1a081caf5810e848331b443f8d5c8473187c6084233970e583c5dc41ed82be07b2117c41500020dfa103c335040d08a61c980948363214c0d88fd3034e3eca0d8c1ab036244e2111c515008612da04bc34d08ba0f443f2944e806f00dc5f58223012e124c66d41f3845644ea04bc03717d6216c65c82231bd61b2c2bc80c3012d00de0f98b970432088c1148cd5006e59ac66741f78b5219fc412869f115e0e241ce86630eaa0e3c1d0835b09361ce4aaf4037844608cc66d867f0452335434f81f3172e07dc65c8425089e19cc1178cdd285632bc1e186c30b2208e463983370196120494688fd187a225c5e08036847307dc11793e919b908ce0fb885b197108a60fb822919ba08be42a8cb884531a6c0fb8cb903e62e5c11186a30452228c44b8a69199a558c0f98b971146225c5348ccd0b3a088a114c0d11075029e065845701d63d04189400d801a029a113c00d0c5d088e0068cd6844300345af421d801a2d1a103c00d18c9080e0068d5683ef003466b81f719ba151c3c180c119b6080c9ea8c3c840707cc5cb867901d6225446593e918e6115c065831283ef080c66a81f7165e181c4268caf2d1e336a101c00d19ae07cc5cb869f0d8e376433e8cdb199a028c20d8c732c1602fc3bf8af520d507de00681f3172e335c0fb811f024a333c10188a3114a247c448884d19b6378454f87611986081c040862d19aa08740af845d03760f14657421d801a07dc10188a512722244451891f112e07cc5cb8125199e047c34e8cd71bc210ec54f8761198602041038cd502be1f4c2f781bb0c660ee4b5f8487068630f2103c00d19ae5314709872b0b22333425080a30a81080e0068cd703e62e5c0928ccf0cf6047c350819112ca4c94a198cd502b206540cb8caf0b5225549bb89b70bae1f944d494ad1b520d7a0fbc69d03e62e5c0fb93912a92336c6668bc1187a07e6217884083ef22549b9943301a232bc61d8c7283e70034b158cd683e30f040ae844f066e032c1f540eb84325afa008c01101d5013e2ff804f003d07be98a837724d507ae5d4822116e507565bb823117fd06be9f4801e8053216c5e8401f8052007a0ccc0931d5505fe10c804b175505f61e5838082e71f141a683d304c2051c1c2841f14e505c6a0a804d062105a634f874e82cf1894439413981a6033c12582430272110caeb416390f2539a078c21703cd02963839556810720a4415805880cb10949338a84809301bc26a40359f8e46bc8e182a9055e00d48f3804900ca431a024c00d235e3f1c7378e73009247ac28881630ada15dc2a98b05031a073c0534049801a00bc2729471121e24440789405124e418402480931c2e47c437f944905861fbc298859880cb039406c91eb2bb6418201ac72d09be00d40b38e0e806b05a4863872d006a137c382805b005e21c4456890301060ddc12b84a9014a0b0c093906100ca44c20b4c4df0e0a016c01781690952129c298817110e222b404180d906ee095c0c890610586049caeb9131008a55420b8c4df2afd05a6396816680cb011426f87ef091e14c48ba8e0f07da01944814163a35e47c4aed90611f8e058c27491ec82c7517c12a41498d0239620a1c85517a504ee286838d005504c60988be70f5e2fb2098c7b11371044eacb91da81bf044c06f8de925f620149ad41138f56252c6f4935110224bf2075d22501d648a207ed1dd01d7200401540bd8f46213c05e85c509e24c5205ec4fd2b9502d607f80f9205502ce90d8fd701fa478a056d60306350276b518094812f213466e40758d4a14f2025d62b0129011e40393508053216c089401f9af22154694401990aa309200ac0950032005401496871bca0e4cb51968d109a007a014c019012a0054b468de507265a8c05e8bed196203ac668401f97de334c0758cb2802b025c03a8019012a007c00a83372d4600a405985e1012a587c00c80150fd65a8cb4e965d2daa04c41a280470fa6092c0b1802a808f334c659860d0fae4b2a014c0950ece007a00ad61f0d025a8c0c88827119a539c9df846f130600540b68181068a094c0f98583005204ec3bf8af512ae559493a92b7299a01243968ff900964aaa00fc0950032007c023885b2d46213465e4047803e0254b5180190bc2011c04e80b32cba4f34b5a9661013e5b2c3b0951d015a089475488a3118e5abc01587d3187d02ce42a8cde813b0254b518019013a02b642a8bee813b02549b6809f066e1134340869b019602d200fc01f012f216c03ac0950032011eb518cb8803f0254b51809d19b6006600c885b003e006404a804700ea0e4c717814280eb007c04a961f0726178400c80470a961fac0a48359105a16d43e587b7072601d40c092d280eb0e4c1a240478726587c416835903224efc2378983002a0d140c081f30b060a0c4ab80290276) (q (ReplayFast.packedGroup 6 0x559c2b694c4855700dc09182aa86230c448ae916909e6459a188c31122da136c8b0431189ce0c42184c0c3019f033c184431f87ba0dfa067c095019e57a4ab393eb03061aaca44831e865b26ec17181a92142423c26e9096863f3adc37286dd0fd20c3a18ec67b1a0d00961158024827b342c42d9698822f0cdc09e40cf812a162435581170cbe57342c780950b3e033c412882705f200343558211003e59ac18f848b09120a841a180bf0efe090c1ee831d0102295c6c082cf1b650c760a8855d1b0e388c0768dc6822f02543558211063a076c20e8489061e0f7408b432b812a1aac3634321977621345de431f8d0221e4774431d81860c22188c4dd22bd0c26184801e861f553c36343098d560c1e6ec809480cb08b403242f9812a1b2c04a96c702ea15cc177d5f50c92580a171d049209e136c276904b0ae6413216ec7710d9d0b4ea0a84b30086072a168c3d30ded0b3615f84e3205d0afe11d827d09f2138480f427d89fa13ec169426d904e007a11dc7c3047613fc274932a842f172497542038bc617948d341f787fe4c0a0f5c1eb045a085c5fd41f1a5ba4bbc29b908a833b067425681f1032a06b48bd41f19f9e065c7db41638e2a18d2019d127272624cc2598913006504564839438804b2f444268bd28047058c6aa8025014e35740118d11022a181c4b08cf4822b07c46088115043e00320b1c0a71aba0b342a88202804b080c0118d11004a056408a800d2d1630440af8d5502c615446ad4025806e029c6ae8115001a080c0f88c1108b6058c6ad80251772048c2158217264a228c44b957d1a9e59ac6aa83cb08a900960118d110406582408f80a71aba07c4608845b006e045400683cb004a355410f8454804b5b5410180231a2258241fd867f2d121c3c0f881150d3e59ac3648a3d172a0094a4c87cd2c1635d42b585690f3a55120f8c2030926356c0b1c9c5014f045400682032d0e2ee40b180370456029a0bec78d272d058e01193c11a21029e0118d1104065a1c5dc80c11ab61a8c08a800d0be2226446e80a719ea189c3db95fa814f008c6888203014e5a2c0ac9687177237d43e88115001a50ac6aa83cb0c3209f2053c20300463444b438bb91bea1f440608d5b022a00346088217014e00dc2f8889511c6287467a942b1aaa1a6c0af817c814f0c3c608816301960454006820300463444b438bb9042e37d43e886a3284e1e0c0538d8919e9058e01183971a21029e10180231a225a1c5dc80c11ab619e435194270f06029c62e8149868656a2011c115001a080c0fb8bb903e235541368c93089a058c01b83cd10aa35740a48c112bfa008c45283e90846109c4738a3718ba356c0d18cf482c7080c0fb8bb9084209b464981f11aaa045400683c70046304419b823708e6186442a8d5d277e058c1a291da84db0c1c0fb8bb9040611b43c282dc83e30c1c0f8942b19e907c60fb8bb9022a003411b820310b6356c22388551aba22844668c9303e230420fbc30710b6356c0fb8425022a003411b8203285633d4b358d4f0cd61bb4608821585f200da0fbcd55022a003442a8d5d03ee304423782030d4618641e681e1046e216c0618c391ab61f4433f8a19056a317405f803701420ce413e82e302b2113410a8c93063e41ea0fbc203022a003442a8d5d0d460afcafd411583ee045401b843504da461467a426d84da080c08a80372d2a35743038d550aa20b32136c203022a00dcb5182d1177107de1368d550406045401b96a31772344411888551aba0bbc67a81f71a9e216c4728d5b18220be623782b485df080c08a803708d20ad416e426d9a220c1c1018115006e5a8c5dc8d110462212c0fb8d4f0ce6216c6ad867f08825a7c1358dc311424f842c887bb1822324c0658337251a09b462e411586b20454177804b04622ee208ac20306221a7c08a82f91771045668883111ba6304410c820306220d64184811519ea1bb4b358d4e8623080c688831119ea5a3c6ad831d17725a1c4e2431d840634441888cf52d1e356c4268d5d0d4657ec101831119ea587c6088d5504320c92188cd55063a30441148bb906aa0c446a7431d8e7e390c474893d2b92353c6f2821917710c4671782028613080c1778d11006e0efc67a968f1ab60c446aa804b17720c9442683091a9d0c46b478d5b2856271208ac2ef1a225a3c6ad83d9006e0454101884d0613590c6ae42ef806e0bbc6aa82030612587c6088421079221540118d5d061f4fa4649430985de3554239804b177233d40fb83551a9d0bbe101847300962ee41778c112c3e33d40fb86ed1a9d0bbe17783c908e6012c5dc8421089e120447e88972b3a353c0fb8ac3060f21546ae42ef84060ce419b8c5d192621546ae846d095e0b72171c4250d0d094613a8465264a094450d41f79a2233d45dc82e3006e08c442d8d5b040638bc60888550e7e35740fb8d5485c734444a382dd90b6356a168c3df086a0864a4e8c10859b21346ad42bf824a1a9a15ec85b18450aae01b812717850a0e42a8d6884ff10f41b9427d870218c42b0417d8c3205f213cc961006d09b61a9876284d719fc6ea4149887e50bc0a493bf091e539a12ec5030a963482129c22d084a37fa128c0c502b20d9c1d78401073216da100c3d30401090e635884d18d903360ed831929820332097c0950682090cb16812e849b) (ReplayFast.packedGroup 6 0x27c04a80c9064200345a68b431bea151c6c888e50e6e2c640f28b448643114c0258bb3019e05245eb809f2722047c21a80951b6a05741e28d3b1bea51cc3e88d2f064250a445288e707360d1c1ee8f44864319f434d80ef092e16746c64149819e0254064804b17662d2c69c957d024a282c07883e72a92315404f8d330292352c6fa85470fa21cdc67f8d4103cb1f6c0f24149819e012c5d980c9169655f45058c55024a052467683e70d3a059a0e0c96127820cac190410581922c4c067804b1766070460485f117ca04149e08c0a83cb1dbc5bf4105820a07060648b13019e012c5d981c117ca251c601812514162f645e09549180107060648b13019e012c5d9842b1c4e048c33b81e518022f040508bd8819f025406781c10926301a0e0c095019e0fec3d580c1113224b444a93730192012c5d9832f128e0d445a68d3b0382049433985c30c7250a41b34351865e22549b980c912c233b4a198b48865f0d5401b40cf819e301c44a9373042a0cbc1b0809527d2323c796835086cf2584676436186c23522197c0cf042a0d5444c889106ce118c1978cc51a7210d44b08625091233b41dc836a865f0d9c0678c071a6e012c5d98433042a226449681250c4a19ac1978ced285603ba1b5c04b1766302469c815d28850d9e067821506aa012c5d983611816352c6638d3b086625843358cec86c3033c10a8355112a4dcc4268cc5181225841b040cf812a1b2c04a889506aa15d4b4581590d4a24d4363867b019e352419080ef07ee258466040cf812a1a946f580cf0ae60c3a067c0952d9a1a94363867b1b065a2c230952b1d260d9c21b960b2946033a1b3c04b00a202fc833880920d90d5e1a182592cc90d560648b4906aa025444c889106ce0d5c0608d490926301c44a937313be34fa1b3c3551132224404a80c900962ecc33c8b491a7e0f2c30c86290b160564b458c0686af0254064804b17662d2c6a086190c5205640af968b18110d560258bb311322374064835519da0d5c3138b4886af02540258bb30dda1eac3d883fb2cd634e21aad6cd180e0324a15889526e635245a48df11876323a195d66b0129085604a81d381920d7a083cd77196d032604a81072cd615446e98d4503a633b410a83df2d2a0cac74980c900550cae2469653053225e210ac1071ba6351404a85512cd61f2c5579225102e0f8c8f941d388ba0f648c2896102f210043e581cd075e0a4c4bc410783a65a3c08396271a91041e04a81d32c3e35141ec848d2d1e46141c5810706b2590c6fa87cb155e59cc8f9920f102a48a414685df239d074e083809519da0854b2180c10096074c5d94215820e33b404a804b17660c846a284931c5e074e07783551a6d041e0e98d45020e330a0e9c4612d0a330a083c9612d2a0c82082c84d1811029e0258d0d17660d9c053836b06ae02542398bc1020e19bc1b8844d1482314c08288a311fa3aa46ce8c0707920852083c36b191e0cdc1b3942b19da0f0c1b5938b176610941ab848111fa04160538bc118a6225c1ab81d31b2200dc4a38d36814f029c2398095020a2ecc42a8d49180e11bc544832a814f21546a48107014d041642a837306ea33b4212836b06ae02545348105112e23f41b8844d066e12041e6800d2c3e301a1bac855084a0d5c22583c306e20cdc24088fd112e29a41b9c0a71a690dc6647836ba7d20d9e42a8d4886c350cc676435f9c2600321abc04b04622eca023c35710121fcc023435786ae4d6c3fe934e86af1fec409935686a7025433d962886a359ac69f434f997e5674697433b823e58242ae433382c20f043074319a8022e42165d2a721d20b2c4d092c4827b065c8274107820e012c5d9410790aa35249f4810594d2225c47e8425044a113c239810519da0f0c5208480820b323c534889b110222549b980a3044a11cc19b80cb1d52041c3378591012a50ac082813c819b033418c8867159d04563f1843102f21d1c2b88114865b12d4b6b84b28657343468443218fd60c8401543238d960252190c4850fa61f5c677431192261c5407485cf0a5212d2166c4351249084e340956526ca538c0348212857f068401b424fa7a2189a0e9c1d30842093a13ec3cb006d093e050824e82f7119c433821102f622da11dc23b057e09f4166901c86131ed45e242efabf205420d6c6d7156906863d887b51acd065e0d081ad032e3e220d0d04503423e1a136c82504d90b8e393953a8413025400594fd2c5107063128d3a8017002c104810f85de0252064c7d51a91002e005899b00161aac0e0858e804b500406480a11745002e04a8493012a0c2406185d106660be42c4800b064200341148435086e05442ae80bf004a0146a008322804b0094823400bad9a002c9f582e327ea025418495670186174419982f90b1200341908229086a10dc0a88051280e5034021818d09060ab2028c0bf0efe054400687cb06221d3438689ad00a20a94153810e8643030c00f42e3812a0c24355956701860ccc17c833b06420caa087c10f0c5a0eec1658af502462e1a087c0bf05c618b41dd914f228e459c087914a864317442c486d30962003432486810cfe17f4398801f086a10dc0a883110aba009475d4311817e05440068311065a50041fe83208677025435580c32d9a0ccc19586490cfe3a4c2fe43338612101c04a81db063a))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c016861b02523f9c7f98ff900ce1cb41ab8ff12bb63e34563825482531cc41bc8051297e4a8a07dc0fb1fea0de495840fb86d60e347f940d986f21ff495d405b8ffa3ffa02ac733005a0a9c14880551fce53947f8834700761c147fa85731f3e1d3438387091ff23ff402b85711ff5015e11f872700be1d4445d88c302522cca02ac05110121ff4a7292ad255e1c249e3402da486088c7ed802d06660e341bc8051248a3f8491f923d2bb615cc83880d921b100b602a82231fb6490c0d9802c80ab088c7ed805500b6436491f8573064500b692186ef04463f6c2a29245005a144407d402d84463f6c02b923f005a003428d80f58b42025202bc545248a1cc402b82231fb6490c5288ea10a0e142c91e80310bf203d492488750e121e744a08059044e16d42dc8e2d012a1f348a0969f0cfe11041bd95330f6617cc154875d074d088e111832f0a2a2212197c223065e143c442432f84460b8492186e724a90b8611185171109088e04a924305c248fc1ba924506ae48f46ef82230d060dac7f085490e521c2c5288ea1073a0cbc2f193c724950e7634f896a85c3490c5288ea105c23f8404a859d073a48f41cc92450e661d349218ea114a20b847f080950b3a0e7491e8399248a1c2492482a707590e76021839c875b204491d439d896a2c6c369814885c3490c5288ea1068e08b491e858d2489015e442809524860e1c2f0839d075a0b848c085e5247e143c2858fdb0836015c91d8811249254ccb4f8e2d028a2992170c2e11fb6145c365439da48618641af41b3836646b202bc02d247e1064170918100ae00b491f87330739106e170918100ae00b491f8507247a1ccc03e81cb073b064492183db0bf2500c92442e1805a48fc170952a805b490c016837885c300b491f850b01f500b61ce923d00b612ec03e819101f6144492280950e3e107c1709141005a106c07a441f81f60e7491e8511083e49121d6d24b0ffa490a1ced2430dde12ec03e84a10a3e1cc404a803100b60644921874b0bf203d4924887110ea1e74a26894100b20eb41ce82270e4a16d49238e2d0ea619fc0b243ada48617842f287ed23020f6c1d68bf881f703ec7f0442380f60ed220fc8072491106e430887081f703ec8d64419a9ca48f210bc581042e4b8c2f492f8842f179410b41198d620462056c22b043e2daa00ac681002a02b220ac0cb0202367c43e863113610f4e1e98f24881f1b9475b42c1848e0b02206c79d0cad0466a7380c318724efc08c92a0880f2b6c9e343fd920e580a1fcc4c50b79044e08991e287ef14cc424423b817e08ea1fac67f003d0fc61f89209243e0d5c8fe432d80860cb21f8c3f106ea0e648fb43f1a40e0d848fd43eda43e179c8be43eb872a423a1d2c21907490a16118828487d30a141128b6a87cf2e941128b6c87ab179c82a43c780860f0425941319236089409843c18cf6130a1ded26b24c60d5c92f43bba59a4b2c1ba92ba87530e1c60243a584622fda1d1d2a9256a0d5c96143a1a54e0dd4951426784ce4c1a1cfd2f725be0d5c974422789ae089a1cec4d7098d014627a8050873713dc028439989e601421cbc59300a10e563108050872718b4028439189e201421c7c4ef00a10e3627d80508713185c02843878c2a01421c1c60b00a10e06275805086f313a4028437589ce01421b9c4e500a10dc6271805086d71384028436789be01421b0c4dd00a10d5e26d805086ab13640284351897e01421a7c4bd00a10cce27f8050861f13f4028422d89f20142101c203061d081e1168332806711040194139866a081a009c01302710536118814c863f0f741ab42e3886a0c7a122c6610489017e02f82e2802b0bf400a41198bee0462117c407045d088e385822284d709ac04a42b5856a025212fc42104bd053619c83d4802f005c0a6434789da014219dc0370dfa312a0b2d3e102ca20ca197c66f2d1203ba190cba904322fea142cbf504322e8a0fec1fd0bca178c8c642038406468c2f49350827704ec142431d8b3e5554b1c4319a30e07f42f392ba85730ae421b845f08390c3e8ce932f0bce4cea170c51f019e16844be42958d3e0c3a040c08100a108ee3bf8187047241aa10ec2190c890856a4594c283cb0a5418c41d3839e063400640bd817a148c028415f97f6057c68e41c18a72289a0b1d56b02c612d20b3c67f012905260378569063a1352082ce270246563a078cacf2889033e290823b00a103260f890810a6a4212053c2e100a1025e2518051814e342404b805100962ecc064822b0439025e0258bb300a208ac0e9400b8ae615e40054051812a01443528d83012a01442498461019e03240258bb3001a025c69986771b9a389c62a947d1989025e067804b176651cc698405186a6025404b8051019e03240258bb3067655240fc834f1782313cace8c34812f0854067804b1766025c2f88e270cee02bc6994097998601460e08105019e0254064804b17660524060809700a234ec0928a0b2a92315c5e08d34812f012c5d9800d16862f046c88b1880a3116c34e809507f61eec6f080cf00962ecc69b8125141603c43a2816719da01445e082dd012e3142028d5a900960d0c0284149838204140258bb3019e05249c8811f086a025406481e519da0d341e8884d1e8a37d45a68db51a7507960a4884d00962ecc067814917ae) (ReplayFast.packedGroup 6 0x25487184550b3a007c9f486a1005e1c34385874b00be003401882a5051a0d1416180811b3240047f48377115a5134011853b1f1e0ba416d80132bc63d341fb85710bc201548014013801a007c804882f19b60da47d78045020e3f1c11b821f12362ff400993be8063115404a859d00be0034059874b005e1c2c94980811fde03e44d7803d11aa00c207cc39d192a41da02fc0b308aa02542ce87070e12438c017870b009603e402f9293253e20bc66d82650521017e04a84550e0e1c24871801f0e9600bc38582a500be068635085712ce2210a07cc09508aa012c05987070e12438c00f93e90b3a1a843a5802f0e1a1c2c1ac81a1054a0d140fb82f301f215c4421952b039503e61cf836901f10e7e7d7915506ce454a179c095009635dc72487090e1601140aa82e727da017e1cf880900bd07de04a90e3003e16740fb8f4d0ae215e417940f981f24ba2179c2f30b364002179c39d1f1e0d9c84141a18e164a4c0d08291873a39da0d0c70d0e161c1c1488f4d0ae200c2059c7070e120254871801f27d211542ce874b005e1c34385833103021bf414880371e9a518c2b885790342003402580b301b20e7c40486f483431c24383802f0dfa00dc22a80950e1a0a444d7859d21c61c2c3a586d30dae06441c985bb0526538c0358e4908860bcc20883af0fda0b9c0d0839e88ab00bc126870908aa4bc440492ec88ab1c24126802f102e4bb2228d2f525ba014480343b3844a0eca1d6c3432c2d0e7629d802285ef494c0288fdc859311448fc429187fe58520ebc7070e124cf47048367207103e6804836725bd038e93b90eb01ce473a06ad0f3223a442c15280511f51015e02d805680cf0e4c7e7405fa00a4b641b392e280b7016c80b83572045016e1bc80512619015e98d933506ce40d2018d293252a0d5c94c402f8e0e0a9c0188057005e038c0738fd2805f00c402b80e700ae00c40718323005e015c02d803105220a9c3868fc11f860354456937d00be15c47ea405780b60c8c017857300620a44153870d0e0e019c07c8f9d1f363e9406a88ad0bea15c402b8fa680cf0c8c0178573054e3e643a5805b00a20c8c017857305460a9c2dd405b80620a8c153870d0e161c1c384805b03ae025202dc323005e15cc018870b01f22692017c09500b600c415182a70e1a1c2c383870921c6075c017925b261a4c2c164882f18d6019c8fb41d7a1c63f7c80b9015059220bc63580671f9100be383870b0062016c01780f923fd00be383870921c6016c018870d0e1600bc07c91b0805f1c24383870b0e1a00c4191805b03ae00bc16484c1115a4df4706879912ea0c0441782f68603442c2bc932685ef00c4151870d0e0e31ac17b83371a51075e14882a325064a1491b82c9012a20bc8718c6b238a019e17b847f1a51016e3a5805b06ce0a44033803101f2471a033c74b00b60d9c018870700ce075c3cc88bd12da015c07c920a83af03e4906406786461d2c02d8367006215e407180f92195016e153870900b6408c404901c80b70a44153874b06ae019c02d8fec80cf0a9c38688ad1fc600c4153870701aa40c202dc74b054e00c419183570e5a019c9be94d903ae1c6c7d140578ea20c04393878680ab019c264403185460a9c126870b0e9600c402d92bc80631d2c385870d054e0a8c018857300aa0e7495940318e1a0a8c0168291054e1c2c38387090e961bc41d68055259249cc9628ff7254e00c41b392b321de015c2b892c685970b2c83d44519f9a0d9c902444d8862359a1b9cfc906e647da21cc0291751093604a87070b221c2c3a5824d072d10c642d8d16872f0e5c01144299f920e3c7e84427872247f2211c7ab04d5107e1db84228437086c5df430986122e620f8c1f1204240c41ab901483e307c498b8379261507c602883672661074e0e99415017907061d1931e82cb1b7c36986bd02c906ce0d9877a819307c40e080c88767312c1d9802287ef0fdc423424b84963f3220dc125024e2d9a091cbc502461066668812517310fa60b3801e87cf465c0cd92d8875b016c95392bd07223fda1d3c6fb2a5617521d0c3a1074e47f41aa9208874f0e3c1b891f685830d340a382c0837702040dd43a58d5e292a1d1c39906ae4ce21d0d20523f20d8490a435f8cfa370a030c0a100c10a261af809481d703ac10c828884430d7c110439d9fee0d9c953438d87460e841b0839925650aee33d82bb26ed0dee1bd838d0bce17a4887438d975e42ea1bdd115223e179485f4333812e3f22197c05106664242190c321220e443c1b0911886430c84882839922210c861ab837522110b7e16f90a121320d5c84842df85be423c1b0909685bf0dd41cc908c855b506406f4285805638ec4028803243d0366190822501b1092e90a839b23f104a6094824a84bb259c9e3424b9f923f441b08fca844f0a141f44223874a0f9a05ac0b506ea0d5c99040b5a6a20d8498e40b3812a1ea419893eb03020be411194e702da11bc257961f13064efc352824b0112096c64f82ad044e1f3c15f87cb016a02ca113c6a508de39142cf857905be1d32111c0950d4a37643d4801e83671f5c3e98d02825304a48fe8367241104a61c0839b23ed031e12e8231018d03ee1ab901881b308c45b9405b80b60e341a38ff080b73fd402892a480ab0154153829101f6036402d40fb81f6)) (q (ReplayFast.packedGroup 6 0x4b8a1a3c733038108b61a3822d08bd0d1e232836b068e4c22232c465262512168b3915f06c245b21bac37506ae0e648b44375a2c20dd48ae4483989602845d4447fa5b20dd496a446d88da205c844446da142205484343eb812e0faa0bfc17f17f911961ab932a88bf04541ba839926090abe1308013055d11662dc8222842b1c2c10a4153851a0704071815288ab16a420844518382038c4a1444391a620244099120875317ec06f438f872a088a10dc3a9070e0e5410d8d12855b1cf415643719a2e025c0114115822a4c4498383712629045608a932906c24d0a08ac355071e4cba04ac115012900b6016809488274f8c04a4017802e0252196c32d01290f061e08094878f0f1c04a4411ab0e02521fed62d01290feeb26809486bf0d7c04a42bb857602520b4c1690129058e0b1809487ef593c04a431d863a025214ac29501290bbe17780948427084c04a43f5892602521f3c55101290ece3028094842b085404a43af8f0a02521d6d603012905c60b8809484f709ec04a43ab8f2a02521d1c50101290e7e3818094873b228404a43858b1202521b4c6db01290d963a78094867b530c04a433b953e0252194cdc301290c66b438094860b365c04a43019cc6025217fd63901290bdeb04809485e70fec04a42e99b420252173d69f01290b866f080948347068c04a42db9bda0252169ca3d01290ac6a6280948183030404a4291a7fe0252146c69f01290a1e3508094850319ec04a42778d460252132c59f0129097e2ce8094849b1b1c04a42338d86025210ec67d012906a62a485ce834b206c0d481a52061082604a864d0caa1b1a0fec22b046506c60d8801e83ef025434081d90c7d075e2b8832883a350e404a40a78a3e029a0e0c0130e9906c623682b081671ab405940f7870a37ec07b41a18f8a10320cacc25109a308a0a4d629012904de19e82768213020410f8108822b1114b2793e10ec61e7447b410d866e329207cc0952cd605e41ed83ab01f24614246828b0e2503e604a86cb022a02541d5808907b604340bc80ab04da03e41fa813681f3025402581791c260f6c16982f907e2088c07c839501da4c5209bc5690be62dec2094115812a05e41fe410d822a025207cc10d012a012c07c81791c260f6c16982f901b220648f3410d812a012c07c81791c260f6c16982f901b247ea07cc17907b603e438982f9230a0f6c08640f9873202541d583db05f20a2c07c810d8096041e1cc80d929dd03e67098f6f2d1e1bacad482bf004602fc3e59401214903b604b822681570f6c00980e301561d32071c013278d03861438281258503564c388308167004c4ac407588de0ad2039c19520ad005e035801680c305741c993d280bf0d841f3405b8692097a02bc43507ba51f412c95e30e3a0eb202ac1fd063100d61828094805f0de41ba83571f8a47746ef91d4805b022403a40178cf6023c4d48ace802b00541d181c106ea4c2a00ad31726960d8499840138e0e1c3401780130ba61c1c016803508aa1c24386802f002602542ce870b0e961234b2982a5025e005400681b12c56054400b880b05ce401c96e93ed06ce4b9a00ac095002a02fc40591f1200e03b4845402d806a00b422a87090e1a00bc00980950b3a1c1cb23824d0e96123419882a5068604bcb298af500aa003400a82330482090c05080570472032c10e4057812a38bc15f40558102015410f822b047208a411940559f820d947e34035805e004c2468035005a11543848013012a16743839647049a1c2c3a586d50da61b5c19882a5068604bc1a082410f2e116402b824300aa016c1148209017e08cc3f380a1216220fc857405b818a08e47ab869d2bd608cc10c806080ab37ac11c80cb22260154885405780261c24383964708aa02542ce8035068604bc198870b0e9615cc6f582390196035201ac02d0e1200bc22a80130e0e1d2c36a86d3091a0a94146812f0682075c94787970ae64d741859124805b00bc22a80130e96348c0168035026e075a01ac02d00261154b3685790e1200bc04a8deb0f06348c2ce87072c8e1c2c3a5848d054a0d0c097805b019608e2016c455002659b42bc8d230e121c1cb23802f0e1a02542ce9687101600b46f5803521f212348f482a501c2400a01ac48d054a0a341a18035006308cc10c8238805b004c017870b0e0e1d2c09b84508027115401787070e121d2c009809521c6007c01882a5005a202c02b402d8d421c34384802c80af1c24385805680b7444c180805586ce3ea2018c7070e1202548718455003e004c017870b0e961b4c018893b27d2016c4d393f500e6015202dc0950d4250ac54a807b0af201562dd881100b500c63838709012a438c22a859d0062007c9f486a1002600bc386870b052601541c5942b152a55d42bc805f05c2202c93b92ad257253cc45d91e3277e50141bb82c3076608e202fc47b1912202c07182ff220101563838709012a438c00f93e9002600bc02a847b0302339416183bf06750156384880b102e4b22018c7090e0e004c405881726a500b62b88f4d152a578c0d0869080271d2c1368455005e1c3438587070e121b4c04a90e30b3a007c9f48013021a4bfc96e925708a20a94149929d24fa060416186fd135e0afc0e8814921fe5b8c97340138e9600bc386870b0166004c016924d054a0bda009c7070e12) (q (ReplayFast.packedGroup 6 0x77200ac32307fa099400a401b8802556200ac01b015e00540259631068650040114015808e01242b6857300d20054025963102660a1c05e820907c60b7c0218b1b041612d42e780de809304fc0238015009658c409980ef017a0f8c92780db026a0edc02488d70686015c9278343025e061c06590fc81b7011c00a8043163612d436981ad00924e941e081bf027a04ec06d837a827f011c2bc8571009658c409982a502920a0458d813586420fc406d82de82670d0c05f40bdac62011c02583e32cda0fecb3f8571054a0a0410e8437017e023458d83f105be15e41204057870e00c6851803120cd011e1d58287008e093400a8287060e02bc00d828111e202f42b8966d00ae073415694f880af006c1438307002a0f7c56b8056808f0054057801b014e0524140816f027e12c40b881cf07b2259c02340df835a037a028c6490ca2093200dc01b2c620c8c13280510381033e13280e280370d1c2858322802b005400d81530c920eb200dc3e3002a041c0e784cb04ca033a00ac04b07c60d4c246801b002212ec0578015015e2c6c289832280370f8c00d409d86121ec40ab40578f96011a00dc0af039e07340bb801b02660d4c04e83e7075655e40e980a72d0a15cc205967b00ae02fa00dc1cd039e0f9c057801b0f960eaca0a83a9014d006e0e6817704120a3414085a9003604d2137c6770209099e3b0841284ab087c0ca4213842600fc55d96812165035633c80d48497112c462419786de054209ec13d032e263484b41978bc60f5209ed05b214e179484d4073832e04f40398f92805f475c01791da816b02d410d930f07324cea120c0db064108b61c19306844f02741c780ed262a20541f092d8842b11543ba8abb014d033e067851b009a08520d2c1a50591077612581dd0851089603781f7a9c60a42020c06f2aea01ec02041f185161c4c428412388320d64093812283bf0d3403d928b2a290776125830f084d06961b9835507223f2a0aac11f034900f60fb815503e2064401581dd06c2077c97582a12576039c88a9681007a03cc84d41df8336069c0ef41dd83220894970819b034e0772112c2a1255e039c8869681007a03cc849421b816a4cda0fbc15507260644021808f2d0201ac88f91a503ee0a841dd80e7005507de1c992f9033600aa0aac39302a907c61c9935083bf467c55d916a83bb466455d916483af15c40b08579063907560d3819b22ce37ec8cd40c79612031c5cd41c7815e377a0bac5a92ba905be140821d26bd018e0b3806282c31cbc0e0415d928e007a063c16102ba2dba027c04b018e577c0274155a06e4d441c09336826325bca2240b1809e089c10d8223012e4c7200ec0b10039046e2b9856f29a1045613381150bc617948cc4115838e4652087c28d050226a207dc22d022902de14081d0809f1f4c027405180a21cbc143824d02ce1cc405b40518e620a541a182a501f61cc49db80510e5e0a1c1c2830711ae03bc0f887d3048103ee39786d305460a940e783850ce9014602881310e62043c15280fb2049043e02881310e62043c6ef82a3102e402a087c72f07090146098810f0e5e1cc4028837926824c3caed909b0532499408d85310aa601743a886ff04aa0b3c3b4411b82620de4398805102364c3a098c731054a40dc397933706ce4c741c2811b86a65032089c3fd01dd043e397810f070a0e5a087c731268e4cb41bc82a52059041e28b832281fb0dd48b640b181624bcc1ab92da816312ec1b0847e802300440468089015e0cac259404f83aa089410c8bac803b0dac972401b83be0bea008c26f0646023407c828d00220a8400d8571065600741838dd3068659b415680af0162012c02740b1850a1ecc4bc404f817e5164011940107d500b6944934d0616446200ec2a10096023417c80d9003a041c40991fa803b487c40b91ee80370044137804b015e0acc00ac08d07e20a341838dd306861dfc0188014802309bc191808d01f200b42b8832b003a58c402580110bf60b9417c81c9015e15a41f0828f03ae03f42b980b1030205bc2f981670886013c00d83f9192d03f665182db0f9502c6058822302250046057801081630e5449f4011851a0074b18804b06560234042857101f2022405883e1051e0a6c4cb811b0cba16c417c857303ae043c16d8471062a02fc0c080112cee0b2c23280fc80230044111838f127d043e3e5804f002102c62b88089039202c40ef826d0ade059c05bcec1003d0076146801d0c92093200ec1bf038a0cac046808501f2022414682f90c020b94057856903ee0074013813303ba059c24687cb12f2013e1138223012e04c200ec08d01f206fc146860105ca07dc2b480af0ae607141958571011200740ef85f3091a059c00f804f109202dc2058155167900b6016829b021e05d42434155809642f40aa402d805a0f8c159c2f908bd00b6137808d071a00b430181750f52117a016c26f011a03e4159802d090f123422fc26f011a0fc402580d884df0a9c009808d0e9a038c399826f261e4b54402930684df0234009874d0e66038c182872f08a205d40df8293054e0a7c152826f08be119424388050f524a52243c7a925751196025838e88bf00ac40291e884df4acc94392e324c2459c99993371bae4dfc13740ed81da088a1b8c47b06e104c63e5838f02624c6a1b5d2d50732) (ReplayFast.packedGroup 6 0xd346d88d172b4a05646d640599912336445180af112e008c6e6954913c2312c08f82d1006d0046144804b0052577c02b801d003219bc00f88170ffe0ee45e98d2b08f611dc23a83c9006e0d346d8826b088235a42d395a503d205641be82591b5a072c1a28010803b00a440587ff002a0a241e283cb04f20072029c673056e0284181401d802a0a24681803719f2296c42686991a020fd44a381ed003a33da014c029002a0a241e593c1006d00a6014805312f60a22029c029102e202c3ff881507724fa413b805305ce016442181d726a101660b3832918b6259c02c934f0f3a10343f6875f0e7a4f841c282ff000a15540b1852b025901660b382ff080d014e0298277104e4d447ae934f18b6259ca28879d081a52bc14081450fda2124119873d08120ffc1bf805901ea06a400240598096008c21c80a308da096405f405384ee01541b2802300a6210cb5b9357014a10241ff805d011a40dc132804b04664d1c140853901ca1f2c853911f142251fa029c365004619bc0258c5b12ce1cc402c877904921e749a9833b04ca01ac7108233268a0a0403c402984ee205c405881526922a54034802927d2012c337805300ce08cc140821d0f96008c9a79345014a4d4c03cc539006e11340a0843880cf033c9a794af0e2a1f2c19d85710009014e9a4816703460d140c092c305fe038a014c06700d24d243ee84690716205c4058815056a0d3407680530322012c337835300524fa403582c306b20ee41e788eb280a09647108e2d287e07ba035c34503024b0c71692c880530d3423482b504ee2a543c188170ffe20541dc847b005211dc23a847d10b611342d395a502b255b46d680e1194a07a409c843d18d5014e033806908d20ad4076834d04ee2a549a487dd102e202c3ff83b905120f3402980890fba1f840358469056a34a468e815f175207ac644867900f2101404240898fba1e2c16a82750342098407b82ae810b0a0413b84571e5a35f445185a5112e5b6c0b9824680f31f843c482c080d70d340ec843f02963ac4872814705a2281cac2405381da014c2188d1d02be169c338869b0bde007449b8ba9125610fcb5c811f1891014e68f8d1906ba014a033c069102e202c40a83b92bbe01ac03a83b305120f34033866f051234a45d48d170866511c03c4067abbe0a241d982811752511c17f81db26921f8423481c103be020400293490fc209dc413934f00ce010c188406babbe01aa03cc7c9082d01ae13e828880d3005414483cb04f1017e0ac801c80a705fc67f8bfc80770f9c00f4039879a34aa016c467064e399200ec17d082d002603c811a800b0fc400180fb0096029c07380f306420b7c12f819880070e34053805f0cde0a8400e8003015646d40348297000a0e240834005814e0a8400e8abb102a029c05591b500d20c840368053077a4cbc98a91a3251208fc382803b12a622ec46093df280a0ddc12b82c306b2207c2da84ab0a62003464a815b05be02440044003823a017c33780a7071a205407e8005265e4c541a8834f00720ef41b18dd7115a22c4459937d10f6221c1459289010a51dc4a9827305fa086c8d1838b00d603c4025808907e2000c850802d02da35dc6ba8368805b0bf4013818f01264efc75a802c810b4cbc706928880730a5c05340078b5a1042002c05f0109000e01c81e3000604ac04b8005000e09c456a80a8823b029c1c682a1023a007202fc0a7071a005414482a1003a017c08ec3f1036a069c242405f871a029c00a82a1003a0a2455d8d4d07e206d40cd91a300be075208ac21f01d9041e1b4800c803300645fd40ed857a2fea06fc02304de00da06dc04303ed01c621a8d4d249e01c4a0540bd886634a205ac2ab057e4542058c2ab051102761c981ba80a308ac04e400b8016493a027d5f305e9012621b8192805f50948da4011816a00bc008804904ca02c2008c0af002101260e18048802300440558051078d0046008802f071a0edc02481c32535004601780ab00220cb425d838c805f02ac00a82a7009e19bc05780111e02377c25d8455016a02f428b802f009603b423292a6817b005402592bd254a453422c91d8816b1644191404f838e041c0258015016a4a9c8ed804f015e0d4c076404f820e178400a816101c63acc02792ca816b041c1c340b1a57a4afc40c9296815706fc0244085870e19ba024c28700924fa400a807b87d2093202bc01501b1015607181611d8101260a480570092023400a866f00960a0410e8b1b00aa0edc04280ab2bbe01ea055c22301da08b202ac21d011a0a0458d86470646015c02480150cde012c02a85710ae6210c10780b080ab023410e82811636191c32480570092022400a866f0096045407694e704220bb4204811d038a085c0558055054a013c05a40ab802a08741408370810b087404682811636059c323805700920054337804b010a04541b080ed040608448598013054a0a7c1ff819900aa161c0c04085802a015c024804b010a577c06c408580ae0124025807b802a1faca7380d880af00441d684bb10710126046804907b6107c024808d01560f6c0e483f12aee25e2024c323002a19bc046804904ee0934140821d1636015c12e83b707e1015e1918ec10ae204ea024c0150cde021404686f90fd600ac09d807b0ae249fc2b983ed1002196a023c1a5068e)))) (q (q (ReplayFast.packedGroup 6 0xff40408393009601140c880af0022008c03d8037008e01261ee9004808f2c6c008802503f6387c1ee90ad21f64b6406580971711011610f8191015e0c8c0a4826502ce0a041c98081035e008c48b844d012e0e4c0fd8115008a42b488380cb01b23222022c08106661132016c0810379009602283ab015e08640128047002a00340408393072e0864011804f07fa0d6405180810432090c6e6889b11322204448810b00c20cc419a95a90059011e00a800d01020e4c0f080bf0022008c33b80a3020a00dc21a84632cfe395c9b84025872e08640238025089e086400893e9004606046e58091019630ca012c1e1017e009402493e91cc101269f48180808f0ff400f4045875602bc1fe8085072e011c136804907260e1c1ca800d01de03e40d78023043234a468b8ce51912366c1588453019622543689373066207fc2b38159008901260578047072e0ff4042821903c207ec0118677014634a46cd889511364dcc4408923035e3224065845701a23aa408181ff0c7603bc0ac853f08a212841cd80d32b164462023c34304320ff4023806f002a0034040839303f6012424c804f84fa037a024c06f009200540068081072607841a3816103821cd453f958b015614bc05d825b05520ee41ee80de809310dc02780db0382235cadd829d0091036e09485731d8901be00a800d086e0784162834301b6013c037825904b6235405380dd80f600da037c01503c20b141a1843705e1013ea03804e808f0054006843707fa08640f08047280e01bc1628343009d01be04083971f99011e1fe8219008e00540068393086e0e5c10c81e103f60b141a180db074201bc047855928ca037206dc343053e0122015c1b30055021606d82db0109036e04293e907560e5c06c83370196024401140d990b63292042c473003e10942278219088a03640088023010a0fdc19d8677014629a43b0876d0ee61ee41cb88951136225c1ad9373124623f42a184810c76045c75382eb018a04da06cc1670046215404281d105fe028c5348d690ec2164444d80970fe103564948fce81a70cbc1cd90a0819f02041c480f11f2503360668509044903361b480d301b65a02063c27f0cdd02561438094802f0a1c00b40bd850e0bba05cc28702f502d614381f4815b0a1c3cf40ab850e163a054c2870cc5029e10a8004814b1f2c05a400984120022049c16702c9024611889be80ef005403b401380262672046c425040d02260b38a18810f097caa5408582ce298a041c46b019901ee03d8bd101060d6403d81230f9600540a887b503e5020e6b3807b80f6020c1158679010a59bc3d8824f1ede33da042c22b085a1ec406a4083978601ee3db812706b21f2c00a815100f318948b7406b876e0012034c3d703e1019e285834680bf11743df405d888220941e9886680b3030c2e68322807b38542e18423006d008617483690e72149c12f821d0aca158c6c6876108f2142404182350b5e0082015c7eb007a00ac029801503da0c6c11580c6807b1fac00a8189007a0c8c025805304be00ac02e80ac807b00540c487eb231a016400a81890fd609948c68053091a00f415380811f7d00f6015803d0ae6039c85f405d80960d0c05f940120b501668d080ff0055009e0458087004d015e21280bc80a7005414440458502153201dc045029e02e201ccd691a562a145e9402998da0ce4695401d80863de2008c0110656007416d80af102a202c40b8029002a1ffc008801d00721f6c1d58055269e50fc3e582f9044e487a01cc28d10864d449ab80550e1200e411e87c68073075c17340298512004400e942b102e202c40a83c5079600a401682fd06464edc3ef966d2856178413280551a461e249a7932f01d228d4053946b251100b601b8e1f18f900a61e283cd00220074a158ce4803b0074008828d005200b4426807b0067005414483c50796296c680803704560fd44a38e1f17e633dc63e869d024a19cc66c80eb114600e4622402d9a56340c00a83c5044100a6008803b00220ee400a96cd08ba0a24b3483cb284200dcad48331005206545b982e1128e3dbc0978761182a014c5ee4029802a0a241e580372b520cc41a680112d9a0ee422e966928420074014884d08b61a740168bd11ede04bc0b38947170e336406582b7114e220446782ff06260c34040810900661e0c13481010b220e5c1d3809f287500e65e088972a92008a016c011003a00a434e845b002a0a241e580372b520cc41a696cd07721174b3494211ede04bc66c80cb1146225c016824302ce251c17f8c61021200cc0f38397013e0a42016c0a1085e07e40d5841480530ee4695801504425b3422e83cb184a59a4a10803717a63dbcad4834d18da0cc409782b7014210bc0658415186206ac44a81f8803b004414683b908e611ec1e183cd10aa0f24110804b003e340c01b8bd302ce03e40bc95df069a104c11980f51b5a00643b0859100460c5c65340118052004400e83c31c61007600e80290022007c0b38ce51a3a0efc0258329006e036400c894711ca345a008c029003a007c40587ff077200441e6803904fa347434c894704d6345c3dd802d0032087c3a2402d9a3a0ecc016805f17510046014801d003e059c40b87ff07720a2402595df0cde006402b801110aa116c5d4805900ba00dc12888a3112e2784057802280bb) (q (ReplayFast.packedGroup 6 0x12c05e400580960024003833b002a0df40098435293a00140c894252942005c01d801b001e0304049802b2a3a01da00dc301000d005e0098e1f000612647b78343058d00560098435293a0014003819105e60c7c19d942500765284180800f801a000c0c382390efe41647ca819f21150016002800680130f74009400781020e4c001801300220122002c33b00060644002811104f500160018005009a09ea002c19102ea3802001c3ab000e004c0c8800506860a84145800908ba00540019123076a3eec098810f001e1f2cb6582e105ba0b4a007c00d002e004a001c00d002a00240c88005052e004c02580070006043c3f2802f059a003c00bc2f30329003e3e592910876018a001c0150026001c0c88005068242b41528331035a0edc0078002802b004c0048191000a001ca15813100d100260098191000a0d0400382a5215a0054004804b021e00bc1a18099052e0a8403e8021001a004c1a1801b032a0b8c1694009801a001c0c8810f182a004c02583930182002200ac02b276e259c03583b7001f0da4a8f40058322001c009800f021e001401593b700aa259c03583b70086547cb408368800b0644003800f021e04c400983d7008225fc0c8806d0526023c0218004801f012c0068007182a06441c9807d002600bc007882d018210ecb118015002e30945f980330dda29c401b842f07ba25dc12c8bdc802f00345b940158322001ca10400f801a001c60a839300130034003807d03222dcca108c2308660052003c013032208a41fa8d4d08c254240128359000e2aeca718009002e1f2c15582bf014a44ec07990508013004c9278191000e5a04021800f08c25424a718025079635341fa822903b60d0c15082a5019a01ec011877f0502029c00480c8802f064400380131a9a005c1eb924f2d02010c55d845508c2588c0208401014e038c14983b0800f004c6a68229004a0d640c8808b29720f2c92783f5004e066403d80230646007428980ef000e1864a528f6f07ae50048434025815e0092013c30103220332012c01308c2353492781db032200941408037086a4dc41ee8297281200a403880170b52009c104809b015100a614082cd007e082402f40258026493c1148199004a313400f402587de004a00fc01307ea1f2c114877f15ea079483580512155004e00f8319006a004a00ec45505761424182401380262ea40c88029005a007c012801d0102004c11b843901122e1c19c8e5d1f89007623780b3003a3af40539143076e3aca012c32b0051007e012803501020e4c01680290322084c00f8df3088e0e8c34883e5200900d619d8028805b00345fd800d079a08dc014801316e603b400c89472cc25ad422383af073e0e7401b87610f56112452d892117c2108401c84810692047c47d88fd0242238c463809f146e1b8c18d80d717b900a6006802901da00a400980350871000621e800104c602e2014c04b0052004c0068ba9028601d45b94029801a004c014802d16e500e60068237088e004c00c83af073e0e7452d84491242016a016c1d9015e059c01696b52cc25b2c94896770ec602d40568ec10ad60742016c00d003200a602581db104a059c08c80258026050c5d44015802229c2009c01500520094009844d079a08ac1298a8502b2225c47e885b18d60534621820d006e340410080d8804b00b400a822b1a2e049400883ab0049004e014801503c2064400987cb02a20afc058885b00f2359a009c00d079a00a402b8015045611343398253150a189453881591132225c03e892d11fa215442d8d79184628e406180391a0240ec046824b0cde0cc40868013036100e6a1580c6805b00a402b80150456223c44b957d089900a600a822b005200b468b8039111e225c1028bc1004500e60168029002a345c0b3822b0072226410281e70046027c3bb808680730034016822b002a345c092862500522fec0448d2b0ce624b449c8039008a19bc023897b004a06e40ac803c808f09640ed844508ce0d340c1895100ba460c0db40458eb609fc672403d801a00a40168bfb002a345c09286250ce6076c222803d0f560fda01ec92d104a059c2e185a50152550cafa84cf048900e6006892d11ba00540168d17024a189401482c3045609f401b81bd037210ac46f83250dda1ed42f5807f06960db40b5888906ed00b60148167002a08ac01c8037007a19cc1298a85064a1ed40ac88990cde2244496802d012900f60068c1501120a0a01cc00d0052005442a8bc104d6104c01187ab0f7619dc534876311322244496802d182a01d46b4402d879a08ac1298625024a170c20b8159004a169433784cf2be900a6006882502ce005411581e1032200440148bfb1a2e120c62581db0ce6189409281e7085e29c444c88bf00fa02044968159007a16942d380a90cde0b64afa8169067a133c03380bf048a11b403983ff0806065a014c011002a0784212885505b635a401c802918da019444d80a1029a0fcc464803704ce0b5a012c3930059005619d80b7001a02041c98015079a08ac2c8825f0046013c0518a69113622644408891020602740628159128e42cc15e4015815e0cec04083930456013c0ae800d015e008c051833b01020e4c115804f072e2fec4a380571582226c44090df020500360258025015e0114006801507fa10e2022c3ab06a6) (ReplayFast.packedGroup 3 0x1934007801308c2542492781db000600140ce818d00020bdc0c8800b04ca062c56781131c320e4c040848b1aee12cc20e8fb10046033c808950b0a760552004c01308c2493c000819103a208240058008801f004c92781db050202dc10495e10502004c2308001032219642d483a4801315b41d2400186a60004009800907ea001417b80af01b9000600980092d9a353492783f503b600140c8843507a20b341a6822f2b52171c0418001081e3122004c011002600241eb800d182a003c0028015045644c200ac00d000a004c17b8b72801f0034009800505ee106a004c9610025001e3bf800303fa1b12002c0050322))) (q (ReplayFast.packedGroup 2 0x14000819d0322004c17b80af030a0cfc7bd942101a9001e009800505ee00040c8800900060674057818507fa159c1048007171609547628f7b13860ae2003c00d0026001417b800103220024001819d015e06141fe8007047500261af801307fa001417b800f00f6002421a8437017e007a004c3230012) (q (ReplayFast.packedGroup 1 0x64000c053001a0004009800505ee000c0c8819d07fa0024057818502920a0460a8625000e061c3bf8030800f0034004800702920a0460a86250006) (ReplayFast.packedGroup 0 0xc02c800300020fa41944003801a000407682db001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36739 : (runProg 6 (evenMask 217) (s36739,get4 s36739 0) p36739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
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
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3060 60),Z6829,(R u1 Z3 1)⟩,⟨Z746,Z4227,(R Z7450 u80 80),Z746⟩,⟨(R u93 Z1485 93),Z5268,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2238 u108 108),Z6122,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u8 Z159 8),Z3395,Z6982,(R u8 Z159 8)⟩,⟨(R u84 Z1016 84),Z4506,(R Z7590 u108 108),(R u84 Z1016 84)⟩,⟨Z1627,Z5531,Z1627,Z1627⟩,⟨(R u109 Z2359 109),(R (R Z6321 u80 80) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z374 8),Z3620,Z7125,(R u8 Z374 8)⟩,⟨Z1155,Z4904,Z7725,Z1155⟩,⟨Z1839,(R (R Z5703 u56 56) u120 120),Z1839,Z1839⟩,⟨(R u49 Z2530 49),Z6502,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z556,Z3868,Z7308,Z556⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨(R u103 Z2021 103),Z5956,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2786 u120 120),Z6696,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3124 29) 45),Z6851,(R u65 Z30 65)⟩,⟨Z783,Z4330,(R (R Z7469 u80 80) u108 108),Z783⟩,⟨(R u29 Z1501 29),Z5306,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2256 60),(R Z6174 u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3460,(R Z7016 u108 108),(R u8 Z261 8)⟩,⟨(R u84 Z1032 84),(R (R Z4539 u56 56) u120 120),Z7641,(R u84 Z1032 84)⟩,⟨Z1712,Z5579,Z1712,Z1712⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6354,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z465,Z3674,Z7160,Z465⟩,⟨Z1190,(R (R Z4962 u56 56) u120 120),Z7757,Z1190⟩,⟨(R Z1869 u108 108),Z5742,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2579 49),(R Z6543 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z574,Z4088,Z7375,Z574⟩,⟨Z1394,Z5137,Z1394,Z1394⟩,⟨Z2067,Z5994,Z2067,Z2067⟩,⟨(R u113 Z2928 113),Z6740,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3237,Z6889,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4384,Z7504,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5443,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2307 45),Z6218,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z298,Z3505,(R Z7068 u80 80),Z298⟩,⟨Z1091,Z4604,Z7664,Z1091⟩,⟨(R Z1786 u39 39),Z5610,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2457,Z6414,Z2457,Z2457⟩⟩,⟨⟨Z499,Z3729,Z7203,Z499⟩,⟨(R u84 Z1232 84),Z5011,Z7792,(R u84 Z1232 84)⟩,⟨Z1947,Z5777,Z1947,Z1947⟩,⟨(R u113 Z2617 113),Z6582,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z594,Z4136,(R Z7411 u80 80),Z594⟩,⟨Z1419,Z5173,Z1419,Z1419⟩,⟨Z2158,Z6030,Z2158,Z2158⟩,⟨Z2990,(R Z6779 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,(R Z6935 u80 80),(R u1 Z101 1)⟩,⟨(R u84 Z924 84),(R (R Z4455 u56 56) u120 120),(R Z7532 u108 108),(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2326 109),Z6288,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z358 8),Z3570,Z7089,(R u8 Z358 8)⟩,⟨Z1128,Z4687,Z7695,Z1128⟩,⟨Z1823,Z5657,Z1823,Z1823⟩,⟨(R u113 Z2513 113),Z6462,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z522,Z3799,Z7251,Z522⟩,⟨Z1318,(R (R Z5052 u56 56) u120 120),Z7846,Z1318⟩,⟨Z1971,(R (R Z5843 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2734,(R Z6632 u108 108),Z2734,Z2734⟩⟩,⟨⟨Z671,Z4182,(R Z7430 u80 80),Z671⟩,⟨(R u84 Z1453 84),(R (R Z5231 u56 56) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2189,(R Z6074 u108 108),Z2189,Z2189⟩,⟨Z3043,Z6798,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u60 Z3064 60) 64),Z6836,(R u1 Z18 1)⟩,⟨Z767,(R (R Z4239 u56 56) u120 120),(R Z7455 u80 80),Z767⟩,⟨(R u93 Z1489 93),Z5275,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z6134,Z2243,Z2243⟩⟩,⟨⟨(R u84 Z181 84),Z3422,Z6986,(R u84 Z181 84)⟩,⟨(R u84 Z1020 84),Z4512,(R Z7612 u108 108),(R u84 Z1020 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5538 u56 56) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2363 109),(R Z6326 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u8 Z378 8),Z3639,Z7131,(R u8 Z378 8)⟩,⟨Z1166,Z4915,Z7735,Z1166⟩,⟨Z1848,(R (R Z5713 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2550 113),Z6514,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z561,Z3879,(R Z7336 u108 108),Z561⟩,⟨Z1359,Z5108,Z1359,Z1359⟩,⟨(R u103 Z2026 103),Z5966,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2827 103),Z6715,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨Z35,(R u109 (R u93 Z3150 93) 109),Z6857,Z35⟩,⟨Z787,Z4351,(R Z7476 u80 80),Z787⟩,⟨(R u29 Z1505 29),Z5418,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2260,Z6184,Z2260,Z2260⟩⟩,⟨⟨Z272,Z3465,Z7022,Z272⟩,⟨(R u84 Z1036 84),Z4550,Z7646,(R u84 Z1036 84)⟩,⟨Z1736,Z5586,Z1736,Z1736⟩,⟨(R u109 Z2420 109),Z6366,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z478,Z3707,(R Z7173 u80 80),Z478⟩,⟨Z1197,Z4979,(R Z7769 u108 108),Z1197⟩,⟨(R u109 Z1905 109),(R (R Z5748 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z6550,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z578,(R (R Z4106 u56 56) u120 120),Z7390,Z578⟩,⟨Z1402,(R (R Z5144 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2110 109),(R Z6002 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,Z6745,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3261 u128 128),Z6907,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4408 u56 56) u120 120),Z7509,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z6246,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z306 8),Z3531,(R Z7072 u80 80),(R u8 Z306 8)⟩,⟨Z1108,Z4615,(R Z7670 u108 108),Z1108⟩,⟨(R Z1791 u39 39),Z5618,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6424 u108 108),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z503,Z3738,Z7212,Z503⟩,⟨(R u29 Z1255 29),(R (R Z5017 u56 56) u120 120),Z7810,(R u29 Z1255 29)⟩,⟨Z1951,(R (R Z5785 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u84 Z2664 84),Z6592,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4147,(R Z7415 u80 80),(R (R Z614 u80 80) u108 108)⟩,⟨(R u60 Z1426 60),Z5182,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2170,(R Z6042 u80 80),Z2170,Z2170⟩,⟨(R Z2994 u124 124),(R Z6783 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3335,(R Z6940 u80 80),(R u65 Z115 65)⟩,⟨Z936,Z4466,Z7540,Z936⟩,⟨(R u93 Z1592 93),Z5502,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),(R Z6301 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z362 8),Z3578,(R Z7100 u108 108),(R u8 Z362 8)⟩,⟨Z1135,(R (R Z4696 u56 56) u120 120),Z7702,Z1135⟩,⟨Z1827,Z5662,Z1827,Z1827⟩,⟨(R u113 Z2517 113),Z6470,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z537,Z3816,Z7259,Z537⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨(R u103 Z2004 103),(R (R Z5849 u56 56) u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2757 u56 56),(R Z6641 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z694,Z4194,(R Z7435 u80 80),Z694⟩,⟨(R u29 Z1469 29),Z5242,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R Z3047 u124 124),Z6807,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 Z3068 60),(R Z6841 u108 108),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),Z4250,(R Z7459 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2248 60),(R Z6144 u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3434,Z6995,(R u1 Z195 1)⟩,⟨(R u84 Z1024 84),Z4526,Z7625,(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R Z6336 u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z434 65),Z3645,Z7139,(R u65 Z434 65)⟩,⟨Z1171,Z4926,(R Z7741 u108 108),Z1171⟩,⟨Z1856,(R (R Z5721 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6528,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z565,Z4050,(R Z7346 u108 108),Z565⟩,⟨Z1369,Z5118,Z1369,Z1369⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨Z2831,Z6723,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3183,(R Z6864 u108 108),(R u1 Z39 1)⟩,⟨(R u8 Z791 8),Z4362,(R Z7484 u80 80),(R u8 Z791 8)⟩,⟨(R u29 Z1509 29),Z5426,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2297 45),Z6196,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z290,Z3491,Z7034,Z290⟩,⟨(R u84 Z1040 84),Z4571,Z7652,(R u84 Z1040 84)⟩,⟨Z1759,Z5596,Z1759,Z1759⟩,⟨(R u109 Z2424 109),Z6382,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z486,Z3713,(R Z7191 u80 80),Z486⟩,⟨Z1201,Z4991,(R Z7777 u108 108),Z1201⟩,⟨Z1924,(R (R Z5757 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z582,Z4116,(R Z7401 u80 80),Z582⟩,⟨Z1408,Z5150,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6010,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),(R Z6757 u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨Z87,(R u64 Z3268 64),Z6914,Z87⟩,⟨(R Z904 u20 20),Z4422,Z7514,(R Z904 u20 20)⟩,⟨(R u29 Z1564 29),Z5467,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6260,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z343,Z3542,(R Z7076 u80 80),Z343⟩,⟨Z1116,Z4655,Z7680,Z1116⟩,⟨(R u103 Z1808 103),Z5636,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z508,Z3761,Z7235,Z508⟩,⟨(R u93 Z1287 93),(R (R Z5025 u56 56) u120 120),(R Z7821 u108 108),(R u93 Z1287 93)⟩,⟨Z1961,Z5800,Z1961,Z1961⟩,⟨(R u49 Z2682 49),Z6606,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z618,Z4156,(R Z7421 u80 80),Z618⟩,⟨Z1440,(R (R Z5188 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨Z2999,(R Z6787 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3351,Z6947,(R u65 Z125 65)⟩,⟨(R Z959 u20 20),Z4472,Z7559,(R Z959 u20 20)⟩,⟨Z1604,Z5516,Z1604,Z1604⟩,⟨(R u45 Z2335 45),(R Z6307 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3593,Z7113,(R u8 Z366 8)⟩,⟨Z1142,(R (R Z4714 u56 56) u120 120),Z7709,Z1142⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨Z2522,Z6482,Z2522,Z2522⟩⟩,⟨⟨Z543,Z3824,Z7285,Z543⟩,⟨Z1337,Z5068,Z1337,Z1337⟩,⟨(R u103 Z2009 103),(R (R Z5859 u56 56) u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2777,Z6656,Z2777,Z2777⟩⟩,⟨⟨(R Z718 u80 80),Z4203,(R Z7439 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),Z5249,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2213,Z6096,Z2213,Z2213⟩,⟨Z3051,Z6819,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3072 60),Z6846,(R u65 Z26 65)⟩,⟨(R u8 Z779 8),Z4318,(R Z7464 u80 80),(R u8 Z779 8)⟩,⟨(R u93 Z1497 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2252 60),Z6154,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3454,Z7003,(R u65 Z232 65)⟩,⟨(R u84 Z1028 84),Z4534,(R Z7636 u108 108),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),(R Z6342 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3652,(R Z7152 u108 108),(R u65 Z447 65)⟩,⟨Z1177,Z4956,(R Z7750 u108 108),Z1177⟩,⟨(R Z1865 u108 108),Z5736,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2558 113),Z6538,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z570,Z4066,Z7360,Z570⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨(R (R Z2051 u39 39) u56 56),Z5986,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2893,(R Z6733 u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3208 u128 128),Z6875,(R u1 Z44 1)⟩,⟨(R u8 Z795 8),Z4368,(R Z7494 u108 108),(R u8 Z795 8)⟩,⟨(R u93 Z1529 93),Z5436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2302 45),(R Z6208 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3498,Z7056,(R Z294 u72 72)⟩,⟨(R u93 Z1070 93),Z4587,Z7657,(R u93 Z1070 93)⟩,⟨Z1763,(R (R Z5604 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u64 Z2449 64),Z6404,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z492,Z3719,(R Z7197 u80 80),Z492⟩,⟨(R u8 Z1215 8),Z5003,Z7782,(R u8 Z1215 8)⟩,⟨Z1940,Z5772,Z1940,Z1940⟩,⟨(R u113 Z2613 113),(R Z6574 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z588,Z4123,(R Z7405 u80 80),Z588⟩,⟨Z1413,(R (R Z5161 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨Z2978,Z6766,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 (R u60 Z3276 60) 64),Z6927,(R u1 Z91 1)⟩,⟨(R u84 Z920 84),Z4443,Z7520,(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z5475,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z6274,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3563,Z7083,(R u8 Z354 8)⟩,⟨Z1121,Z4667,(R Z7690 u108 108),Z1121⟩,⟨Z1819,Z5645,Z1819,Z1819⟩,⟨(R u113 Z2509 113),Z6452,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z512,Z3774,Z7243,Z512⟩,⟨Z1307,(R (R Z5043 u56 56) u120 120),Z7835,Z1307⟩,⟨Z1965,Z5810,Z1965,Z1965⟩,⟨(R u113 Z2719 113),Z6616,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4171,(R Z7426 u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5212,Z1445,Z1445⟩,⟨(R Z2185 u108 108),Z6064,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,(R Z6791 u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3359,Z6974,(R u65 Z129 65)⟩,⟨(R u84 Z970 84),Z4495,Z7576,(R u84 Z970 84)⟩,⟨Z1623,Z5526,Z1623,Z1623⟩,⟨(R u45 Z2339 45),(R Z6311 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z370 8),Z3613,Z7119,(R u8 Z370 8)⟩,⟨Z1146,(R (R Z4719 u56 56) u120 120),(R Z7716 u108 108),Z1146⟩,⟨Z1835,(R (R Z5694 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2526 49),Z6488,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z548,Z3854,(R Z7299 u80 80),Z548⟩,⟨Z1348,Z5088,Z1348,Z1348⟩,⟨(R u103 Z2013 103),(R (R Z5871 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2781 u120 120),Z6674,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z722,Z4211,(R Z7445 u80 80),Z722⟩,⟨(R u29 Z1478 29),Z5263,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2232,(R Z6112 u80 80),Z2232,Z2232⟩,⟨(R u60 Z3056 60),Z6824,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3061 60),Z6830,(R u1 Z5 1)⟩,⟨Z747,Z4234,(R Z7451 u80 80),Z747⟩,⟨(R u93 Z1486 93),Z5270,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2239 u108 108),Z6128,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R Z165 u20 20),Z3399,Z6983,(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4507,Z7592,(R u84 Z1017 84)⟩,⟨Z1643,Z5532,Z1643,Z1643⟩,⟨(R u109 Z2360 109),(R (R Z6322 u80 80) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z375 8),Z3632,Z7126,(R u8 Z375 8)⟩,⟨Z1158,Z4906,Z7730,Z1158⟩,⟨Z1840,(R (R Z5704 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2531 49),Z6504,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z557,Z3875,(R Z7313 u108 108),Z557⟩,⟨Z1356,Z5096,Z1356,Z1356⟩,⟨(R u103 Z2022 103),Z5958,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6704,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3125 29) 45),Z6853,(R u65 Z31 65)⟩,⟨Z784,Z4332,(R (R Z7470 u80 80) u108 108),Z784⟩,⟨(R u29 Z1502 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2257,(R Z6176 u80 80),Z2257,Z2257⟩⟩,⟨⟨(R u8 Z262 8),Z3462,(R Z7017 u108 108),(R u8 Z262 8)⟩,⟨(R u84 Z1033 84),(R (R Z4540 u56 56) u120 120),Z7643,(R u84 Z1033 84)⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u109 Z2411 109),Z6356,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z471,Z3675,Z7161,Z471⟩,⟨Z1193,Z4967,Z7760,Z1193⟩,⟨(R Z1870 u108 108),(R (R Z5743 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2586 49),(R Z6544 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z575,Z4094,(R Z7377 u108 108),Z575⟩,⟨Z1395,Z5139,Z1395,Z1395⟩,⟨(R (R Z2082 u72 72) u120 120),Z5996,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2933 113),(R Z6741 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3258 u128 128),Z6893,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4388,(R Z7505 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5449,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2308 45),Z6228,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3506,(R Z7069 u80 80),(R Z299 u72 72)⟩,⟨Z1095,(R (R Z4606 u56 56) u120 120),(R Z7667 u108 108),Z1095⟩,⟨(R Z1787 u39 39),(R (R Z5613 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6416,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z500,Z3733,Z7204,Z500⟩,⟨(R u84 Z1238 84),Z5014,(R Z7797 u108 108),(R u84 Z1238 84)⟩,⟨Z1948,Z5778,Z1948,Z1948⟩,⟨Z2626,Z6584,Z2626,Z2626⟩⟩,⟨⟨Z599,Z4138,(R Z7412 u80 80),Z599⟩,⟨(R u60 Z1420 60),(R (R Z5174 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2159,Z6034,Z2159,Z2159⟩,⟨Z2991,(R Z6780 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,(R Z6936 u80 80),(R u1 Z102 1)⟩,⟨Z926,(R (R Z4456 u56 56) u120 120),Z7533,Z926⟩,⟨(R u93 Z1583 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2328 109),(R Z6294 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3572,Z7092,(R u8 Z359 8)⟩,⟨Z1131,Z4691,(R Z7698 u108 108),Z1131⟩,⟨Z1824,Z5658,Z1824,Z1824⟩,⟨(R u113 Z2514 113),Z6463,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z531,Z3810,Z7254,Z531⟩,⟨Z1321,(R (R Z5053 u56 56) u120 120),Z1321,Z1321⟩,⟨Z1972,Z5845,Z1972,Z1972⟩,⟨Z2744,(R Z6634 u108 108),Z2744,Z2744⟩⟩,⟨⟨Z682,Z4183,(R Z7431 u80 80),Z682⟩,⟨(R u84 Z1456 84),Z5233,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2197,(R Z6076 u108 108),Z2197,Z2197⟩,⟨Z3044,(R Z6799 u108 108),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u60 Z3065 60) 64),Z6837,(R u65 Z19 65)⟩,⟨Z768,(R (R Z4240 u56 56) u120 120),(R Z7456 u80 80),Z768⟩,⟨(R u93 Z1490 93),Z5276,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2244,Z6136,Z2244,Z2244⟩⟩,⟨⟨(R u84 Z183 84),Z3427,Z6987,(R u84 Z183 84)⟩,⟨(R u84 Z1021 84),Z4516,(R Z7614 u108 108),(R u84 Z1021 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5540,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2364 109),(R Z6328 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z379 8),Z3641,Z7134,(R u8 Z379 8)⟩,⟨Z1167,Z4916,Z7736,Z1167⟩,⟨Z1850,Z5715,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z6516,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z562,Z3880,Z7340,Z562⟩,⟨Z1360,Z5110,Z1360,Z1360⟩,⟨(R u103 Z2027 103),(R Z5970 u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2828,(R Z6716 u80 80),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3151 93) 109),Z6860,(R u1 Z36 1)⟩,⟨(R u8 Z788 8),(R (R Z4354 u56 56) u120 120),(R Z7477 u80 80),(R u8 Z788 8)⟩,⟨(R u29 Z1506 29),Z5420,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2261 60),Z6186,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z281,Z3467,Z7028,Z281⟩,⟨(R u84 Z1037 84),Z4551,Z7647,(R u84 Z1037 84)⟩,⟨Z1737,Z5587,Z1737,Z1737⟩,⟨(R u109 Z2421 109),Z6368,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z480,Z3708,(R Z7181 u108 108),Z480⟩,⟨Z1198,Z4980,Z7770,Z1198⟩,⟨(R u109 Z1906 109),(R (R Z5749 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z6552,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z579,(R (R Z4107 u56 56) u120 120),(R Z7398 u80 80),Z579⟩,⟨Z1404,Z5146,Z1404,Z1404⟩,⟨(R u109 Z2115 109),(R Z6004 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,Z6748,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3263,Z6908,(R u65 Z69 65)⟩,⟨Z883,Z4414,Z7510,Z883⟩,⟨(R u29 Z1554 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z6248,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3536,(R Z7073 u80 80),(R u8 Z308 8)⟩,⟨Z1111,Z4619,(R Z7671 u108 108),Z1111⟩,⟨(R u103 Z1796 103),Z5620,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6428,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z504,Z3756,(R Z7220 u108 108),Z504⟩,⟨(R u29 Z1260 29),Z5019,(R Z7818 u108 108),(R u29 Z1260 29)⟩,⟨Z1954,Z5788,Z1954,Z1954⟩,⟨(R u84 Z2670 84),Z6596,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z615 u108 108),Z4150,(R (R Z7416 u80 80) u108 108),(R Z615 u108 108)⟩,⟨(R u60 Z1429 60),(R (R Z5183 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2171,Z6046,Z2171,Z2171⟩,⟨(R Z2995 u124 124),(R Z6784 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3337,(R Z6941 u80 80),(R u65 Z116 65)⟩,⟨Z954,Z4467,(R Z7546 u108 108),Z954⟩,⟨(R u93 Z1593 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2332 45),(R Z6302 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z363 8),Z3582,Z7104,(R u8 Z363 8)⟩,⟨Z1137,Z4702,Z7703,Z1137⟩,⟨Z1828,Z5666,Z1828,Z1828⟩,⟨(R u113 Z2518 113),Z6472,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z538,Z3818,Z7263,Z538⟩,⟨Z1330,Z5064,Z1330,Z1330⟩,⟨(R u103 Z2006 103),Z5852,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2768,(R Z6644 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z695,Z4196,(R Z7436 u80 80),Z695⟩,⟨(R u29 Z1470 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2210,Z6086,Z2210,Z2210⟩,⟨(R Z3048 u124 124),Z6809,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u60 Z3069 60) 64),Z6842,(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z4251,(R (R Z7461 u80 80) u108 108),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5292,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2249,Z6146,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z221 65),Z3439,Z6999,(R u65 Z221 65)⟩,⟨(R u84 Z1025 84),Z4527,Z7633,(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5555 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),(R Z6338 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3647,Z7142,(R u65 Z440 65)⟩,⟨Z1172,Z4927,Z7742,Z1172⟩,⟨Z1857,Z5732,Z1857,Z1857⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z566,Z4051,Z7351,Z566⟩,⟨Z1370,Z5120,Z1370,Z1370⟩,⟨(R u8 Z2043 8),Z5980,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2832 103),(R Z6724 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3205 u128 128),(R Z6865 u108 108),(R u1 Z41 1)⟩,⟨(R u8 Z792 8),Z4363,(R Z7486 u80 80),(R u8 Z792 8)⟩,⟨(R u29 Z1510 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2298 45),Z6198,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z291,Z3493,Z7039,Z291⟩,⟨(R u84 Z1041 84),(R (R Z4575 u56 56) u120 120),(R Z7653 u108 108),(R u84 Z1041 84)⟩,⟨Z1760,Z5597,Z1760,Z1760⟩,⟨Z2435,Z6386,Z2435,Z2435⟩⟩,⟨⟨Z488,Z3715,(R Z7192 u80 80),Z488⟩,⟨Z1203,Z4996,(R Z7778 u108 108),Z1203⟩,⟨Z1931,Z5759,Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z6570,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z583,Z4119,(R Z7402 u80 80),Z583⟩,⟨Z1409,(R (R Z5153 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2133,Z6012,Z2133,Z2133⟩,⟨(R u60 Z2961 60),Z6759,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u60 Z3270 60) 64),(R Z6917 u80 80),Z88⟩,⟨(R Z905 u20 20),Z4426,(R Z7515 u108 108),(R Z905 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z6264,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3545,(R Z7078 u80 80),(R u103 Z344 103)⟩,⟨Z1117,(R (R Z4659 u56 56) u120 120),Z7685,Z1117⟩,⟨(R u103 Z1809 103),Z5637,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z509,Z3763,Z7238,Z509⟩,⟨(R u93 Z1292 93),Z5036,(R Z7824 u108 108),(R u93 Z1292 93)⟩,⟨Z1962,Z5802,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6608,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4162,(R Z7423 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1441 84),(R (R Z5189 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2182,Z6058,Z2182,Z2182⟩,⟨(R u60 Z3005 60),(R Z6788 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,(R Z6952 u108 108),(R u65 Z126 65)⟩,⟨(R Z960 u20 20),Z4476,(R Z7571 u108 108),(R Z960 u20 20)⟩,⟨Z1606,(R (R Z5517 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2336 45),(R Z6308 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z367 8),Z3594,Z7115,(R u8 Z367 8)⟩,⟨Z1143,(R (R Z4715 u56 56) u120 120),(R Z7712 u108 108),Z1143⟩,⟨Z1832,Z5675,Z1832,Z1832⟩,⟨(R u49 Z2523 49),Z6484,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z544,Z3825,(R Z7293 u80 80),Z544⟩,⟨Z1343,(R (R Z5069 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u103 Z2010 103),(R (R Z5864 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2778,Z6660,Z2778,Z2778⟩⟩,⟨⟨(R Z719 u80 80),Z4206,(R Z7441 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2229,Z6102,Z2229,Z2229⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6820,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3076 60),Z6848,(R u65 Z27 65)⟩,⟨Z780,Z4319,(R Z7465 u80 80),Z780⟩,⟨(R u93 Z1498 93),Z5302,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2253,Z6156,Z2253,Z2253⟩⟩,⟨⟨(R u65 Z233 65),Z3455,Z7007,(R u65 Z233 65)⟩,⟨(R u84 Z1029 84),Z4535,Z7637,(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2395 45),(R Z6343 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z452 65),Z3656,(R Z7154 u108 108),(R u65 Z452 65)⟩,⟨Z1178,Z4957,(R Z7751 u108 108),Z1178⟩,⟨(R Z1866 u108 108),Z5737,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2575,Z6539,Z2575,Z2575⟩⟩,⟨⟨Z571,Z4070,(R Z7363 u108 108),Z571⟩,⟨Z1383,Z5132,Z1383,Z1383⟩,⟨(R u103 Z2057 103),Z5988,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2916,Z6734,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3209,Z6876,(R u1 Z45 1)⟩,⟨Z796,Z4370,Z7501,Z796⟩,⟨(R u93 Z1530 93),Z5438,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),Z6210,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3500,Z7059,(R Z295 u72 72)⟩,⟨(R u93 Z1076 93),Z4588,Z7658,(R u93 Z1076 93)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u64 Z2452 64),Z6408,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z496,Z3721,(R Z7199 u80 80),Z496⟩,⟨(R (R Z1223 u20 20) u56 56),Z5005,Z7785,(R (R Z1223 u20 20) u56 56)⟩,⟨Z1943,Z5773,Z1943,Z1943⟩,⟨(R u113 Z2614 113),(R Z6576 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z590,Z4130,(R Z7406 u80 80),Z590⟩,⟨Z1414,Z5163,Z1414,Z1414⟩,⟨Z2152,Z6020,Z2152,Z2152⟩,⟨Z2979,Z6770,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 (R u60 Z3277 60) 64),Z6930,(R u1 Z92 1)⟩,⟨(R u84 Z921 84),Z4450,Z7522,(R u84 Z921 84)⟩,⟨(R u29 Z1569 29),Z5476,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2323 109),Z6276,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u8 Z355 8),Z3564,Z7084,(R u8 Z355 8)⟩,⟨Z1124,Z4670,Z7691,Z1124⟩,⟨Z1820,(R (R Z5648 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2510 113),Z6454,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z516,Z3793,Z7245,Z516⟩,⟨Z1309,(R (R Z5047 u56 56) u120 120),Z7840,Z1309⟩,⟨Z1966,(R (R Z5812 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z6629 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4174 u56 56) u120 120),(R (R Z7427 u80 80) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1447 84),Z5213,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2186 u108 108),Z6066,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3037,Z6794,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,(R Z6975 u108 108),(R u65 Z130 65)⟩,⟨(R u84 Z971 84),(R (R Z4498 u56 56) u120 120),(R Z7581 u108 108),(R u84 Z971 84)⟩,⟨(R u64 Z1624 64),Z5527,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2356 109),(R Z6314 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z371 8),Z3614,(R Z7121 u108 108),(R u8 Z371 8)⟩,⟨Z1147,(R (R Z4720 u56 56) u120 120),Z7720,Z1147⟩,⟨Z1836,(R (R Z5698 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z6494,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z550,Z3860,(R (R Z7300 u80 80) u108 108),Z550⟩,⟨Z1349,Z5089,Z1349,Z1349⟩,⟨(R u103 Z2015 103),(R Z5926 u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2782 u120 120),Z6678,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z724,Z4215,(R (R Z7446 u80 80) u108 108),Z724⟩,⟨(R u29 Z1479 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6825,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 Z3062 60),(R Z6832 u108 108),(R u1 Z9 1)⟩,⟨Z748,Z4235,(R Z7453 u80 80),Z748⟩,⟨(R u93 Z1487 93),Z5271,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2240 u108 108),Z6130,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u84 Z175 84),Z3401,Z6984,(R u84 Z175 84)⟩,⟨(R u84 Z1018 84),Z4510,Z7594,(R u84 Z1018 84)⟩,⟨(R Z1653 u80 80),Z5536,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2361 109),(R (R Z6323 u80 80) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z376 8),Z3633,Z7128,(R u8 Z376 8)⟩,⟨Z1161,Z4910,Z7733,Z1161⟩,⟨Z1845,Z5707,Z1845,Z1845⟩,⟨(R u49 Z2532 49),(R Z6508 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z559,Z3877,Z7323,Z559⟩,⟨Z1357,Z5097,Z1357,Z1357⟩,⟨(R u103 Z2024 103),Z5962,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2805,Z6713,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3141 93) 109),Z6854,(R u65 Z32 65)⟩,⟨(R u8 Z785 8),Z4334,(R (R Z7471 u80 80) u108 108),(R u8 Z785 8)⟩,⟨(R u29 Z1503 29),(R (R Z5309 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 Z2258 60),Z6178,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u8 Z263 8),Z3463,(R Z7019 u108 108),(R u8 Z263 8)⟩,⟨(R u84 Z1034 84),Z4546,Z7644,(R u84 Z1034 84)⟩,⟨Z1733,(R (R Z5582 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u109 Z2412 109),Z6358,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z472,Z3679,Z7164,Z472⟩,⟨Z1195,Z4968,Z7761,Z1195⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z576,Z4095,(R Z7381 u108 108),Z576⟩,⟨Z1396,Z5141,Z1396,Z1396⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z6743,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3259 u128 128),Z6901,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4404,Z7506,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2312 45),Z6238,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z300,Z3527,(R Z7070 u80 80),Z300⟩,⟨Z1102,(R (R Z4607 u56 56) u120 120),(R Z7668 u108 108),Z1102⟩,⟨(R Z1788 u39 39),Z5615,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6418,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z501,Z3735,Z7206,Z501⟩,⟨(R (R Z1251 u72 72) u120 120),Z5015,(R Z7800 u108 108),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1949,(R (R Z5779 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2628,Z6586,Z2628,Z2628⟩⟩,⟨⟨Z605,Z4143,(R Z7413 u80 80),Z605⟩,⟨(R u60 Z1423 60),Z5176,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2160,Z6035,Z2160,Z2160⟩,⟨Z2992,(R Z6781 u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,(R Z6938 u80 80),(R u1 Z103 1)⟩,⟨Z927,Z4462,Z7537,Z927⟩,⟨(R u93 Z1590 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,(R Z6298 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R u8 Z360 8),Z3574,Z7093,(R u8 Z360 8)⟩,⟨Z1133,(R (R Z4694 u56 56) u120 120),Z7699,Z1133⟩,⟨Z1825,(R (R Z5659 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u113 Z2515 113),(R Z6466 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z534,Z3811,Z7255,Z534⟩,⟨Z1322,Z5058,Z1322,Z1322⟩,⟨Z1974,Z5846,Z1974,Z1974⟩,⟨Z2754,(R Z6636 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z692,Z4186,(R Z7432 u80 80),Z692⟩,⟨(R Z1462 u124 124),Z5237,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨Z3045,Z6803,Z3045,Z3045⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3066 60),Z6839,(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z4246,(R Z7457 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1491 93),Z5279,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2245 60),Z6138,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u84 Z187 84),Z3432,Z6992,(R u84 Z187 84)⟩,⟨(R u84 Z1022 84),Z4519,(R Z7616 u108 108),(R u84 Z1022 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5544,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2365 109),(R Z6330 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3642,Z7135,(R u1 Z408 1)⟩,⟨Z1169,(R (R Z4917 u56 56) u120 120),Z7738,Z1169⟩,⟨Z1851,Z5716,Z1851,Z1851⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z563,Z3881,Z7341,Z563⟩,⟨Z1362,(R (R Z5111 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u103 Z2028 103),Z5974,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2829 103),Z6719,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3158,Z6861,(R u1 Z37 1)⟩,⟨Z789,(R (R Z4355 u56 56) u120 120),(R Z7480 u80 80),Z789⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2262 60),Z6192,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z282,Z3488,Z7029,Z282⟩,⟨(R u84 Z1038 84),Z4563,Z7649,(R u84 Z1038 84)⟩,⟨Z1749,Z5593,Z1749,Z1749⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6374 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z482,Z3710,(R Z7188 u80 80),Z482⟩,⟨Z1199,Z4981,Z7774,Z1199⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5752,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2591 49),Z6554,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z580,Z4114,(R Z7399 u80 80),Z580⟩,⟨Z1406,Z5147,Z1406,Z1406⟩,⟨(R u109 Z2116 109),Z6006,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2950 60),(R Z6749 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 (R u60 Z3265 60) 64),Z6909,(R u65 Z70 65)⟩,⟨Z900,Z4415,Z7512,Z900⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2316 109),Z6252,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z340,Z3538,(R Z7074 u80 80),Z340⟩,⟨Z1113,Z4651,Z7676,Z1113⟩,⟨(R u103 Z1798 103),(R (R Z5621 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6430,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z506,Z3758,Z7230,Z506⟩,⟨(R u93 Z1281 93),Z5020,(R Z7819 u108 108),(R u93 Z1281 93)⟩,⟨Z1957,Z5797,Z1957,Z1957⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6602 u108 108),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4151,(R Z7419 u80 80),(R (R Z616 u80 80) u108 108)⟩,⟨(R u60 Z1432 60),Z5185,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2172,Z6050,Z2172,Z2172⟩,⟨(R Z2996 u124 124),(R Z6785 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,(R Z6943 u80 80),(R u65 Z117 65)⟩,⟨(R Z957 u20 20),Z4470,(R Z7547 u108 108),(R Z957 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2333 45),(R Z6303 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u8 Z364 8),Z3589,Z7110,(R u8 Z364 8)⟩,⟨Z1139,Z4703,(R Z7705 u108 108),Z1139⟩,⟨Z1829,(R (R Z5668 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2519 113),Z6474,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z539,Z3821,(R Z7272 u108 108),Z539⟩,⟨Z1333,Z5066,Z1333,Z1333⟩,⟨(R u103 Z2007 103),(R (R Z5853 u56 56) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2769,(R Z6648 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z696,Z4198,(R (R Z7437 u80 80) u108 108),Z696⟩,⟨(R u29 Z1471 29),Z5245,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,Z6090,Z2211,Z2211⟩,⟨(R Z3049 u124 124),(R Z6811 u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3070 60) 64),Z6843,(R u65 Z24 65)⟩,⟨Z776,Z4314,(R Z7462 u80 80),Z776⟩,⟨(R u93 Z1495 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2250 60),Z6148,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3451,Z7001,(R u65 Z226 65)⟩,⟨(R u84 Z1026 84),Z4528,Z7634,(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2385 45),(R Z6340 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3649,Z7143,(R u65 Z441 65)⟩,⟨Z1173,Z4932,(R Z7748 u108 108),Z1173⟩,⟨Z1860,Z5733,Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6536,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z567,Z4054,Z7353,Z567⟩,⟨Z1374,Z5122,Z1374,Z1374⟩,⟨(R u8 Z2045 8),Z5982,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u103 Z2833 103),Z6726,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3206 u128 128),(R Z6866 u108 108),(R u1 Z42 1)⟩,⟨Z793,Z4364,Z7490,Z793⟩,⟨(R u93 Z1527 93),Z5433,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),Z6200,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z292,Z3495,(R Z7053 u80 80),Z292⟩,⟨Z1042,(R (R Z4576 u56 56) u120 120),Z7654,Z1042⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u64 Z2443 64),Z6390,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z489,Z3716,(R (R Z7195 u80 80) u108 108),Z489⟩,⟨(R u8 Z1204 8),Z4997,(R Z7779 u108 108),(R u8 Z1204 8)⟩,⟨Z1936,Z5760,Z1936,Z1936⟩,⟨(R u113 Z2605 113),Z6572,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z584,Z4120,(R Z7403 u80 80),Z584⟩,⟨Z1410,Z5159,Z1410,Z1410⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R u60 Z2962 60),Z6761,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u60 Z3271 60) 64),Z6923,(R u1 Z89 1)⟩,⟨(R Z906 u20 20),Z4427,Z7516,(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),Z5471,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2320 109),(R Z6268 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3547,(R Z7080 u80 80),(R u103 Z346 103)⟩,⟨Z1118,(R (R Z4660 u56 56) u120 120),Z7688,Z1118⟩,⟨Z1815,(R (R Z5639 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z510,Z3765,Z7239,Z510⟩,⟨(R u93 Z1293 93),Z5037,(R Z7825 u108 108),(R u93 Z1293 93)⟩,⟨Z1963,(R (R Z5803 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4163,(R Z7424 u80 80),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1442,Z5192,Z1442,Z1442⟩,⟨(R Z2183 u108 108),Z6060,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3006 60),(R Z6789 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3355,Z6956,(R u65 Z127 65)⟩,⟨(R u84 Z967 84),Z4487,Z7573,(R u84 Z967 84)⟩,⟨(R u64 Z1613 64),Z5521,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2337 45),(R Z6309 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u8 Z368 8),Z3595,Z7116,(R u8 Z368 8)⟩,⟨Z1144,(R (R Z4716 u56 56) u120 120),(R Z7713 u108 108),Z1144⟩,⟨Z1833,(R (R Z5676 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6485,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z545,Z3830,(R Z7296 u80 80),Z545⟩,⟨Z1345,Z5071,Z1345,Z1345⟩,⟨(R u103 Z2011 103),(R (R Z5865 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2779,Z6664,Z2779,Z2779⟩⟩,⟨⟨(R Z720 u80 80),Z4207,(R Z7442 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1476 29),Z5259,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2230,Z6108,Z2230,Z2230⟩,⟨(R u60 Z3054 60),Z6821,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3115 29) 45),(R Z6849 u108 108),(R u65 Z28 65)⟩,⟨Z781,Z4322,(R Z7466 u80 80),Z781⟩,⟨(R u93 Z1499 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2254 60),Z6160,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z244,Z3456,(R Z7009 u108 108),Z244⟩,⟨(R u84 Z1030 84),Z4536,Z7638,(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),(R Z6344 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z455,Z3671,(R Z7155 u108 108),Z455⟩,⟨Z1180,Z4959,(R Z7752 u108 108),Z1180⟩,⟨Z1867,(R (R Z5739 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R Z6541 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z572,Z4074,Z7364,Z572⟩,⟨Z1389,Z5133,Z1389,Z1389⟩,⟨(R u103 Z2058 103),Z5990,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2921 113),Z6735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3211,(R Z6886 u80 80),(R u65 Z62 65)⟩,⟨(R u8 Z797 8),Z4374,Z7502,(R u8 Z797 8)⟩,⟨(R u93 Z1531 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),Z6212,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3501,(R Z7061 u108 108),(R Z296 u72 72)⟩,⟨(R u93 Z1077 93),Z4595,(R Z7660 u108 108),(R u93 Z1077 93)⟩,⟨Z1773,Z5607,Z1773,Z1773⟩,⟨Z2453,Z6410,Z2453,Z2453⟩⟩,⟨⟨Z497,Z3722,(R Z7200 u80 80),Z497⟩,⟨(R u84 Z1228 84),Z5007,Z7788,(R u84 Z1228 84)⟩,⟨Z1945,Z5774,Z1945,Z1945⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z591,Z4132,(R Z7408 u80 80),Z591⟩,⟨Z1416,Z5164,Z1416,Z1416⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨Z2982,(R Z6772 u108 108),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3280 64),(R Z6932 u80 80),(R u1 Z99 1)⟩,⟨(R u84 Z922 84),Z4451,(R Z7524 u108 108),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2324 109),Z6280,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3566,Z7086,(R u8 Z356 8)⟩,⟨Z1125,Z4671,Z7692,Z1125⟩,⟨Z1821,(R (R Z5649 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z6458,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z518,Z3794,Z7248,Z518⟩,⟨Z1310,Z5049,Z7843,Z1310⟩,⟨Z1968,(R (R Z5813 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2726 113),(R Z6630 u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4175 u56 56) u120 120),(R Z7428 u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1450 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨Z3038,Z6795,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z141,Z3392,Z6977,Z141⟩,⟨Z979,(R (R Z4499 u56 56) u120 120),Z7583,Z979⟩,⟨(R u64 Z1625 64),(R (R Z5528 u56 56) u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2357 109),(R Z6316 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3615,Z7122,(R u8 Z372 8)⟩,⟨Z1148,Z4730,Z7721,Z1148⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6496,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z551,Z3861,(R Z7301 u80 80),Z551⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨(R u103 Z2016 103),Z5935,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2783 u120 120),Z6680,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z729,Z4219,(R Z7447 u80 80),Z729⟩,⟨(R u29 Z1483 29),Z5266,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2236 u108 108),Z6118,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6826,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u60 Z3063 60) 64),Z6834,(R u1 Z12 1)⟩,⟨Z750,(R (R Z4238 u56 56) u120 120),(R (R Z7454 u80 80) u108 108),Z750⟩,⟨(R u93 Z1488 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,Z6132,Z2241,Z2241⟩⟩,⟨⟨(R u84 Z177 84),Z3417,(R Z6985 u108 108),(R u84 Z177 84)⟩,⟨(R u84 Z1019 84),Z4511,(R Z7598 u108 108),(R u84 Z1019 84)⟩,⟨(R Z1654 u128 128),Z5537,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2362 109),(R (R Z6324 u80 80) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z377 8),Z3635,(R Z7130 u108 108),(R u8 Z377 8)⟩,⟨Z1165,Z4911,(R Z7734 u108 108),Z1165⟩,⟨Z1847,Z5711,Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z6512,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z560,Z3878,Z7334,Z560⟩,⟨Z1358,(R (R Z5098 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u103 Z2025 103),Z5964,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6714,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u93 Z3147 93) 109),(R Z6856 u108 108),(R u65 Z34 65)⟩,⟨(R u8 Z786 8),Z4336,(R (R Z7472 u80 80) u108 108),(R u8 Z786 8)⟩,⟨(R u29 Z1504 29),Z5312,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2259 60),Z6182,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z267,Z3464,(R Z7020 u108 108),Z267⟩,⟨(R u84 Z1035 84),Z4547,(R Z7645 u108 108),(R u84 Z1035 84)⟩,⟨Z1735,(R (R Z5583 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6362,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z475,Z3691,Z7165,Z475⟩,⟨Z1196,(R (R Z4975 u56 56) u120 120),Z7763,Z1196⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5746,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2588 49),Z6548,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z577,Z4099,Z7386,Z577⟩,⟨Z1401,Z5143,Z1401,Z1401⟩,⟨(R u45 Z2084 45),(R Z6001 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z6744,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3260 u128 128),(R Z6902 u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4406 u56 56) u120 120),Z7508,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z5455,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2313 109),Z6244,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3528,(R Z7071 u80 80),(R u8 Z303 8)⟩,⟨Z1107,(R (R Z4608 u56 56) u120 120),(R Z7669 u108 108),Z1107⟩,⟨Z1789,Z5616,Z1789,Z1789⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6420,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z502,Z3737,(R Z7208 u108 108),Z502⟩,⟨Z1254,Z5016,(R Z7801 u108 108),Z1254⟩,⟨Z1950,(R (R Z5784 u56 56) u120 120),Z1950,Z1950⟩,⟨(R (R Z2651 u20 20) u56 56),Z6588,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4146,(R Z7414 u80 80),(R (R Z613 u80 80) u108 108)⟩,⟨Z1425,(R (R Z5179 u56 56) u120 120),Z1425,Z1425⟩,⟨Z2162,Z6036,Z2162,Z2162⟩,⟨(R Z2993 u124 124),(R Z6782 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3333,(R (R Z6939 u80 80) u108 108),(R u1 Z104 1)⟩,⟨Z934,Z4463,(R Z7539 u108 108),Z934⟩,⟨(R u93 Z1591 93),Z5501,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2330 45),(R Z6300 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z361 8),Z3575,Z7095,(R u8 Z361 8)⟩,⟨Z1134,(R (R Z4695 u56 56) u120 120),Z7700,Z1134⟩,⟨Z1826,Z5661,Z1826,Z1826⟩,⟨(R u113 Z2516 113),(R Z6468 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z536,Z3813,(R Z7258 u108 108),Z536⟩,⟨Z1323,Z5060,Z1323,Z1323⟩,⟨Z1975,(R (R Z5848 u56 56) u120 120),Z1975,Z1975⟩,⟨(R Z2756 u56 56),(R Z6640 u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z693,Z4187,(R Z7434 u80 80),Z693⟩,⟨(R u29 Z1468 29),Z5240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2199,Z6080,Z2199,Z2199⟩,⟨(R Z3046 u124 124),Z6806,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3067 60),Z6840,(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z4247,(R Z7458 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5280,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,(R Z6142 u108 108),Z2246,Z2246⟩⟩,⟨⟨(R Z189 u72 72),Z3433,(R Z6994 u108 108),(R Z189 u72 72)⟩,⟨(R u84 Z1023 84),Z4520,Z7624,(R u84 Z1023 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5547 u56 56) u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2381,(R Z6334 u80 80),Z2381,Z2381⟩⟩,⟨⟨Z429,Z3644,(R Z7138 u108 108),Z429⟩,⟨Z1170,Z4919,Z7739,Z1170⟩,⟨Z1854,Z5718,Z1854,Z1854⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z564,Z3885,Z7344,Z564⟩,⟨Z1368,Z5117,Z1368,Z1368⟩,⟨(R u103 Z2029 103),Z5976,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),Z6720,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3169 64),(R Z6863 u108 108),(R u1 Z38 1)⟩,⟨Z790,(R (R Z4356 u56 56) u120 120),(R Z7481 u80 80),Z790⟩,⟨(R u29 Z1508 29),Z5424,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2264,Z6194,Z2264,Z2264⟩⟩,⟨⟨Z283,Z3489,Z7031,Z283⟩,⟨(R u84 Z1039 84),Z4568,Z7650,(R u84 Z1039 84)⟩,⟨Z1753,(R (R Z5594 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6378,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z485,Z3712,(R Z7190 u80 80),Z485⟩,⟨Z1200,(R (R Z4987 u56 56) u120 120),(R Z7776 u108 108),Z1200⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5754,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z581,Z4115,(R Z7400 u80 80),Z581⟩,⟨Z1407,Z5148,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),Z6753,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z3267 64),(R Z6910 u108 108),(R u65 Z71 65)⟩,⟨Z901,Z4418,Z7513,Z901⟩,⟨(R u29 Z1556 29),Z5466,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2317 109),Z6256,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3540,(R (R Z7075 u80 80) u108 108),(R u103 Z341 103)⟩,⟨Z1114,Z4654,Z7679,Z1114⟩,⟨Z1799,(R (R Z5634 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z507,Z3759,(R Z7231 u108 108),Z507⟩,⟨(R u93 Z1286 93),Z5024,(R Z7820 u108 108),(R u93 Z1286 93)⟩,⟨Z1960,(R (R Z5798 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2681,(R Z6604 u108 108),Z2681,Z2681⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4155,(R Z7420 u80 80),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1434 u20 20),Z5186,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2179,Z6052,Z2179,Z2179⟩,⟨(R Z2998 u124 124),(R (R Z6786 u80 80) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3341,(R Z6944 u80 80),(R u65 Z118 65)⟩,⟨(R Z958 u20 20),Z4471,(R Z7550 u108 108),(R Z958 u20 20)⟩,⟨(R u93 Z1595 93),Z5514,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2334 45),(R Z6306 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z365 8),Z3591,(R Z7111 u108 108),(R u8 Z365 8)⟩,⟨Z1140,Z4707,Z7707,Z1140⟩,⟨Z1830,Z5671,Z1830,Z1830⟩,⟨(R u113 Z2521 113),Z6478,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z542,Z3823,(R Z7275 u108 108),Z542⟩,⟨Z1336,Z5067,Z1336,Z1336⟩,⟨(R u103 Z2008 103),(R (R Z5858 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2770,Z6654,Z2770,Z2770⟩⟩,⟨⟨Z715,Z4202,(R Z7438 u80 80),Z715⟩,⟨(R u29 Z1472 29),Z5246,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2212,Z6094,Z2212,Z2212⟩,⟨(R Z3050 u124 124),Z6818,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3071 60) 64),Z6845,(R u65 Z25 65)⟩,⟨Z778,Z4316,(R Z7463 u80 80),Z778⟩,⟨(R u93 Z1496 93),Z5296,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2251,Z6150,Z2251,Z2251⟩⟩,⟨⟨(R u65 Z227 65),Z3452,(R Z7002 u108 108),(R u65 Z227 65)⟩,⟨(R u84 Z1027 84),Z4531,Z7635,(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5568 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),(R Z6341 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3651,(R Z7145 u108 108),(R u65 Z446 65)⟩,⟨Z1174,(R (R Z4933 u56 56) u120 120),(R Z7749 u108 108),Z1174⟩,⟨Z1863,(R (R Z5734 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6537,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z569,Z4062,(R Z7355 u108 108),Z569⟩,⟨Z1380,(R (R Z5123 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u8 Z2048 8),Z5984,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2835 u120 120),Z6729,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3207 u128 128),(R Z6867 u108 108),(R u1 Z43 1)⟩,⟨(R u8 Z794 8),Z4366,Z7491,(R u8 Z794 8)⟩,⟨(R u93 Z1528 93),Z5434,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2300 45),Z6202,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z293,Z3496,Z7054,Z293⟩,⟨(R u29 Z1044 29),Z4583,Z7655,(R u29 Z1044 29)⟩,⟨Z1762,Z5603,Z1762,Z1762⟩,⟨(R u64 Z2445 64),Z6402,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z491,Z3718,(R Z7196 u80 80),Z491⟩,⟨(R u8 Z1209 8),(R (R Z4998 u56 56) u120 120),(R Z7780 u108 108),(R u8 Z1209 8)⟩,⟨Z1937,(R (R Z5770 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2612 113),(R Z6573 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z585,Z4122,(R (R Z7404 u80 80) u108 108),Z585⟩,⟨Z1411,Z5160,Z1411,Z1411⟩,⟨Z2150,Z6016,Z2150,Z2150⟩,⟨Z2965,(R Z6764 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3274 64),(R Z6925 u108 108),(R u1 Z90 1)⟩,⟨(R Z907 u20 20),Z4442,Z7517,(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),Z5472,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6272,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3551,Z7082,(R Z347 u72 72)⟩,⟨Z1119,Z4666,Z7689,Z1119⟩,⟨Z1818,(R (R Z5643 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6450,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z511,Z3773,(R Z7241 u108 108),Z511⟩,⟨Z1304,(R (R Z5038 u56 56) u120 120),(R Z7830 u108 108),Z1304⟩,⟨Z1964,(R (R Z5807 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6614,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4170,(R Z7425 u80 80),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u84 Z1444 84),Z5208,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3009 60),(R Z6790 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3357,Z6971,(R u65 Z128 65)⟩,⟨(R u84 Z969 84),Z4492,Z7575,(R u84 Z969 84)⟩,⟨(R u64 Z1619 64),Z5522,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u45 Z2338 45),(R Z6310 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3596,Z7118,(R u8 Z369 8)⟩,⟨Z1145,(R (R Z4718 u56 56) u120 120),(R Z7715 u108 108),Z1145⟩,⟨Z1834,(R (R Z5689 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z6486,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z547,Z3841,(R Z7298 u80 80),Z547⟩,⟨Z1347,Z5072,Z1347,Z1347⟩,⟨(R u103 Z2012 103),Z5868,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨(R Z721 u80 80),Z4210,(R Z7444 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1477 29),Z5261,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2231,(R Z6110 u80 80),Z2231,Z2231⟩,⟨(R u60 Z3055 60),(R Z6822 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u45 (R u29 Z3121 29) 45),Z6850,(R u65 Z29 65)⟩,⟨(R u8 Z782 8),Z4328,(R (R Z7468 u80 80) u108 108),(R u8 Z782 8)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨Z2255,Z6164,Z2255,Z2255⟩⟩,⟨⟨Z247,Z3458,Z7011,Z247⟩,⟨(R u84 Z1031 84),(R (R Z4538 u56 56) u120 120),Z7640,(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),Z6350,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z459,Z3672,(R Z7156 u108 108),Z459⟩,⟨Z1184,Z4961,Z7754,Z1184⟩,⟨(R Z1868 u108 108),Z5741,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2578 49),(R Z6542 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z573,Z4078,Z7368,Z573⟩,⟨Z1390,(R (R Z5134 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u103 Z2061 103),Z5992,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2927 113),Z6736,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3216 64),Z6887,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4379,Z7503,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z5442,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),Z6214,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3503,Z7066,(R Z297 u72 72)⟩,⟨(R u93 Z1083 93),Z4603,Z7661,(R u93 Z1083 93)⟩,⟨Z1774,Z5608,Z1774,Z1774⟩,⟨(R u64 Z2455 64),Z6412,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z498,Z3724,Z7202,Z498⟩,⟨Z1229,(R (R Z5008 u56 56) u120 120),Z7789,Z1229⟩,⟨Z1946,(R (R Z5775 u56 56) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z593,Z4134,(R Z7409 u80 80),Z593⟩,⟨(R u60 Z1417 60),Z5172,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2157,Z6024,Z2157,Z2157⟩,⟨Z2989,Z6777,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 (R u60 Z3283 60) 64),(R Z6934 u80 80),(R u1 Z100 1)⟩,⟨(R u84 Z923 84),(R (R Z4454 u56 56) u120 120),Z7525,(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5489,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2325 109),Z6284,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3569,(R Z7088 u108 108),(R u8 Z357 8)⟩,⟨Z1127,(R (R Z4679 u56 56) u120 120),Z7694,Z1127⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨(R u113 Z2512 113),Z6460,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z519,Z3795,(R Z7250 u108 108),Z519⟩,⟨Z1315,Z5050,Z7844,Z1315⟩,⟨Z1969,Z5816,Z1969,Z1969⟩,⟨Z2731,(R Z6631 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4176 u56 56) u120 120),(R Z7429 u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1451,Z5230,Z1451,Z1451⟩,⟨(R Z2188 u108 108),Z6070,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3042,Z6796,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3393,Z6979,(R u8 Z146 8)⟩,⟨Z988,(R (R Z4500 u56 56) u120 120),Z7586,Z988⟩,⟨(R u64 Z1626 64),Z5530,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2358 109),(R Z6318 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z373 8),Z3618,Z7123,(R u8 Z373 8)⟩,⟨Z1154,Z4731,Z7724,Z1154⟩,⟨Z1838,Z5701,Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z6500,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z555,Z3866,(R Z7305 u80 80),Z555⟩,⟨Z1354,Z5092,Z1354,Z1354⟩,⟨(R u103 Z2019 103),Z5954,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2784 u120 120),Z6682,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z745,Z4220,(R Z7448 u80 80),Z745⟩,⟨(R u93 Z1484 93),Z5267,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2237 u108 108),Z6120,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6827,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36739 ok36739)
