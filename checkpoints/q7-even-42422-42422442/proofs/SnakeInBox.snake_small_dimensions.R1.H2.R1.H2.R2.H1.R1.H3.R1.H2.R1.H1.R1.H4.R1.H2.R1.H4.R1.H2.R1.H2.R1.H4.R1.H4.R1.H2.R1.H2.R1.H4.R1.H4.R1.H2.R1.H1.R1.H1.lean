import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s35546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 1107976778201088038) (lf 57349)) (node (lf 319523) (lf 1008901984982138926) (lf 129757942218856) (lf 319523)) (node (lf 581699) (lf 9150449837458353291292) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 963865986225324078) (lf 1925349) (lf 1925349))) (node (node (lf 13356032135) (lf 3342663) (lf 1130533262801600592) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 112163273293900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 8264961087021922041886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016103) (lf 918839885556187200) (lf 16712016103) (lf 16712016103))) (node (node (lf 11745222791) (lf 3506559) (lf 7674512144379207122956) (lf 11745222791)) (node (lf 64324987297813) (lf 6420241635954756255760) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712333) (lf 109963377180726) (lf 1712333) (lf 1712333)) (node (lf 7986913395) (lf 738675560167014408) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282224791) (lf 900806791725080606) (lf 8560181045397803286550) (lf 12282224791)) (node (lf 1564861) (lf 9298122862643030704144) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 9298023798844391161900) (lf 680011) (lf 680011)) (node (lf 66528440295481) (lf 10403037198) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597575) (lf 3178789) (lf 1130534360165761072) (lf 1597575)) (node (lf 1026919682161262724) (lf 98966986276916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 8265105201110486532124) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 7527172400960118521908) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3539287) (lf 1130533264412213352) (lf 1138699)) (node (lf 97318524510351) (lf 1135043456478969976) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 8265060166213724373022) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 9298077857433082495048) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389090457605734408) (lf 878297594512916496) (lf 107761535320076) (lf 10035389090457605734408)) (node (lf 1499191) (lf 7895990169053459496976) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 117661166649416) (lf 5704933395) (lf 5704933395)) (node (lf 66528305913909) (lf 1130534357481406472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515669) (lf 12886237248) (lf 107763280150566) (lf 1515669)) (node (lf 1548349) (lf 9150296715071022415900) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 954857687458938924) (lf 1663131) (lf 1663131)) (node (lf 1007731) (lf 1130512368053829652) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 13154607172) (lf 4630814725)) (node (lf 3154485291) (lf 963875879145463872) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 123155906297886) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 7527136373262611120182) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3211625) (lf 76974940848136) (lf 42334217805837)) (node (lf 35737416605713) (lf 7379400270195359711248) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 1116979577463177246) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 8265105227498765598796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114910844559497) (lf 1116982327450206224) (lf 91268994875406) (lf 114910844559497)) (node (lf 135801968418983) (lf 7379517363785671557136) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 138552827412566) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 882790748511567884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663780156267462668) (lf 783720904101576748) (lf 129754184122416) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 7527046286976412385308) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 8264952088618760306734) (lf 15101304989) (lf 15101304989)) (node (lf 8523849793) (lf 1130531059885998102) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 16845946950) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 1008916274136809539) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 7379481342685233922078) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1008906380545622070) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582788) (lf 3195253) (lf 8707745983091911983112) (lf 7527046286980976582788)) (node (lf 7717969971) (lf 8264852992934283558928) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 116559910174766) (lf 16040648847) (lf 16040648847)) (node (lf 16040960233) (lf 9150593984532266614870) (lf 16040960233) (lf 16040960233))) (node (node (lf 117108525670547) (lf 819744752848519196) (lf 107762072190996) (lf 117108525670547)) (node (lf 12416639157) (lf 9150485859658302554128) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 7084360466799689891884) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 1071941932861472780) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12953313437) (lf 1116987276527599660) (lf 135253084520516) (lf 12953313437)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 864786794422992942) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 882796796832153638) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 1130511270421233712) (lf 90119)) (node (lf 1400995) (lf 1135002774548742190) (lf 130857722298476) (lf 1400995)) (node (lf 1630403) (lf 8265042150715703230492) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 9298276001523035996206) (lf 1925351) (lf 1925351))) (node (node (lf 9740205138888510980100) (lf 3457357) (lf 1130538760359821392) (lf 9740205138888510980100)) (node (lf 26941189349391) (lf 116556688949315) (lf 26941189349391) (lf 26941189349391)) (node (lf 5167996939) (lf 7527136360068471586846) (lf 5167996939) (lf 5167996939)) (node (lf 15638241481) (lf 9298113881832055013440) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3342721) (lf 82472767504396) (lf 9346855575561)) (node (lf 93091568025196665124454420) (lf 7527046280379342618640) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027399313) (lf 138550679928886) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 882790748243132424) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 1008893184392585246) (lf 130851950936086) (lf 14429905047)) (node (lf 2056381) (lf 1008885489824694288) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 8265042159511796252716) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 1062934733740933134) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335443) (lf 3326245) (lf 1130512370469748792) (lf 1335443)) (node (lf 56628540203047) (lf 1008906378532118582) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 9298167905236374257692) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 9298077846437966217268) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3473755) (lf 1108013062084804712) (lf 13624254603)) (node (lf 96218744414351) (lf 136347898544195) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 8265096195010743402526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 963880279876485192) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059469) (lf 864770297789153296) (lf 9002947933666353479692) (lf 114908697059469)) (node (lf 65424767508519) (lf 783705508455759888) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309215443) (lf 13422805064) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 698136016963354636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269787) (lf 13691805772) (lf 130853024677926) (lf 1269787)) (node (lf 8389140541) (lf 95667980976156) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 963864886713696300) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 1044920335634071572) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 1130531062973005892) (lf 13221568645)) (node (lf 15772000427) (lf 1116998268757737507) (lf 15772000427) (lf 15772000427)) (node (lf 14430036103) (lf 6420241643651337650206) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 9298023804341949300790) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3178861) (lf 78074452492296) (lf 112710479093899)) (node (lf 106114751783085) (lf 8264843985735028801552) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132620) (lf 105564659515436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 9298167931624653324364) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1135014318145765392) (lf 101164599672846) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8264961079325340647440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 15033417824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 936825693675937804) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14832345229) (lf 864785697394393132) (lf 107764488110136) (lf 14832345229)) (node (lf 16980091037) (lf 9297933718055750565916) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 7084369475098456277038) (lf 16980353229) (lf 16980353229)) (node (lf 8389599329) (lf 882795697320525860) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 1130533262130511942) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 109959619084323) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595147973) (lf 8264925058224903012382) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 7527172407557188288576) (lf 16577781959) (lf 16577781959))) (node (node (lf 17043571204103) (lf 3187075) (lf 9076734907762302648328) (lf 17043571204103)) (node (lf 12282388627) (lf 94567664025616) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 138550143057966) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040927409) (lf 1117010363788755030) (lf 16040927409) (lf 16040927409))) (node (node (lf 12147925125) (lf 878307490923020316) (lf 9002947938064399990804) (lf 12147925125)) (node (lf 16711622839) (lf 7896125277042280857616) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 9297969755648862617644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805189939383) (lf 1107970729880502284) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12953313425) (lf 1135001672419401772) (lf 129755660517446) (lf 12953313425)) (node (lf 12819292335) (lf 9297969746852769595420) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 7822338317239982850094) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 936839992360697894) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1130517867491098672) (lf 1106053)) (node (lf 10773348923200854310916) (lf 95665967882286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 7896125283639350624284) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 7379562419573154644020) (lf 1990891) (lf 1990891))) (node (node (lf 1188989885118226436) (lf 3375445) (lf 15838961772) (lf 1188989885118226436)) (node (lf 25841409253391) (lf 1117015860944044099) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 9150449838557864919070) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 9298122889031309770816) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 9663963152) (lf 7231916387398939181068) (lf 44531361898505)) (node (lf 134702591025317) (lf 9150359758868735950864) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 116561118134336) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 936833943771676680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 86869874860062) (lf 108862657576996) (lf 118209782210711)) (node (lf 2056383) (lf 86871887822876) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 7896125292435443646508) (lf 1827027) (lf 1827027)) (node (lf 136905708437736) (lf 1130537656418992142) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 872488965) (lf 3260711) (lf 1130533261190987832) (lf 872488965)) (node (lf 100617059360903) (lf 900825483422752832) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 1134992876461064220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 963869284760207412) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3408225) (lf 1130537662727225452) (lf 1155085)) (node (lf 8781442908838841073806) (lf 138551552360572) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939107644646129676) (lf 8265105202209998159902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 9298276015816687157320) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026940559) (lf 918813493921603600) (lf 135249326424076) (lf 14026940559)) (node (lf 93694038668630720082395158) (lf 7527082309176361648144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 138552156323916) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 738675560435449868) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302683) (lf 16644333688) (lf 7305793455477668479024) (lf 1302683)) (node (lf 4094009373) (lf 112160655638556) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 9298276000423524368428) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 1107970730417373204) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 1130534361507938372) (lf 11074183301)) (node (lf 1417261) (lf 1135012667535679552) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 7822194193255813709854) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 900819989488533558) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3342701) (lf 7305703361494888349704) (lf 95118293049477)) (node (lf 12953460909) (lf 86871082516496) (lf 12953460909) (lf 12953460909)) (node (lf 14027415695) (lf 123156845821996) (lf 14027415695) (lf 14027415695)) (node (lf 1648378493627318318) (lf 1135019264740130892) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46731190509587) (lf 711654507528044572) (lf 127552879132686) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 7379562399781945344016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 6641611587432091074604) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 10403020812) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 918828892922937388) (lf 130854232637496) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 7084333436405832597532) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 819750798149206062) (lf 1826911) (lf 1826911)) (node (lf 1729451534465302592) (lf 1044925283906158628) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 1130537660177088582) (lf 10134560903)) (node (lf 103915728511141) (lf 954875276826345539) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 7084360459103108497438) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 9150485886046581620800) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 3441021) (lf 134149546344456) (lf 25840603750407)) (node (lf 31339638579237) (lf 105562780467216) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 109963242962996) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906513073) (lf 1135030259856408672) (lf 15906513073) (lf 15906513073))) (node (node (lf 7822230220957683957892) (lf 1116978477548462108) (lf 7305658333195195957270) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 918813497277120528) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 9297978762848117375020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117028512710705334) (lf 1130494775464869902) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1843357) (lf 107213927465004) (lf 8781695123058330501190) (lf 1843357)) (node (lf 1581121) (lf 8264961085922410414108) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 9298077843139431333934) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244301) (lf 1044926383417786406) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1130531061630828592) (lf 1597573)) (node (lf 125906229502117) (lf 954862082686738484) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 918820094346887196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 8265006135112823734324) (lf 1990819) (lf 1990819))) (node (node (lf 110510650499205) (lf 3539285) (lf 16375832692) (lf 110510650499205)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 8265042151815214858270) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1008911878103760960) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398541) (lf 774708755769425936) (lf 9002803818478277361676) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 7084333429808762830864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 138551351017536) (lf 14027399313) (lf 14027399313)) (node (lf 68727329415253) (lf 1044920334828765192) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237129) (lf 11678277678) (lf 129753378816036) (lf 1237129)) (node (lf 1400987) (lf 7084261378811794538524) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 918828890439909420) (lf 1728715) (lf 1728715)) (node (lf 136905708339384) (lf 1130494775867523092) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 2483134469) (lf 3391789) (lf 936856480001851419) (lf 2483134469)) (node (lf 1035923583015338118) (lf 918841539252813888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 100066161770526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 9298276004821570879540) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 3162467) (lf 5239505895649074839560) (lf 15944059559941)) (node (lf 1450033) (lf 6420169578360718196752) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 9150593953745941037086) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 8265096220299510841420) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940557) (lf 963849490866135056) (lf 7305586271203111387150) (lf 14026940557)) (node (lf 101717107859607) (lf 9150395787665754980368) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 138552693194836) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905641205973) (lf 792710508485935116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478020865789331144716) (lf 16913031292) (lf 8560181059691454447664) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 138548935098396) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 7084360467899201519662) (lf 8389369885) (lf 8389369885)) (node (lf 8523800687) (lf 1130512368188047382) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1130538759554515012) (lf 1105927)) (node (lf 59926672416805) (lf 107215269642304) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 9297933719155262193694) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 8265105215404137693238) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 7674674271766769500168) (lf 7526974222789667537028)) (node (lf 1466419) (lf 7379409277394614468624) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 100067235512366) (lf 16040730767) (lf 16040730767)) (node (lf 16040911023) (lf 1008922873220038740) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645083369476) (lf 878296495806578716) (lf 90169885884436) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 8265006115321614434320) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672278) (lf 8264925065921484406828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 65428660084791) (lf 1044912087619141644) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 86441664369572064459407374) (lf 954857684640227372) (lf 127556503011396) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 8264925057125391384604) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 7896071250339426730030) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 1107975678689460260) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 16846028880) (lf 11208351879)) (node (lf 130303739076749) (lf 1117004870861127756) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 9150395795362336374814) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760200) (lf 7896125303430559924288) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745239183) (lf 3359103) (lf 7674485122781442850828) (lf 11745239183)) (node (lf 64324987412501) (lf 123154966773776) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513254010118275088) (lf 136351522422836) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1071986469257216176) (lf 698134917183275016) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10671546515) (lf 10940039198) (lf 96767089967126) (lf 10671546515)) (node (lf 516147) (lf 9298113855443775946768) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 7822284272944942678060) (lf 1007709) (lf 1007709)) (node (lf 66528440393833) (lf 891797947900542990) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1843393) (lf 864786790463569966) (lf 130855843250256) (lf 1843393)) (node (lf 12953575601) (lf 7527136358968959959068) (lf 12953575601) (lf 12953575601)) (node (lf 942183) (lf 9298113871936450363438) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 1071947981182058534) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 1130538757541249062) (lf 90117)) (node (lf 417827) (lf 1008901980485607470) (lf 130857453863016) (lf 417827)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 9150593962542034059310) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3457353) (lf 1071971070926241872) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1008922871206674499) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 9297978755151535980574) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 7896161332227578953792) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745353871) (lf 3539327) (lf 81373255860236) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 6641602564839673528336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 112162400469046) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395719213236274) (lf 1130494775062216712) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429708439) (lf 900827138461597726) (lf 8781541974282720559126) (lf 14429708439)) (node (lf 1548467) (lf 963849493550907408) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 864785694911365164) (lf 614427) (lf 614427)) (node (lf 8121131113) (lf 16845488142) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1204363) (lf 3195173) (lf 1130538758212337712) (lf 1204363)) (node (lf 8412526040113556504708) (lf 98964502765620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 9298122869240100470812) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 900818889976905780) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3359067) (lf 1071984265065775208) (lf 1006739467)) (node (lf 97318524477583) (lf 1135043453861691459) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388872717) (lf 9150503881753393463326) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590572) (lf 918844283602698312) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 79724190736521) (lf 810737552788455440) (lf 108861046964236) (lf 79724190736521)) (node (lf 31339772796967) (lf 8264925050528321617936) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 123158724870216) (lf 14430150867) (lf 14430150867)) (node (lf 68727329300533) (lf 1130537656016338952) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12416360585) (lf 13087801408) (lf 108862791794726) (lf 12416360585)) (node (lf 4362575925) (lf 9297870667660967264284) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 8265105209906579554348) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 936833944576983060) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 13154345028) (lf 9463472261)) (node (lf 7181033515) (lf 1008911880586788928) (lf 7181033515) (lf 7181033515)) (node (lf 13490512007) (lf 136350046027806) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 7822284278442500816950) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 9076428662987640897544) (lf 81000834017446539126980612)) (node (lf 1369129474381430828) (lf 7526974222785304559632) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132676) (lf 1134993975972691998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 9298122895628379537484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7674638247921714299016) (lf 1116999919636250640) (lf 6789194530728616263694) (lf 7674638247921714299016)) (node (lf 105015642742935) (lf 7527091316375616405520) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 14362329174) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1130511268005314572) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537312397) (lf 878297596391964716) (lf 130853695766576) (lf 10537312397)) (node (lf 16980091061) (lf 7895981168451274506268) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9150395804158429397038) (lf 14832804045) (lf 14832804045)) (node (lf 8523817057) (lf 1107970730551590934) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1044943975603830854) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 1008916280780783688) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729796874249) (lf 7527055295275178770462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 9298276005921082507318) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3309941) (lf 108860778528776) (lf 1171471)) (node (lf 12282405043) (lf 9150296708473952649232) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 117659421818926) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040960209) (lf 9298167937122211463254) (lf 16040960209) (lf 16040960209))) (node (node (lf 10537312389) (lf 819740898585133084) (lf 108861583835156) (lf 10537312389)) (node (lf 136901614297269) (lf 9298059812248247402512) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 7527082324569524437036) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440055) (lf 1130534357749841932) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302673) (lf 1116987273641484332) (lf 114362497499206) (lf 1302673)) (node (lf 12953575607) (lf 7527082315773431414812) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 7527172397661583638574) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 1130511269750145062) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3391773) (lf 891809493645049904) (lf 286727)) (node (lf 1466531) (lf 1135002771931029550) (lf 134156257230956) (lf 1466531)) (node (lf 1663171) (lf 9298059818845317169180) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1116988373556199470) (lf 1990887) (lf 1990887))) (node (node (lf 9740205138888510980100) (lf 3490125) (lf 15570526312) (lf 9740205138888510980100)) (node (lf 26941189316623) (lf 1008923970718318659) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679563) (lf 7822284265248361283614) (lf 1679563) (lf 1679563)) (node (lf 16712016073) (lf 954868682575216704) (lf 16712016073) (lf 16712016073))) (node (node (lf 26939175854093) (lf 734172510832263184) (lf 6789149493632830849036) (lf 26939175854093)) (node (lf 101716973740197) (lf 7822194185559232315408) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843409) (lf 12214845494) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 1130511267736879112) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 1134993975838007326) (lf 134150485868566) (lf 118208171532435)) (node (lf 1564851) (lf 9298275985030361579536) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 9298059827641410191404) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 1130533258372415502) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1597587) (lf 3162407) (lf 12349300792) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1116992774085738550) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 1008892086894460956) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 918833288486420532) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3539291) (lf 1130538761970434152) (lf 11476787339)) (node (lf 131403384938639) (lf 136352529105016) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 9150539910550412492830) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 9150593976835685220424) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956873) (lf 878307490117713936) (lf 9076734909961325903884) (lf 9731956873)) (node (lf 65424767508503) (lf 6715425569931664982032) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134419) (lf 116561923440716) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320661) (lf 698139315498287116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 237595) (lf 14228676692) (lf 7674674293757002055728) (lf 237595)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 9150593961442522431532) (lf 8389402717) (lf 8389402717)) (node (lf 8389566573) (lf 1130533258775068692) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 1062957274601717828) (lf 10000375941)) (node (lf 11745452171) (lf 1116998268757762112) (lf 11745452171) (lf 11745452171)) (node (lf 15503777927) (lf 6641602572536254922782) (lf 15503777927) (lf 15503777927)) (node (lf 7986815079) (lf 864791192469504054) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743109) (lf 3195245) (lf 90169080578056) (lf 95117487743109)) (node (lf 11879702701) (lf 9150287701274697891856) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 109962706092076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 1008918475173527628) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 89619862372368) (lf 107761669537806) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9150404794865009737744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 138555109113976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 936833944040112140) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 103914386137229) (lf 864785690951942188) (lf 108863999754296) (lf 103914386137229)) (node (lf 9298023808193998979228) (lf 774704906270769180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832738461) (lf 8264961095818015064110) (lf 14832738461) (lf 14832738461)) (node (lf 8389599297) (lf 891802896575283236) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 1071965573368102982) (lf 4764917767)) (node (lf 97318390292645) (lf 109959619084355) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 9150368773764572102686) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7822320312737077985344) (lf 16577781927) (lf 16577781927))) (node (node (lf 25839664226311) (lf 3219847) (lf 127552476479496) (lf 25839664226311)) (node (lf 16308953267) (lf 95667175669776) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065127054) (lf 11677974574) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040730801) (lf 1135024762298269782) (lf 16040730801) (lf 16040730801))) (node (node (lf 14295408773) (lf 918820090991370268) (lf 129752305074196) (lf 14295408773)) (node (lf 12953526453) (lf 8265060158517142978576) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951382) (lf 810742499382820908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516142806) (lf 1130538755796418572) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 15100797073) (lf 1135014320024813612) (lf 130855172161606) (lf 15100797073)) (node (lf 12819292319) (lf 810733703289798684) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 7896125293534955274286) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 1130517866820010022) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 11812429872) (lf 1138821)) (node (lf 10773348927598900822020) (lf 864790095440904244) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042086981) (lf 8265060165114212745244) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 7527136372163099492404) (lf 1925315) (lf 1925315))) (node (node (lf 9731907719) (lf 3391829) (lf 16846258284) (lf 9731907719)) (node (lf 61026049810471) (lf 1117015865977405536) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 9298023791147809767454) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 963875881829974080) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 10939924496) (lf 7674638245168773726220) (lf 44533509398543)) (node (lf 134702591025301) (lf 9297933711458680799248) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 117660629778496) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 1130517864806744072) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551422750854) (lf 107212987940894) (lf 8781541981979301953572) (lf 7896026205551422750854)) (node (lf 1466539) (lf 6346391615862070296604) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 8265060173910305767468) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 1130538755930636302) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1130534360702631992) (lf 1409359877)) (node (lf 127005875364007) (lf 900827140743299136) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 94568603549726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 9150593965840568942644) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3473761) (lf 1130537662861443182) (lf 15944059559947)) (node (lf 8781505959783715651726) (lf 5829873768000938803216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114897932) (lf 9150548917749667250206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484325) (lf 1117002667207360584) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731940489) (lf 918841536031588368) (lf 81373390077966) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 7822230214356251344912) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509879364) (lf 13691240524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104933028069) (lf 747682759690207244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1269907) (lf 16643981379) (lf 107763951239216) (lf 1269907)) (node (lf 8389107757) (lf 116558702215196) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1116987274044571692) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 747682760361295894) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 1098986071620747332) (lf 13221666949)) (node (lf 26941055131685) (lf 1135014321366990912) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 7895981169550786134046) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8265060179407863906358) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3162479) (lf 7674638242969750470664) (lf 112711552835717)) (node (lf 11879686289) (lf 6420178585559972954128) (lf 11879686289) (lf 11879686289)) (node (lf 14966988999) (lf 136350985551916) (lf 14966988999) (lf 14966988999)) (node (lf 1958123) (lf 963886876946251860) (lf 1958123) (lf 1958123))) (node (node (lf 46732801122323) (lf 10940022812) (lf 129751902421006) (lf 46732801122323)) (node (lf 1515577) (lf 7527136352371890192400) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 6715398563727063498796) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 9396248588) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10551960965571011592206) (lf 918828887084392492) (lf 108864805060676) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 7527055294175667142684) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 7379562416274619760686) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 1062939682415673380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1107994370387132486) (lf 11208302727)) (node (lf 97318390243469) (lf 963882476215304259) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 7527082316872943042590) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 9298059838636526469184) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 135249057988616) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 109960827043856) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 112162266251316) (lf 44535388905489) (lf 44535388905489)) (node (lf 15638077617) (lf 1135043453995942008) (lf 15638077617) (lf 15638077617))) (node (node (lf 1237015) (lf 1134992876326379548) (lf 7674593214670058078230) (lf 1237015)) (node (lf 1116998273120780468) (lf 7896161305839299887120) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 819749698637578284) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 792718756098211854) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12953297041) (lf 810743601377476654) (lf 9076870049835984470086) (lf 12953297041)) (node (lf 4362543153) (lf 9297978754052024352796) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 918829989951537198) (lf 843877) (lf 843877)) (node (lf 3244303) (lf 1130531060959739942) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1062946279485440048) (lf 1138823)) (node (lf 810742502000967812) (lf 1008905279020490804) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 8265096193911231774748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 9150449850652492824628) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 3359063) (lf 16846323828) (lf 13490004101)) (node (lf 91276186993368266130636814) (lf 123156242088032) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162635) (lf 9150485867354883948574) (lf 59928820162635) (lf 59928820162635)) (node (lf 68726792478797) (lf 9298276011418640646208) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509398537) (lf 774698305241579536) (lf 7674674273965792755724) (lf 44533509398537)) (node (lf 9002857885867424759956) (lf 7379481334988652527632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206673) (lf 12885934144) (lf 15101206673) (lf 15101206673)) (node (lf 68727329415221) (lf 1130531058946473992) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1515671) (lf 13087653934) (lf 130852890460196) (lf 1515671)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 7896161321232462676012) (lf 2056403) (lf 2056403)) (node (lf 136905574121656) (lf 792718756500865044) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 936856485035114564) (lf 4630618117)) (node (lf 1035927981061849222) (lf 954868685058244672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 105563719991326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1116991672091082804) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3195235) (lf 6493884492663606050824) (lf 24740957921293)) (node (lf 35737416622125) (lf 6641530507245635469328) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 9298167906335885885470) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 9150539935839179931724) (lf 16980484269) (lf 16980484269))) (node (node (lf 114910844559501) (lf 1008895936393117712) (lf 7674521152677973508110) (lf 114910844559501)) (node (lf 135802102669479) (lf 9297969740255699828752) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 14228111444) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205941) (lf 1130500272888872972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164980977407000588) (lf 1335422) (lf 114361021104176) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 10470015004) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 7379508373079091216430) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 936833944711200790) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 936857584546742342) (lf 1006706695)) (node (lf 59926672416781) (lf 918844280247222307) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 774706005782396958) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 963870384271835190) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 101164197019656) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 7526983229984559317008) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 105564793733166) (lf 13624729743) (lf 13624729743)) (node (lf 1958063) (lf 9298276022413756923988) (lf 1958063) (lf 1958063))) (node (node (lf 10537312403) (lf 783715955829489692) (lf 9002803822876323872788) (lf 10537312403)) (node (lf 66524816023605) (lf 9150449830861283524624) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038389123694614) (lf 9150368781461153497132) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69826975031351) (lf 1130531059214909452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546511) (lf 1008900885470511148) (lf 129755526299716) (lf 10671546511)) (node (lf 8523341879) (lf 9150368772665060474908) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 8265006131814288850990) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 792724804284579878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 1044949473161969744) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 1135019264605519939) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 9297969747952281223198) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757368004680) (lf 8265060184905422045248) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10671480971) (lf 3383707) (lf 78074720927756) (lf 10671480971)) (node (lf 31339638464533) (lf 136349106503696) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513262256791027728) (lf 138550545711156) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 130857723101360) (lf 1130480481410842632) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12282159251) (lf 774708756708950046) (lf 9076590800270807924758) (lf 12282159251)) (node (lf 417835) (lf 954842294296150032) (lf 417835) (lf 417835)) (node (lf 778323) (lf 7896071249239915102252) (lf 778323) (lf 778323)) (node (lf 66528440393785) (lf 1130512367651176462) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15101075601) (lf 900827139535339566) (lf 134154378182736) (lf 15101075601)) (node (lf 12953559217) (lf 7822284264148849655836) (lf 12953559217) (lf 12953559217)) (node (lf 843811) (lf 954858786970566702) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 1130534359494672422) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 1130504673351368752) (lf 155653)) (node (lf 1351843) (lf 1008913530592428078) (lf 134155988795496) (lf 1351843)) (node (lf 680003) (lf 864776898818342940) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 9298167915131978907694) (lf 1876163) (lf 1876163))) (node (node (lf 40133315338247) (lf 3375437) (lf 1130534362313244752) (lf 40133315338247)) (node (lf 8707709976289488437388) (lf 1117009263874179139) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 819742002056183838) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 8265096213702441074752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 6420178585566483398790) (lf 3211649) (lf 9002677717688710758412) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 7084324422609508073488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206729) (lf 123157516910646) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1130500272620437512) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 918821190502998046) (lf 9076689879462610255894) (lf 12282159239)) (node (lf 1548459) (lf 9150593946049359642640) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 7527172396562072010796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 1044920335231418382) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 3227941) (lf 882806692436803640) (lf 1335435)) (node (lf 1368103) (lf 864791188510081078) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 963856090620674076) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 8265060178308352278580) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3391835) (lf 1130534363923857512) (lf 9597722763)) (node (lf 131403519221927) (lf 1135043458626453624) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928820162573) (lf 9298077834343338311710) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 954873080621727816) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956877) (lf 819744752043212816) (lf 114358605185036) (lf 9731956877)) (node (lf 31339772796951) (lf 9150368766067990708240) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 136352864600136) (lf 16309199059) (lf 16309199059)) (node (lf 68727329169461) (lf 1107970729612066824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1515657) (lf 13423370312) (lf 114360350015526) (lf 1515657)) (node (lf 4362575917) (lf 711654511487467548) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9150548925446248644652) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 10403086356) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 16845930564) (lf 10000343173)) (node (lf 11745468587) (lf 1008911876090257472) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 138549069316126) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 8265006136212335362102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3309929) (lf 6493893499862860808200) (lf 112709673787531)) (node (lf 1369121227842879504) (lf 7822122127965194256400) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8117504253868195217548) (lf 95669054717996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 963882478899740748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 1134996725959720976) (lf 7674638246268285353998) (lf 1543675923)) (node (lf 135802505322663) (lf 7822239221555506102288) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 136354475212896) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 891797947766325260) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14832345237) (lf 810742501865848876) (lf 134152230699056) (lf 14832345237)) (node (lf 12684992669) (lf 8264916049926136627228) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 9297969756748374245422) (lf 16980353237) (lf 16980353237)) (node (lf 8523817025) (lf 747687708499165220) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 1130531063107223622) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 1135017065582231619) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12101424440460528091144) (lf 7822203200455068467230) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 1116992771602710582) (lf 16040911047) (lf 16040911047))) (node (node (lf 17043571204107) (lf 3252619) (lf 114358336749576) (lf 17043571204107)) (node (lf 12148170899) (lf 9297870661063897497616) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 123156980039726) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040960177) (lf 1008923972731666518) (lf 16040960177) (lf 16040960177))) (node (node (lf 12147990677) (lf 864780749122306076) (lf 8781541973183208931348) (lf 12147990677)) (node (lf 12953526455) (lf 900799098767605776) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 8264952087519248678956) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 1098963530625744908) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1581215) (lf 1116999921515298860) (lf 8707800060372300988486) (lf 1581215)) (node (lf 12953575599) (lf 8264952078723155656732) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 9298059828740921819182) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 891803996086911014) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3440925) (lf 1130512369932877872) (lf 286739)) (node (lf 1351717) (lf 1135014320159031342) (lf 135255768875116) (lf 1351717)) (node (lf 1728707) (lf 900805695837372444) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1135002772065714222) (lf 1892547) (lf 1892547))) (node (node (lf 1188989884648439812) (lf 3539277) (lf 15570264168) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 117656200593475) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772262603) (lf 7896071241543333707806) (lf 15772262603) (lf 15772262603)) (node (lf 1117020816129425608) (lf 8265105220901695832128) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361898509) (lf 702640711203520528) (lf 7674593209172499939340) (lf 44531361898509)) (node (lf 134702322573477) (lf 7895981161854204739600) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712273) (lf 109964048269376) (lf 1712273) (lf 1712273)) (node (lf 16577880243) (lf 891797947497889800) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 1135014319085289502) (lf 96768029491236) (lf 118209782145171)) (node (lf 1564843) (lf 1116971880881782800) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 900814491930394668) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 1071941932995690510) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 16845832248) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1135007172595253302) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167502018) (lf 9298275991627431346204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 8265096207105371308084) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3318163) (lf 1071986464089030764) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 138549404876924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 9298113863140357341214) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 9298167929425630068808) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 97316511015049) (lf 900827137522073616) (lf 127552744914956) (lf 97316511015049)) (node (lf 30239992635415) (lf 7084360451406527102992) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309182611) (lf 123158993305676) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 1130484879725854732) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 253979) (lf 15033720928) (lf 101166881374256) (lf 253979)) (node (lf 4094074909) (lf 105563585773596) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 9298167914032467279916) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 1071941933398343700) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 1130533261996294212) (lf 11074117765)) (node (lf 15772016811) (lf 1116999922857476160) (lf 15772016811) (lf 15772016811)) (node (lf 8486466154191170060422) (lf 7084324430306089467934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 8265042165009354391606) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 3244397) (lf 6789194527430081380360) (lf 112709673787525)) (node (lf 12953460911) (lf 9297861653864642740240) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898083468) (lf 112161729380396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 9298276018015710412876) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 79173293465616) (lf 108861181181966) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9297978747454954586128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 16644030584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 1130517865075179532) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 8117414155484147122316) (lf 878307491996762156) (lf 8781541992974418231352) (lf 8117414155484147122316)) (node (lf 1564735) (lf 6641611578635998052380) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 9150404811357684154414) (lf 16980353181) (lf 16980353181)) (node (lf 8389402689) (lf 1130512369127571492) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 1130534361642156102) (lf 4765048839)) (node (lf 97318390292621) (lf 109964250038344) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 9297942726354516951070) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 7896107289032050409536) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603766799) (lf 3391869) (lf 129751499767816) (lf 25840603766799)) (node (lf 8929043885775664726162) (lf 98965710602256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 100067638165556) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906709713) (lf 9298276029010826690656) (lf 15906709713) (lf 15906709713))) (node (node (lf 14295670933) (lf 954848888547205148) (lf 130851816718356) (lf 14295670933)) (node (lf 136902151184565) (lf 9150503874056812068880) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108003719927611542) (lf 7084369473998944649260) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1117028513516142774) (lf 738675560569667598) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1286289) (lf 94568939765804) (lf 134153707094086) (lf 1286289)) (node (lf 12819226783) (lf 7084369465202851627036) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 8265060175009817395246) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 11141341222) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 16845766704) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 864790088998453300) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 9150503880653881835548) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 7822284277342989189172) (lf 1925283) (lf 1925283))) (node (node (lf 13490004103) (lf 3424597) (lf 15973179502) (lf 13490004103)) (node (lf 61026049810447) (lf 1135030262339436640) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772246155) (lf 864777998329970718) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 9150593972437638709312) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 9664225296) (lf 96766418878476) (lf 26939175837705)) (node (lf 134702322458773) (lf 774698309201002512) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432081) (lf 123158187999296) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867123) (lf 10402988040) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237141) (lf 11544059948) (lf 114360215797796) (lf 1237141)) (node (lf 1466523) (lf 6420178592157042720796) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 9150503889449974857772) (lf 2056415) (lf 2056415)) (node (lf 136905708437688) (lf 738675560972320788) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 891820488761327684) (lf 2483101701)) (node (lf 819750800901554310) (lf 918839888039215168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 95668115193886) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9298167918430513791028) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3514795) (lf 1130538762373087342) (lf 24740957888523)) (node (lf 8781505959783715618958) (lf 85771570872336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 9298122870339612098590) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1135017065716875336) (lf 15906676941) (lf 15906676941))) (node (node (lf 97316510998665) (lf 954852740864573456) (lf 6124994650483552600078) (lf 97316510998665)) (node (lf 93696104730989123407855638) (lf 7896017190651223769104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 123159530176596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104933028053) (lf 1130494775330652172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269899) (lf 16644595832) (lf 8560172052492199690288) (lf 1269899)) (node (lf 8389107741) (lf 123155772080156) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1135001672554086444) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 1130511268676403222) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 1130537660042870852) (lf 13221798021)) (node (lf 59926672416811) (lf 105564056043584) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 8264916051025648255006) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 918834387998048310) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552966797) (lf 3244399) (lf 96766150443016) (lf 112711552966797)) (node (lf 12953460881) (lf 6641539514444890226704) (lf 12953460881) (lf 12953460881)) (node (lf 16040730823) (lf 138550008840236) (lf 16040730823) (lf 16040730823)) (node (lf 16040943791) (lf 9150593983432754987092) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 774708756574732316) (lf 130851414065166) (lf 46732801187861)) (node (lf 35737953558581) (lf 7822284257551779889168) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672326) (lf 7084333445201925619756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69827109511223) (lf 16845471756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10551960982613777399830) (lf 918841537910636588) (lf 114362363281476) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 7822203199355556839452) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 7527136368864564609070) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 1071946881670430756) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 1130538759688732742) (lf 13355786375)) (node (lf 130304007577765) (lf 1008918473160097859) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 7822230222052832739358) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 900825487046672448) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731956875) (lf 3506557) (lf 8707908112678497615880) (lf 9731956875)) (node (lf 29140480991253) (lf 112159850332176) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 116560312827956) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 107762542403652) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 47832447049751) (lf 1135014318951071772) (lf 7305703369191469744150) (lf 47832447049751)) (node (lf 499763) (lf 8265096187314162008080) (lf 499763) (lf 499763)) (node (lf 761939) (lf 7379562415175108132908) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 882790748645785614) (lf 2039929) (lf 2039929))) (node (node (lf 1581201) (lf 819750800632234030) (lf 127557308317776) (lf 1581201)) (node (lf 11806208975238779568176) (lf 819740902544556060) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 8265096203806836424750) (lf 876645) (lf 876645)) (node (lf 3293455) (lf 1062940781927301158) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1130533260654116912) (lf 1204359)) (node (lf 1026919682631049378) (lf 1116991671687995444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 9298113862040845713436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 9298023803242437673012) (lf 1876069) (lf 1876069))) (node (node (lf 13490069641) (lf 3408215) (lf 16510050422) (lf 13490069641)) (node (lf 91277957943850287122169894) (lf 123153758814275) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710789) (lf 9298059819944828796958) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930162339885) (lf 1116998269160849472) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035244958226898321416) (lf 878296495001272336) (lf 101164465455116) (lf 10035244958226898321416)) (node (lf 9002839869819446395028) (lf 7527055287578597376016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 112163608428616) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1130533257969762312) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416376969) (lf 12080930868) (lf 96768163708966) (lf 12416376969)) (node (lf 2056347) (lf 7895918118056491204636) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 8265096202707324796972) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 882790749048438804) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 1130517868833275972) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 954868679756505152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 112160789856286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 1135006070600597556) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3309923) (lf 6789032397843495747592) (lf 42333143965709)) (node (lf 26941189365777) (lf 6715317483540607893520) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323533) (lf 1008893186406088734) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 9298113888429124780108) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 1008885487811190800) (lf 82472901722126) (lf 11879456905)) (node (lf 135802102669463) (lf 810727106220032016) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641074869) (lf 828747552983023628) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020038606868) (lf 1032259) (lf 8707800048277673082928) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 6420241642551826022428) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 7527082325669036064814) (lf 15101305037) (lf 15101305037)) (node (lf 8523849849) (lf 16845553686) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1130517868967493702) (lf 1543577607)) (node (lf 59926403915789) (lf 918844280247222339) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 6641611579735509680158) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 9150593966940080570422) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7674728314962298044424) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 7822131135164449013776) (lf 3557187603) (lf 3557187603)) (node (lf 16040681615) (lf 109962840309806) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 1117009264277127252) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 783712101566103580) (lf 101165002326036) (lf 12147925139)) (node (lf 1405189058262908980) (lf 9298023783451228373008) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 135804116164807) (lf 9297942734051098345516) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775538391) (lf 1062934733606715404) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191210140077751713934) (lf 1008900880973979692) (lf 130855037943876) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 9297942725255005323292) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 9150449847353957941294) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 1130500274633703462) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 1130531063778312272) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 1135019269370642508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 810734802801426462) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598311496) (lf 9150503900445091135552) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 11745222795) (lf 3408255) (lf 6051198665889813790732) (lf 11745222795)) (node (lf 64325255864357) (lf 138548129792016) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 12080627764) (lf 14027432137) (lf 14027432137)) (node (lf 130857454665904) (lf 698136016694919176) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14429642899) (lf 864780749256523806) (lf 107762206408726) (lf 14429642899)) (node (lf 1007659) (lf 8265105194513416765456) (lf 1007659) (lf 1007659)) (node (lf 778315) (lf 8265006130714777223212) (lf 778315) (lf 778315)) (node (lf 8121147497) (lf 936833944174329870) (lf 8121147497) (lf 8121147497))) (node (node (lf 1008911880251736208) (lf 918841538044854318) (lf 135253889826896) (lf 1008911880251736208)) (node (lf 869299194305118384) (lf 7896071240443822080028) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 106994141370981130044981282) (lf 8265105211006091182126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1098969578946330662) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 286725) (lf 3293463) (lf 882802294390292528) (lf 286725)) (node (lf 1368227) (lf 1116988376039227438) (lf 135255500439656) (lf 1368227)) (node (lf 1614019) (lf 7527172387765978988572) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1008901982499110958) (lf 1876131) (lf 1876131))) (node (node (lf 1188959098322862084) (lf 3391821) (lf 1130537660848177232) (lf 1188959098322862084)) (node (lf 1433647) (lf 1135023662652096579) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 7379562407478526738462) (lf 7181279307) (lf 7181279307)) (node (lf 16712016101) (lf 9150539929242110165056) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 3244417) (lf 7674521151578461880332) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 7379472327789397770256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712329) (lf 136351656640566) (lf 1712329) (lf 1712329)) (node (lf 16443662547) (lf 1130504670667014152) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 954849988058832926) (lf 114359276273686) (lf 14429642887)) (node (lf 1548443) (lf 9298167898639304491024) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 7896107278036934131756) (lf 1827037) (lf 1827037)) (node (lf 8121032761) (lf 1130531059349127182) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597579) (lf 3309861) (lf 1130511270958104632) (lf 1597579)) (node (lf 30239724199943) (lf 1008906383028650038) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907571875973) (lf 9150593952646429409308) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 9150503893848021368884) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3440987) (lf 1130537662458789992) (lf 11476770955)) (node (lf 105015240155279) (lf 136350381621368) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 918821193858514974) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484331) (lf 9298122893429356281928) (lf 16980484331) (lf 16980484331))) (node (node (lf 97316511015053) (lf 864780748316999696) (lf 8707800028486463782924) (lf 97316511015053)) (node (lf 31339772698647) (lf 9297942718657935556624) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 138551887888456) (lf 14295916691) (lf 14295916691)) (node (lf 112434528969722038816768052) (lf 1130538755527983112) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 101165137297544) (lf 13691543628) (lf 129753513033766) (lf 101165137297544)) (node (lf 4362575901) (lf 94568469331996) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 9298122878036193493036) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 16845537300) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 1044942876092203076) (lf 11074084997)) (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 10604232734) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 9150449851752004452406) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3342697) (lf 7674485120582419595272) (lf 95118293049483)) (node (lf 1369129474381414416) (lf 7895909104260166680592) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 8707800064226900869260) (lf 98967589650476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 9150593979034708475980) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422740499) (lf 1134986279256612880) (lf 96766553096206) (lf 3422740499)) (node (lf 135801968320663) (lf 7896026197850478526480) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 138553498501216) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513076) (lf 1130512367516958732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12684861581) (lf 819749701120606252) (lf 135251742343216) (lf 12684861581)) (node (lf 16980091053) (lf 9150359765465805717532) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 810743598894448686) (lf 14832803997) (lf 14832803997)) (node (lf 8523620417) (lf 792723704772952100) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 1062958374113345606) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 1135017070347386952) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614661) (lf 7895990176750040891422) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1135007170112225334) (lf 16040911015) (lf 16040911015))) (node (node (lf 25839664226315) (lf 3449251) (lf 8707800026287440527368) (lf 25839664226315)) (node (lf 16308936883) (lf 711647914417700880) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 136351119769646) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040927441) (lf 9298276023513268551766) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295474325) (lf 864776894858919964) (lf 8707800032884510294036) (lf 14295474325)) (node (lf 136902151184567) (lf 7822338300747308433424) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951430) (lf 9150395803058917769260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805995245751) (lf 1130537656284774412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1843359) (lf 1135001675037114412) (lf 127556637229126) (lf 1843359)) (node (lf 12953575583) (lf 9150395794262824747036) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 900815591442022446) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 1130512369261789222) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 936845489918836784) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 95668451393582) (lf 135256305746036) (lf 29140078338053)) (node (lf 1613893) (lf 7822338307344378200092) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 8264961099116549947444) (lf 1892515) (lf 1892515))) (node (node (lf 1188989885118226438) (lf 3244369) (lf 16846225512) (lf 1188989885118226438)) (node (lf 61026184060943) (lf 1117015863829921888) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758980235) (lf 8265006123018195828766) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 9150548936441364922432) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 711647910458277904) (lf 6789194529629104635916) (lf 26939175854089)) (node (lf 101716973625493) (lf 8264916043329066860560) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 112163071557696) (lf 123709085556937) (lf 123709085556937)) (node (lf 16309182643) (lf 1130512367248523272) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 89620801896478) (lf 107763145932836) (lf 118208171532423)) (node (lf 1564827) (lf 1134986279391297552) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 7822338316140471222316) (lf 1810587) (lf 1810587)) (node (lf 136905641238713) (lf 1130534357884059662) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1130531062167699512) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1135007169977540662) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7822338331541218279556) (lf 1116978477951549468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 954862085505450036) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 1130534364192292972) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 138546921832515) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 954849990877544478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1008916276150272072) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697059465) (lf 918823943845543952) (lf 129751768203276) (lf 114908697059465)) (node (lf 65424633159703) (lf 7379508356586416799760) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 136353133035596) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 698140415009931276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286299) (lf 15033983072) (lf 9076626843361478115376) (lf 1286299)) (node (lf 8389107765) (lf 109961632350236) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1008900882987483180) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 1098963531162615828) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 1071964473856475204) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1135012670153392192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 7527046288075924013086) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 9298059833138968330294) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3309933) (lf 7231916385199915925512) (lf 112711552868493)) (node (lf 11879702673) (lf 702640715162943504) (lf 11879702673) (lf 11879702673)) (node (lf 14027415751) (lf 116559775957036) (lf 14027415751) (lf 14027415751)) (node (lf 13503584176538450182190) (lf 1117004866230616140) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 29139004465171) (lf 107212048416784) (lf 114358739402766) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 819734305474789392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 16912466044) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040562678857908) (lf 9395462156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1302559) (lf 900827139401121836) (lf 114361557975096) (lf 1302559)) (node (lf 4362592311) (lf 6715398554930970476572) (lf 4362592311) (lf 4362592311)) (node (lf 9298167940976408625308) (lf 9297978763947629002798) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8120967233) (lf 11007123492) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 1098987171132375110) (lf 9597689991)) (node (lf 130303739125901) (lf 954875276826345507) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 783713205037154334) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8265042170506912530496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 25840603750411) (lf 3416479) (lf 130851011411976) (lf 25840603750411)) (node (lf 1482805) (lf 100065222246416) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 105565196386356) (lf 1712209) (lf 1712209)) (node (lf 15906709681) (lf 1117015861346893920) (lf 15906709681) (lf 15906709681))) (node (node (lf 117108525670533) (lf 1008892084880957468) (lf 134150351650836) (lf 117108525670533)) (node (lf 16711622837) (lf 9298077826646756917264) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553853078) (lf 8264961094718503436332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028513516011702) (lf 747682759824424974) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1581213) (lf 94566456254508) (lf 135253218738246) (lf 1581213)) (node (lf 864796144030826654) (lf 7527091322972686172188) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305041) (lf 9150503890549486485550) (lf 15101305041) (lf 15101305041)) (node (lf 3195149) (lf 16845684774) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1044931880975925296) (lf 1335429)) (node (lf 99517413499013) (lf 878307492533633076) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 9298077833243826683932) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 7896071253637961613364) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3473749) (lf 16846274670) (lf 9731907717)) (node (lf 34637770711055) (lf 1135030259721961539) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 7822320294045380313118) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9298167925027583557696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 13087408144) (lf 8707655913298387664908) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 6641611572038928285712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206729) (lf 136352327729216) (lf 15101206729) (lf 15101206729)) (node (lf 66528306159701) (lf 16845438984) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659209) (lf 13087637548) (lf 127554355527716) (lf 10134659209)) (node (lf 2056371) (lf 6641539521041959993372) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 9298077842039919706156) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933496) (lf 747682760227078164) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 1130512371275055172) (lf 4630585349)) (node (lf 1035927981531652258) (lf 918839882200670272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630279) (lf 98966650126366) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1008905281033994292) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 3539297) (lf 1130538762775740532) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 6346382602065745772560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 963857190132301854) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 7896161338824648720460) (lf 15906676909) (lf 15906676909))) (node (node (lf 114908697043081) (lf 954842291477438480) (lf 6493929531958414721038) (lf 114908697043081)) (node (lf 93696104730988573316399126) (lf 8264952072126085890064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509879316) (lf 136353669906516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028021) (lf 792718755963994124) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1286173) (lf 16912769148) (lf 108863462883376) (lf 1286173)) (node (lf 12953559221) (lf 136349911810076) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 6715425586424339398702) (lf 6241755165) (lf 6241755165)) (node (lf 9335178535360133824700) (lf 891797948437413910) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 1107993270875504708) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 105561572532288) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 9150359766565317345310) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 954863185017077814) (lf 7986798631) (lf 7986798631))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 8560081958509419560968) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 7084261372214724771856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027382927) (lf 11543756844) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 9298167936022699835476) (lf 1958119) (lf 1958119))) (node (node (lf 46732801122309) (lf 774704902311346204) (lf 135249460641806) (lf 46732801122309)) (node (lf 66524279136309) (lf 7896071233846752313360) (lf 66524279136309) (lf 66524279136309)) (node (lf 12617996332616565440534) (lf 7895990184446622285868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440148023) (lf 1044920335097200652) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551960982613777399822) (lf 954857689941966892) (lf 8707800059272789360708) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7895990175650529263644) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 7822284274044454305838) (lf 6510338079) (lf 6510338079)) (node (lf 3219847) (lf 1098968479434702884) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 13959913552) (lf 10134610055)) (node (lf 103915728511117) (lf 1117004865827602499) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 8264952079822667284510) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311524) (lf 7822338327135587500096) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9731956871) (lf 3539325) (lf 6493893502061884063756) (lf 9731956871)) (node (lf 64324987412517) (lf 116557896908816) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 123157382692916) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723297968) (lf 130852286586990) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10256777044238822162438) (lf 85770363232284) (lf 7674638250666331865110) (lf 10256777044238822162438)) (node (lf 499755) (lf 9150539902853831098384) (lf 499755) (lf 499755)) (node (lf 761931) (lf 7527136367765052981292) (lf 761931) (lf 761931)) (node (lf 8121147509) (lf 1130511268139532302) (lf 8121147509) (lf 8121147509))) (node (node (lf 1843345) (lf 864786796906020910) (lf 129756331606096) (lf 1843345)) (node (lf 12953575609) (lf 7379562406379015110684) (lf 12953575609) (lf 12953575609)) (node (lf 827427) (lf 9150539919346505515054) (lf 827427) (lf 827427)) (node (lf 3375377) (lf 1130533259983028262) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1071953478740197424) (lf 1335431)) (node (lf 1026915284114751620) (lf 1135006073083625524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 954848891365916700) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 864790092957876276) (lf 7315726437) (lf 7315726437))) (node (node (lf 900799099506311300) (lf 3424599) (lf 16846340214) (lf 900799099506311300)) (node (lf 91277957943850287122169870) (lf 123158389571680) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710733) (lf 900806795349000222) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1135012667670364224) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750796) (lf 783715955024183312) (lf 7674728317161321299980) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 7822203192758487072784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 116561655005256) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867061) (lf 1071941932593037320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220745) (lf 12215148598) (lf 9076590809066900946982) (lf 1220745)) (node (lf 9224227824150015983770) (lf 8264852999531353325596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 9298113870836938735660) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 1130511268542185492) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 13153894427) (lf 4630683653)) (node (lf 1400875) (lf 954870336271843392) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 116558836432926) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 7379562420672666271798) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3178857) (lf 7674476113383164837896) (lf 42334217707533)) (node (lf 35737416622097) (lf 7084252365015470014480) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629957) (lf 9298275992726942973982) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 954875279644983372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14026940553) (lf 1116971880478433296) (lf 6494001589552452780046) (lf 14026940553)) (node (lf 100617327796375) (lf 7084369458605781860368) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 136353804124246) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 1130504670935449612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606860) (lf 1597566) (lf 127555160834096) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 7084324429206577840156) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 7896017207143898185774) (lf 16980386013) (lf 16980386013)) (node (lf 8523849825) (lf 1044920335768289302) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 13288824902) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 918844288233209928) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 7084333437505344225310) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 9298167919530025418806) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 107761266884616) (lf 7527046286980775231620)) (node (lf 7717953587) (lf 7895918111459421437968) (lf 7717953587) (lf 7717953587)) (node (lf 14966907023) (lf 112161863598126) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 1135023662786642004) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 810737553593761820) (lf 7674728321559367811092) (lf 14295408787)) (node (lf 106115288719541) (lf 864770301748576272) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 783720901618548780) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775538359) (lf 1130533258238197772) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302685) (lf 1008913530458210348) (lf 134153572876356) (lf 1302685)) (node (lf 8523341871) (lf 783712105525526556) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 9298023799943902789678) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 1130504672680280102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1062963871671484496) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 112158642372675) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 7527091324072197799966) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621361843598295112) (lf 9298077853035035983936) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10671480967) (lf 3441023) (lf 6493920523659648335884) (lf 10671480967)) (node (lf 64325255864341) (lf 9664708624) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 105565330604086) (lf 15101206733) (lf 15101206733)) (node (lf 129757943038128) (lf 1130484879457419272) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10671546503) (lf 864777994370547742) (lf 7674737329858134196246) (lf 10671546503)) (node (lf 94905178124558540946620442) (lf 9150548910053085855760) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 9150449846254446313516) (lf 1007711) (lf 1007711)) (node (lf 8121147449) (lf 1130517865209397262) (lf 8121147449) (lf 8121147449))) (node (node (lf 303139) (lf 954858789453594670) (lf 8707908152260916215888) (lf 303139)) (node (lf 565315) (lf 8265006121918684200988) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 9298122879135705120814) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 1130537658029604902) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p35546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcbc41852e3863e21f22a9c6550aa610ea970d2cb00c2231404692df915a1faa1a8c66900ea11321a7c34f07160d42418c2011061235e1008329045e464c33e47f391ca1fca418c64f00d208ba402c201028a0c9c117817710620c7e46b8804863b0c7c1c1831ca5bb178c21f8566a4af020492b52db82ce171c2a44d699ad238741d98d609ad30ea41d183a51ad14b6696a92d78f9a1f1c6a752d59a8e1f046a452d3840a013410d474f891613923a4c74f0c061d22968c8f31077237441d52cf8e3e1c8474452cd89d6138c0568104907f21ac41f52cb8c9a19ea964c241053d4b1e32182228a7b14f42d152c5814a035a961c3e906914afe95f91f4a583218c463487791d221dc21c421183fe00e412e8210a57f47ec3c291cea57b02940824903814a036a3b8c7050e951dbe3b7860b0ee108f6335823c89670f9425948ff880e16ec2de843490c3240c1bf886b10c1214e19a88ff0a5b239c4294161880e180c29684350b8e05842a452bb84fa0a1412380d8a5731db43b583470ad14ade05280d8a56b06d40d780d8a567149438848e191d62382958c209048e00b2957c06123994ab6194822ea557007c30d52a98cb210e62008438a54f1004036843aa54b0b8c1cf52a3870e0e6413d52a1840e199c30d529f845e4a7645c87e4a2ff11648bf52878bc2139293ec06f0155430e08c811b218549e693c8b3b0e3a2cca93cc71f0e422de293bc08b1047208c938c8eb0fcd47ce461884b91ca212a8f8c67923df08b48c9c8b9117d211e4748846a2ff45fc8c9808aa39b100421c808b10ee464e47487e4a30b0914156489591ce22528c1c0490865460630d87a50e16168a8bfc401040220ac43b822f0eae10ea20dc3ff083545de4748876a2eb07fc10847078f4a1c1a8b9c3ff0c46117420d47078e0e168a8b8c35d105623a442a40ab848a02ac08251658e861eca070c1830bca077206ec0dd0026038289ec4f5023d44ee34585110dfd44e639f872f0c3512ce12282c9056512b62568577096515662ac87df10311ed62e487b4a26b1e8c3d987b50e0a18e430d4829840a011c320831104411f5e029842e8fab1f9c29fc00f0fae1f5229dc63508590aa63128210846b081c19c823a8017045c02e806100b6002c154917f227208d426c9182846b002c02e82a900c2016402f9171022a45d402d9139054608d41fd9181040e08e4335877d230908d6005805d0552018402c805f22e204548ba805b22720a8c1fd8207047208d433591850f7235341b487988553002c08a811700ba017c02d8059055245dc8b9913b0687081c33682388553002c02e805f00b644d4336820700b208e493b82a30016017402d913c8017045c03088290016478a0edc53b0a7e168a005c82900be018400591a2810b17a40fe400b905249e44148085020e018402c81db055249f493882a3020a136401181b5032a066c0c9834706860cfc830805907f6002c8f791e70f02472a1fdc2070cc208e2005c107001600041cf83fb0de64a7c94e91f323e2464c8b2928723994a7694e91eea53f09c416b529d8f321ee42838eb2a537192433e527da4e20a8c0c4927c855302ac1548104a4e320a408a8061236d20a6938811700be46949388828a52b1cf43cb5271a52a49c408b929b00b6453a94dc66d040e016494cc2a304714a1e3259286a52b045c08a91bb24e30164938866d0812062494a5297840e08ea94ac50708994a4e90a8c15017e2f1a946c40725194a46203820500aa00b2947c5230b4549f6103927ca51b10d427e8432897f18ec25f842ca51718ec25f84349053017c02d882891c71e6469248d38b86168a3ffc8eb0ffd1f6e47488d28abf1f6c47144d3899e134c2af85a2a5133e3c7c685a2a50f189417d867b04264a1693d88c0a507190c02a8430a50322b4439527f840e08d289ac4d7226949f602c8234a4f723ac411527980c2016c8a6482989ae45023eec7dd105149c602c9270815f06d40575277822a01848db811500b6135c8a3513ba2760a8c8b952758b7a122c27f84c4a4e71efc6cf4d8b8f7e362a937c4d724dd49a62dc85ad1b5920569348814a4e3081c92b526f89aa0aca936c66b047549ae08182b2a4d323ec457416f82de0584016526782be05ac01652658b86151a931c2070cda08f2930c5bd0a1e131292fc8710fe323943f848cd91ca233292ec7050e89241e4728906a4b71e8c3da525991d621ba92bc66d0475226e47d889aa4ab202c458483991de20e23efc7df113d49369268c9503de2e92926c1e52499494e43988ad104d49461dc923aa49f213c473880ca49b077c602524b8cf6492643788eb118123c642788e711e1491e12282aea48b17fc3b652438fc623d2920c6630ed948fe1c982b6a47b0824105839ea47709141405239891e168a91bc385055d48d63d183c70d8a1eda3f0c7e10ff6047a919c867101723bc4055231881610342d1522f8a3e14da916c51f0ab148ae1719229848a0efc1cf5227835616e40de5225904222e6474882a8fa71f4c45c85fc90872374421484191f62102911c5230a9123b647788eca443219490fc8fb10294876480881d916a207247cc8fb11f11f8e3f18810a43706ac05d81bf2433047c90bc80b11de1fe290ad2151b2a02f45885215817603045b65213835616b41d381bca42306b42eb83d303a9) (ReplayFast.packedGroup 6 0x29e053824ea4bf189c051803b04b6030c92f841aa72712848b9536fa6de13e29c8c48b09854e3e2df87aea71b2394997532380d24c8a9c5c5bb0a8d464e8c99340a71322fc8bb92a8a70f16f426153858db61bea9c1c6210f0a19ea973c03b25cd23561fe8383069118ae315841c8beb22d441785f511a94e062f383eb03b94dfe024937d8c6a10c23c6c65d0f1a1a329bdc4e909164de605480d8a6ef081c016537585d2052a9b9c5470b3213129b8c48b09894dbe4478870900b1964402536d903e161233fc369069d19f633f85f30cf94dae33386db04714da644784f8a6cf01d44734fcd9f963f342d15365a4924d828c9d19326c14d060329340a6c7193c11653618c4619e29afc66508994b9e2519172a5c31e6c3828798906b20d495452b98c421e1433f521b8c7610c28f8c7730e0a1e6a8f7c5910b3213928bfc4930059220603392a90cb20a2c41ac881106a08b2152c2a522cb199c11c48fba32211448c748e58b0e2392477c5e10e9d235e3c088d691ab235436848eb8cda1132473c65f089923962c584e48caf195c8bf48df8cd64ae246bc64f11ad237622d92e0917b0ec490d48b58c9e47c2456c64f23dd024602f809082c300540b048ab880e4d7a454c05b2681229e02f92f88bef01a42fb488b880e4b9a197c06d065d154e2008552855307fc154486b8f4645920dec1ab037907460d681d083af06b40eb47ad8f3a1eb210ac1ff0429084e0ff8212837f06ac0df41c1835607020dcc1ab037106ee0d581ba882f0ffc20b441987fe10620ecc1ad03b107560d681d483a706b40e9422b840208aa21dc401087508b6100822c8f771e7c3dd443d880210f240fc86b103d204e43588128ffb21ac3fe4863916a222a3f6c8630fd9003e456800e90ff22b443f4807915a201a3fac8ad0fe9222646e88889107237444147fb91ba1fea427c8e7109d2176477885c8fb323bc3ec488791de221a381c8fb0e05217e47d885e90a323ec428488f91ca223a3f7c8eb0fdd1c0e46f87028bfb22f42fe458591561612452c8a70b09228e454858490bf228c2c2485d914a16121bfc85f06fd216e42e837e8fb3216c1bf400f8fb2003a987c067261d4bfe03692fe86a310241a852c7840a4b1a959c7a5256508463148210a55301b495440e1836203823dac7a30f691f5e20387d6897f101c25f528b880e4a2a29dc4070a7508d603e8234829706cc0a547118f4a1c42127c209049d08e61038238846f081c11b41cd835e0732111c205044508861028220843b081410e421f840a087a217c407085d10d620384348d2f1e9c34b47b38f461eca3d8c7a30f611ebe3d187ae889b102422642ed84160bb210dc205043507760d881dc8f6f1e8c3db4431880e10c2216c407085949b603e926c80ff19a403f52638102498a941c407250548d62e49234a6bf12ec218529987260e341a5417982f200b2142c073040e4a6213fc27f070a0a129aec58b09d14d6e36d86fca6b3008c06b53178c764c5a915c3e924552046408837f116a217a41ac863106947be100929b051a47ba9abc48b099147c6100828d23e14d568c98678a4db081c1a3926ca6a74bb433c53518bce4d3e24584e28477081c11d534d9162224e477889286271e2c189534b839e07f22a0d23307e914f62a0853c883b0ffc20e422f840208ba991c2010c9e4c8a9a4c3c3073d460e3269182a68f0424045423d80fa081c1a3823ca68b193421c5257840e495a9a1c0fd00594bae10092ea913f15542c2889f11ce229a92bc33924ad4d0632792f8a67f188c3248678a67b14d497ed2fd11254c5632692ec86271c1431f8312847719ac11d52c1a4924b2a474d2c10fd920ae30f86788ac7158c98a47eb810e096c3f582c5115a21322b2c82b11d21f9404344df89be168a03fc40900fe1594226533b821e021a402c06910094ce62e18548a66f4b6c0fe48cb91d6232a275c48b0b45139e273859309d54cd631585310e4d024619491710121235647288d4a667096c31384a725e94cc642382c491b71b4441a886311b5216647d885906fd4be610092f8a65f17842f8532d8e0a1daa995c0330119056617f853102b14ca61e18316a64f081c92b454f8eca0d3a2a5c54b0b12153a43dc7650ad910ce20384328fe703cc3f9887aa64b16642c98566908f211c415480191d220022fbc5f70be64c8e193822ea64316642b35317880e013c98b531f850e1b4298ec48b09d102461008090a6371ee41468ceaa5eb1a3c352432f88020cbc2a992ff25ea21fa98cc4090c62013c2349317898210c298ac55d0b454c4e2f185a2a6231944368530f8ca210e2986c1c300960362985c1f51a1922ee2f992ae90e723ac45d85fc8abf157c43953098fce0222983c65f08d218d4346530590de0222189c54306261d2a956c20100be024632b92ac811f023c000809084770cec11d53038cb24aba938c80b102d21be938886ea603072c0b852ff8402196411752fd91de4bee45885eaa53f0804193929f011d4be6145822c918f460c04642778fda218c463867884db09dc136839ea5ef496443c52f5915a20ca979c59309854bc630f867aa5df19ec976c43922ee22fa975c28d0459460e3f68863110210e22b7c40908d6460a2b6c56d0b2215ba974c5230ad54b9e382863f0c354b8e9718176a5cb012c0e192b69063)) (q (ReplayFast.packedGroup 6 0x4be694e808aa0ff087c10286050059419e0d981b513a22754016504ba09612942508f40a0973d2c253903a9f130e1c1cc8281036606d47ae8f89005a08147e9825713293e261c38399050200e47fa8f5d0b42163c20384090996412c833803b0cb201b4a5d8fd304ae18bc4ea91750946208483f88b925f213647c454c1825e041201cc1b3036a081c016860500723d74a5c821f1fa552fe32692aea973095c4cb40398b1e168420384cb081252e412c862913aa00e47a08f45008252fc7ab864d08a64ee69dc82a8a97f163c2d08407099609644ea80391e8212843738f4a807306bc12c8959080e00e425384a5017a40eca5f86e7208d52fe12c891d0812101c81a86290c9a0aa4412927b0a36212c46089df058e1f3c33b54b98c0a101ca5c825b13aa129c10f8fc8a973087c79854b5870e0e641408f5d0ce23cdc7b086f9296a3d847ae861f070e0e641408f3703660e3c0da8f33055e0a344e182591e620814948802d1e8210247a2806d08a622d24e1c1b3036a270c4e0802ca96b187c0d981b5040e00b42038f41297252d4a5ec2591e6152e60da81b30c92081ca5c802d2977181410f54b9836a06cc9488f41005e011c77c84610cf2231496f808d2676018479494b789ae3d12a5ac4091e8a114c28389ce90d717141e1886aa96703040df54b18d521ad430d54af881a10242b454ad8bca1d940c8856aa9570f242e6949724b61ca4a53418f8412081c156418b8316063c01644998baa1e7c0d585ad10b90c5618a8498a953092c15954a78d661a9c30d54a58e621d0430d54a38ba6175474954a18c1617fc3a5549f8d72132a45bc5ad29391ff608f87fd116d0dde341844508f109a62cc85930ad5098e134837704c54c76280931ca93b0ec405d81bea93717542eb8c94a933171c39a949787921ecaa36c5cd28d9523e1d282bb291d5256308874c8933190411142b58b02126429a42b1856a0e3415854938bc605f42b5549181f21b6c16782b2a91f0904132548d8d72130aa45c1670a8d4a6694c82aea9131f0c3e48eb4a90f1c9418354858a56052aa41c4490e9d5206022809ea8ff0ef492d547d8b1215aa90ec5dd07c21d6c90e547b80f249faa3cd32709cd51de24980aea8eb18f410f547384a60c0a90ec1750f7648740ec421d8c7a0872478c81d10890c164788304a8e30b6c1ab8304a8df1a7c2da87aca8db0f2492d546b8a1a1b6c07c84e88897112c27354698e6e1ecaa33c49301ea02baa32c2250ea20d3aa31c2312585518600785fca8bf1adc355861aa8a70f1ca29545d8b261322a2dc4990a65516631d8432a8af05b42a454558a5a2062a29c5bf2889514631f8430a89f199c11b544d8a4e052a44cc8131131512e140827b0c7a0882a24c5230ad1511e223861aa88b1aec92d54438d7a033c14048618f3e1d6c16d8860a8830e4c13e543f871a09f2a1ec8950a65218643087baa8770f94159543985b62162a1bc2f704cd50c6a1884aaa86b0eac2d780c1286705540e054319112203aa17c5490a8a50b6029921aa857014410d54298c6e087289ec0bf01da0af40eb913d0ff6206aa13c637284b011c10f536788de4d9a99dc05b26754f469e88823011d4d263a5874505c64d22a11d3d3022a49da0a4c14905d9508601a811524ee504a005c00b0119459632786250cf107ee68681fb1a4518ae298862a852f01e48b242918c4a00d4327805b0fce1f9493d88b90552084c4549363045e0b6c1d58291052e20de42c883704c9507e026821ea83b118c33c54018c865002a0dd2df010d4fae02893ea8e131c24176530180964c02a0cc23924564a5aa0bc89d0aa95056027842ea82718949e954118c86015421a540fa5be231433e540d90960b12a05c64d08b600d4a04c62527f9501e312864927724f4a9a3c03100b64d1a005c00b011d501602883152795500e1888220a803015421953ff8062192408b93fd84ee022a9fdc2b90df14fe614c93629157119c45553f78c9219e49fac8c525be023a9a9c64926a5231e03088c6a7e721dc41053f18c6a11c4455c04f11554fbe25793ed9112228a26fc2570589136e26d84dea5d7194c97553eb8c6e4fa61878220a7cf125c9f2c62f08354f66329803102124f629f1c45508714f860b6831aa7bf123434b53dd85c60d329edcd0d1a4a1f2c69353d985324f5e045929d0459473632880610062045c8e652f7892e10e497b841aa7ab106c9248678a7a700e412b9174a7a300fc17d8212a79f01a4193822ea5df114c03592eea79b225445253cb8c8208829e4c2e307d20d329e3c2c523e747cc33e53c58b0e15aa9e1c3bf24754f060b69222a77f05f40a553bd808e01cc9d753bb8c6e087a9dcd27b276f230433c53138a464c4a9dac5c326ad4ece9c48678a763010c04f53af8cc218dc9d6d29704720884915821ea757190c11053a9871a0a029d3c643043d4e96139821ea747178c98e5193809211d404f44cd8c9e464a263c4c70b16133241ac65900da0a3441a53718cda03e411c52c18c464b049735365a6e2122c2c384e2a2cb0aac8b24693a6ca4b9a137c77d0ce9029e1378693014d4e861f183fc90b720ec42d530f90ba22c23f9c067261e0a3c3f9539f85c60c5a9cec66b04714e6e126861aa733230433a53978b2e168427245438a8610d2977c64d0c464bba9cac5e703b9) (ReplayFast.packedGroup 6 0x129c230841a91931bfc426c84d001200e431493d3104e4b7c41287f1022a096c01788c913c9236682f845920ed232625286e720ed213612d8009070e0e6414085a10b1e213437384c9232a1294666484d84b600241c38399050216840d9858f036a4a442658ccd0dce412a423c4a724bd1fae4679281083500261cc8847050e00e40178387050200243f5884d0fde09643149175104220943ed88cd11923c7c024904e91931fbc3148259050e0e641c7868f0da21a9432888c90092412c937903491930e641c78ef91e1a04649378f10909b0e1c1cc8281050e1fac1c782b30b42163c20784cb109a236434788db1df204649998f11119249bc3ed93111e19236e2c785a1081e132c02394bb1f123cc246ccf1f008e3f52426c627005e09648ba8821104a1f6c466884d1f123d82426c627081e1a3c36893330d4a1944a5b904a8fd700bc3f5884d1df201240238f4129763cc431382c522ea212693d8848909b096c1628849119649ec99982110fdf1fbc02a80491e011fbe78480471f911fae2d0858f1ec23c7c12d80490996413c2538ff480130e641c7884705660a1c01c802f001252ec426862922ea208441287db10960b141cc838f050e046c08a8f4b1ec249bc34786d10ca23d12004c399071e211c1598287007206cc0da92910012046c08a8f4b1ec2236c937868f1e8a194403086d1087221fc46c4009836a06cc9488287005e00243f787eb11b73d0422a88da8fdf1fbc0454009836a06cc9488009011e1fbe3f4884b058a096c7a8400980c2002446d87ef209e41ac22f89c389ae420a46dcf411e8a117c26b8f4a8fdf096c162884911961fbc99980c3206a135c825484d805e16842cb858f0b3a52ec7988115058a212442687ef25be021c004806101863f3425284d72329211e01c838707320a0446d94bb1fa6419c4e189f11e0204547ae88471f893d7646d906713e2270c7808115070e0e6414094bb1eb94ffe42583f3058d3d7611c8f5d15d127c631489c320ce0e1c1cc82810072236c7e9868f297606d40d88211104a233442586a5215a12944f88f1129863bf24f8c9c3070e0e64140803911b63f4c34794bb0c52084441288cd0d4a129442590ad0d464ccc41381b50362045416282c7051a27c49ff904b29863dd29ffc115297600e401785a10b2e4ffc2719263296a113c234940720f552d696f88eb0312021c02e8fbaa7ff0e1c1cc82810a1a1f0458a49f1836a06c47b794c31fd1270e1c38399050200e446d8fd329760e1c1cc8281036a06c44e18cc51e660a3c11c8f290cc227c40825067870e0e64140803911b63f4ca5d90671e6218a4024868f005e45d441288cd0d4a412c9bb8f29051e33129bbc1b503625302833c58f0b4200e402484cb070e0e6414088db1fa61a3ca5d81b50362419c3148211104a233442593330d4a412c85694c11ee942b6147810b0589419e0248f891f913fd604b8b089fa752ec2d0858f1ec23f547e98f1f0092132c7c4904e9fa73d84017811515d2084441288270fe24b7c7b081151fa604c499d8f8c9fa73d8484184a513cb030c004808691b70e1c1cc82810b4206cc2c781b52522132c46d904f1ec2129c12d8ccc91b7163c2d081b503664a442658039008e0e1c1cc82810d1e27947a08ef90c4e236c79982390cda19847a28f5708aa01849a949e584b627947c4c4a719993d7633089f18a1a1be24f2c25b1e1204544e18fe1047219b43309035208e018422d861f27fe332c57485192075270e1468cc4908f0a34329805f058a211c116495991d2002a46dc28d0ca6017c46d822c80730e1c1cc828120fe00e248ec06110ef022c4749360807300e41c38399050206cc1c7858f036a3e2443b94bb20ce270c15982af040e00b42038f5d209624747b094b51eae496c4f889eb0f721ef43d58f6913ca1e247b2491d835e256405e813112393d767ae94b91fa5270ea5d9067036606d44e194bd26ee42b47e9828d1fea081ca5c802ca6ef270c83385a10366165c0da84a52992531484184e3051a10249bb8fe8a99316840d98597036a406c103802d081213b2a62c1b50362530e2868104a97b270c0d981b503623d747b0828d051e3ccc7948207020a00b4203850d209552eea5d94bd1eb921de7c48039070e0e6414085a103660e3c2c781b50992132c203802d040e0abc43b901b138652eca628f5ca977095c12d8fd2a037406c147828b1ff1406e2d085970b1e16747b7828d251121de0da81b110ed3e2601c838707320a042d081b3071e163c0da81b120363cdc80f8fc71f12097426484cb080e00b410382af1fb6270c14c8f7310ef140c0824039870e0e6414085a10366163c0da803920363cdc43b8fc704ba3e24a6184ca9f133f1c12e81b3036a419c25394c3200d21de1c38399050241fa01cc38707320a0483f838f070e0e64140803910ee0ab47c485a10366163c0da94c504b652ec4e1802d080e132c83384a7298f3f841458f74a98b3ccc7948f31051609644e154bb9f12096c1c383990502265283fc1b3036a41fa43bcf89070e0e6414080390b42163c26c84c909c213640d981b52976096c833904b094a101c9488fe920b600b48ca865900da181c10884311042113c43b54bb89b206cc0da94bb1e620964833904b2987101c4ca802ca97713640d981b5040a4a44016904b1351))) (q (q (ReplayFast.packedGroup 6 0x95c7e4845d1fa13c962d0859727f9229e0d981b5080e012401640998aca404c83f8119071e0e641568f25070e27f413d80890b4206cc0d7858f036a1314453809900594ff637084e88133026466e507f9e4a15940449013001216840d98597036a3d147998f29081213a49fe802d00923d0483f86e1099a3d5a9fec38f07320ab48098f3326133ca41458998a0ff3d04370845d1ead3c962d08597086e139421b80891e4a4f4a04cc0991f532ad457a80c115d13c960da81b10256213278cc6db055d296e12b8fc893fb02242d081b30b2e06d41028047005a10242728089036a06cc1028047005a10242d08597036204ac52d48a7881202248098f45206a04642518933025610247f28399071e0ab47bc828b13f9159604481b3036a229c82d84090aca0814023802c8acb15947f48f4b0112404c1cc8387071e09ec8ca825702560ab47be828b19891596453905b1e96404c7108f7d02161592710c399071e06d40d8810509c20aba453cf4b202616842cb81b5036210dc453810702163df452dc1050db6138a453c8a7086e02242d0859702561392490c1b3036a26544cb802c9177011c83f48a7836a06c420c8565109b1b6c08245659fd23d2c0449013073206cc1c3838f036a0ab47be828b1242247c016804704f6465412b8b00883310dc9e940c382aa33ca044d013109a00240618565011216842cb86e109c502262d081b3035e163c0da8f571e3241ec831803127fa116420080611176022412b8fd1040a4a44262847d208e301c52d8a5f016a00b40288fa92612496429f8151083102267ab8f1920f6418c9fe88bb00c2116401885a1036606bc2c781b5114e3f441029291098a11f48238c071b0a297c0168051042e3ea47108155011221bc20c48a780c2116401888a69177018422c8031036606d4251904725223f44453c8bb28451596061908b00121b842b247ef8e521c422b2c565109a404c2d083990b2e0e3c2c7859d0fde13144539257068608ec159856b11ce4dc478a93fd20ee41042cb859d0ad63d4484e84a316d22dc43a9868b16d93c7e820845f20ed229e42685970b4213a40d88565070e06bc1c7858f068603e42f883fd03f91fbe809884d0aca0e1c1cc81b503664a4413d87ef27fa3d442cb85a109d20d0c07c81b503664a4457482571f9d1fbe2cb85a108d213a447581b503661024103802d081e3be47888f1f0fde046412b8343264e4c1c07c8765162a1ee479245659e2a404c42693fd114e0024a648f3300be1594a5c94c301161f9445c92eb0dc23d82a5cc56529923ccc02f9013109a4ff40d981b5252252e4a5e8f61253b022c94e92ea8acb5324799884d1e96404c9fe81b3036a117c7a09291297252f42b28f60a9933fb4a5c94c9212952e6a5c88a6a99300c4809884d27fa159226fc4df1f91159602f856525d552e63708008a6231ca43d948a7909a030c809839903660e1c0da8f571e3241ec7f881152992428c4539047252209ec7e8825726222ba2453d4c92146017c08a80310946117c04587e70fca496445c841b0be6229ca5c54c980be045401881b3036a0a34975882f1066212c96f82c50116095c22f8fd12522411a426c0c3109a422aa62c65f09d9530e01880371e8153062d0859709d952f601a80311e6152e62708f849e1b410422a905e8187002478686e301853c26784846108c640ea784cf1108ba3c22786cf0d0187030c78a846320ed3c3606190131e1a3c5422d8f5120be425426b8fcf1f02095ca09884921593c360619013073206cc1c781b5252252e477c8f1f1e12114c78684d71dfa0acc085828f0a1a2baaa5dc0c1160152e60da81b3252252d62309040a80f425499f9040a68f016c7c040c3a0263c549a393fd1ea200c4a5a80c3297e16842cb858f0b3a3f34a10940700be016c8358fe5052e3de2a5bd03528163f22061c03127fa06cc0da929101862476a5f9034818700c4061905b0c9a2472061c031018552d678a9013268e3d4401881b3036a41dca5a8fcf25224104061c0c325cd52d6a10940700b642542708f808c231844363541ba26a1d229fec11b022a3d2a9a3cf1520260024371934727f9503e7988f4528170184a0553fd836606d47a8909520be00c408a8649280e01847e7808b25224b7c82088c526c14d1e00486e320263c540d981b51ea2425432494071f9e4a448209361118a4b7c9a384d71f014f4e2d0859709c54cee03688b4a62313840a1525f89aa40d24acc03112b1002ea0780310015419e34892a0a097101c204847e9feb04ac0824fd38c763c027c4c33b0ed93d763118625200e01547e34f01897210c24f8c7350f6527961b483fc91b71ee475148c98c121b1a426c6ed0011030e43a87ed00150026004901280bb04642518b0880130024848403980ba021a004c039070e0e6414080090b3a163c02480450a8e168426580471ea2096c06184a71b1e3e940d78bc1070e0e540aa8d6304ef069418b40c380924102004c0091e29028e051810b018500267a88009007200bc08a884d1192236c13b89e509b23e124f2c0610c3e116c32693fc84ef018408a802f04ee279482380551fa20844a0d882693cb045422a884684ef187c22d864d04ee4d1a46dc02f09aa418c46d87e709b24cec7bc48db8c3e16840d985970b1e16740da925924f608447e69291206a) (ReplayFast.packedGroup 6 0xc4e13b864f016e0c4c835832f0beb00bc957432f86263bdc02f80b1212206a40d781b527a612f4a0980df025209e47c68fd5006a0a4404543138c9e017c14685f525d509de05b90911fca502ca638fc4828718849a940b78012050c03c8fed0012050c03c8277016e333c197807700b201743278831298600c40198f371e8a3cbc7998f611e564cec94f86211e7a0c4c7b248318c9e002402c805d01161f9445c9363212a0a34957900a865f002402c805d202e3d5c7f890a300624a7213bd0910d2200240a1807700f202dc02c805d0dc60cbc13b8009016e007c010805d010642440d794b10c3618ec31e86b708fa333c4908baf1996030468e432fa1221b8c331832f20c63d147f28fb720b641cc018846325f220c2197cf3300623da44fe8ff11f7e0cbc8544f6988b6022c3f292df22ee231433e8f691f663eec32b8fc29ed3154c84e4f339eae3cbc7998f6908b60cba13bd0910dc600240a1807700f202dc02c805d20de3f6c0188f571e5e3ccc22d864d253e09dc79e4fdb80ba002402c80b7028601e403b90910dc641bc7ed89fd26063fc2837d0631e8a3f947db905b0062118c04587e525be22e446288310cfa41cc3c1870520dd3f6e326845b00ba4aba7c2c4971dfb188c20d4ccfa0be27f622d908a828702dc0a194c08ca73bf48059017203e19249574143816e4e5c3719090816f0024041909100f6194c0a180b68ca700240408ccf071e01ec1cc82ad00b2004484884d51e4a194c7f88fc51fb63ccc4fe8fe09e4b119c7e9465380120164329901f21463f547b0904f13fb1184a104653a97a4a8c004805900ba194c41992df01163e1414c8cc5299227f42308f24a993405c23090068ca7194c975822d05323dca7fccff11ff24cfc7f053d988ce53327c2cf8508c23dd2667c00900f6017404194c9202e4f648078ccf08c6533a9eccf37001201ec7b980811fb6016484894d127b2135480f54d1889e118480394cd89724a0aa64c00900f6020402e8083299203cc80d94cd299f01ec22184d502862bcaa66d01b08c61354a65cfe905163df2a64c38f001201ec1cc8081055a01740418aeb0a1a050aa63c04d298d4cd602a940c8abf157c99a54c78c7a09e410f540f835e06d4004940f256952e609980930011508e23c809ea82712f495a540f8d7a035aa06c27528e9500e43a87ed011d4dde3209402a6d72c0c0608b30a66301049f2887526131f748ba5277809e12ec95a51cd87320e1c0d781b501b20374026827ca0ff04dc9d8507b836606d410380810059411e317804124ee45d27fac5a1035e163c0da80dd01ae013c2614fd180be022a349c45d0d253e96a0182211f370c3c2a44f8188c6193ca044f098bba075a43bcf0910ee40ea7a5cd151e8335243e28d449e633ca45ac8b850f8a2e22794cf2916be1f3c5c64f298f8e1f0c5ad4f01a01e420c9758fe89dfb405c22d900a868702041a14ef990ce0fd252dd2151595245648a8a5b021204347884a5b9df204447a549159dfa3ca408b8f7c922306bc3f4c1b103f902de52d805d15f2002402c8387035e0e3c0d881fd07e20ff41b8836b0342069457d8aed1e2a3d440d78ab5122a244401880870fce1fa442580b715ea1ae43e48afc816f030405b82c70a7e053c7cd4ccf8b42165c2744a5b8b1e165c2f84921a81e3d5a453c45923992126146933125d510f61a4832719b1017602e8f5084ef00cc0d08f2a8113196421e405d80ba404c08a8f1480bb404c004806f1ea2042c7c04045a082422c229905e80130024044805d008a063e31d804908e63c02022c05d0112404c1cc8387071e0114102820704f6265413b8257031e4ddc26c82ae831f081c799838f031e4c2213bc1af12a6081479880c10176269c2818912808b0e1c1cc80891092011c13d9013114e01147d2859d0b1e01142a3804704ee095c7a84277870e06bc1ca8ccf174e055413b8cc6914f011c7e74849836606d4016805d0112212409f891690930174044810709bd15960d283fc89bf141c04f40998c9a4d8202ec09926d624842d0858f0112026410388a7098a404c1cc81b3070e06bc0da856500ba3d2c83d93d308120d0c0168287008e09ec8ca9413174e333441280bd281901760448099040e16840d98597036a01740238a5a80bb404c0448099124215942d0858f040e229c2628399070e0e3c13d93d306860a1c1598f510232137c07c805c89bf411c7e484df1092504a52dc02d11771024271456584a222ec52d8207114e27f42b2845d1e4b3d5c12b8fd08acb081c45389fd036606d420c8565081200b40178f510232095c2518fd126de45ca490c5a10112026400485970c62198494b892109c5296e7a58257232927f652d8f4092430e3c1ca936708de1a343fac36903121d941a6409981120e641c781b5036202643fa82af1fe91fd604c81b50362213404c812b011115962d085970b1e16747a282571f9902661c3839913fa09ec2b280892026002483f809920361b8405a825701e6504c41392810fea4b9ca6347f580922482079cf8505163fc205acfc505163db204cc565202641fc08c838f07320ab41c389fd04f600242d081af0b2e02644e0895b04ae02d47e28f6d00ca13a407987f510661b847e293411fa102662b2901320fe0e3c1cc82ad070e27f413d80890012229c04c8f25198a)) (q (ReplayFast.packedGroup 6 0x32c05a8409035241ec027804d2076401c2fa810f09ae3dd20d4c0b70002032c05a81a9212206cc0da8223252209e48ca9083201e3fa4312831484473f84189805f200e3dd40878223011509e631d88aa8447401c80d8770835342440a180b1035206bc0da801100b2020403d80df256a209c13c81071e4a3f240458ef51fc20a447ba40b58196000405b9091035e06d420782ab0446004402c807b104e12f426a941301be041c12882790116411c7e380b50ee1209e80788271fd1088e15580cb0002088c197c4d51fd2017c19784d509c2209e7be810f25f222a2111c2ab0c46103c0658001016e404c189901b0446016c3b8810f01151dc63f292df117223149b18ff884473dbc111831580be22d2189c08301c638841118107025219247f4805f10ed0aae0658001016e0c543b882ab07320e3c80784d706250aae3b88107081241ec0269091035e043c15588c1118a496493d92df175e023406e934704a2135c15491948ee3138426a900f0ca7043c7be4315816e0004204907b0096032c9fa83151f464cfc26a8fac862b0004204907b016e01349fa8207081e023c3f3925906290cbe26a900e86270acc1a142aba67e088e2d085970b1e16744e192888197000405b82230196013c1558313065e13849fa94068beb3f2431293f7209d0cbe0278313009a012c20490910bea3f247ce8f750c4a016c04587e725be49ec46282130cf20c04325864920a6415c197904e8beb013c189804d0096005ca0189fd27ea49ec311841d0a5e42449b0867d0c961dd418a8f951f62084c17787211f5e18e43b843158cfa1dd49b0864b267e49ec311841d0a5e19b420490910c5617d410982ef21220e1c2c79099280e0c5484e45f59faa3f647eb832f8d221c1431c92a0862b1a44a0d4313a12206bc083811b0222401c7b984e1203e19249b088c124b249ec490883101b90aae065801100020aac083811b022238847b942ab811e02dc065804d0096013c00b822300024b7c46282ab0626017c7c04313a5be23143f39259081242447f08ff91f2e1a44332862b26c23ff4325863920021c1430d42ab9f923f1413bc6230c9e19e2065c2230002102405b9091036606d483d80cb092e130418982770556022c3f387e524b222e449091731f923f8410288a9005a01ec32942ab836606d402c805f005a08147e24277816e088c06583130002102483d82ab0116016c13b4313a12206bc0da81070236035c4189253124109de13b808a8557424426084970fce4b7c92c88c522e645947f04277836606d402c805f005a3dbc092891281970004204907b044602dc0d781b501be4ad4128810701960aa441392df0116017c02d81251edd032e95a8107212206d40d780df04f20944204907b1f8e3f1402f864f1092022c7ea87e525be22e446288a926c2032a111c0b7212206bc0da802f006e00d400184c10555032e27086528007531c7e44001816e020c848800304ee032c000802f006e00d4019832f0c9a17d4277811b06261304a5b8f9d0c7a09e41118315061e414c81292ed27050c4e0d781b501be09e41898fc88beb42440d781b502860aae06f82791f9d032e84881af036a032c155891d020e0364a0980d7175e094413c88750bea465248ec2ab019652fc48e4baf892e3bf40a1491da12206bc0da905b097a504c09480df1ef2094413c805b1f96022c41182a88557032c08d891d0fce022c02c806100b60aac0928f78923b046c84885a1035e165c2c7859d036a496493d8baf123a45cc24b80df04a209e415494bf1f992ebe277808321220c4e240931681974244008804f009a032c1898497019a2ebc92c8efd206a050c7e4811b2815032e02680110b42165c2c7859d04a2032c5d7927b05523f34a5f810f02363db426c9194975f0aac3f388790116043c08d93451ef2136482d42ab836a06c4030805f00b63f947bc82ab02090c4e0d780dd020e0c4a4fec7e7011d0c4ea5f905e84ef42440d781b52016018432682770626022c3f392df24b249ec46288311242037c7ae86789243125c25e84c1201e45cc8034831a122094413c82a91f8d0c4e0d781b5062509de0309091035e06d40838277005e00dc06c84c1200d09de0839091035e06d413b80d92826035c24b84c1201e094413c900722e63f1c43a85f58fba0aa213bc1070c9a06bc0268fc70bea013c8038f5d0c9a4bda001c0b72122000c08382772016407c03088310b42165ca0984e290633d749a945f581ba09444184277820e42440d7811b04ee018432685f5210612f4a0980dd005e01341288fd510634fcc15445f58c9a42440d785f502864ad406e802f009e01341288fc90c4a4ee22fac64d00c24bb499f4277a12206bc835905b097a504c93b80dd005e013481a82511f964cfc94282a8800702dc13b82070bea000ca5f906b0c9220c49fa933e906342440d981b5206a101c027802d065e0164a0447f384f246520a1c4bd098240ea001c207212206cc0da8001005e000c01b8035006620c419787f30ca601e40168407296e3e7413c83150286414a197c5a1035e165c2c7859d036a3f341979034906306bc0da904f065e3f52329c1af036a3dd41978f6c8beb02dc84881af036a194c189c02f106109de05b9091035e06d413b864f0626402c2fa92af106300dc01a90071f8e0cbe260827901bd) (q (ReplayFast.packedGroup 6 0x66423f504780fa08e281dc745063540d61658f6f200140ae1ac8d04a04b060446c501f883e131a80dc0fb0059405e05886c4a0270e4c1c283991fd1403e17387108abf157c315500b86320c6c028821ea00f124434b5001848a0efc92382b3278609f410380a500f2473410b93ad24521834172802c9ffb0a6c19681d09ff3172c0e64ff5858233427f8c59909c53fb61578fdb056516862c785a11fea13227f4d23d27360e7a7f2c2bf058235627f0c04d27753f5e1e88fd6847701e411d4fdb80f24a5a7ecc68b0df93f5e1e78dca9fab101c20484789fa703b40eb4fcf82ea074260dcc1b08723ae27e6c8cd104922ee20588ba86170efc1854fcb9a5a10e45da4fc9a4420fd27e3c04f08693f1615f8ce48e171c2c30d4fc380e649fa7dfc41f0985152e20f854a861709f4185839e9f771a7c7be4fb78bb6075a7d9c2490d2d3ec63e58eee9f5f01349d24fad82ea176c0ea4fa382da152a7cec0b126ad3e5e2dc949c9f2b08cc1a547198e3221ca7c6c20d04c53e063af87630c353df605f82649ef31b4c36b861a9eeb141c37e4f738bc613a27b7c3bf05960864122827c9edb141c37a4f69887e15b27b2c6d50db2186a7b0c3dd22793d76228931490631784418482787ca209a2bbc64f10550ad62bb82b49eaf115c96044cd88ba13327aac5d3245918b632492f08273188409c40f38c5a03ca7a8c06127c53d1629594929e7b148ca454039806600e2423c10b108d3cde2e4949e9e670b4ca2147a180be4fe2381c7a10e05333e1d88cce938717844e14f2f8bc2150a3b8c3c30ee11b161da86c48c4b16f431242ab80ea0aaa795c04127c918ae01f862a9e4b0ecca374f1f8c6e08822a9c06b0aa53c0634786d091b3179c46c42918c7e0a4277bc055274d3bd62e6949691d702044754e2180aa4b1a667c5b729652ebe2db8541296527f63af87632961270e24584ff09d124861d282c107e924762d9949c887316dc21c48d987da040c0ee48a98e7a152243bcf551ea2168a43ac191270115662ac81d49063142c417c4e90b1617c2413c2cd246e0ff23f9c73d28ad1f9e0c083eb06911dc639b87b08d8b16e40df46538d7a0a02312c48b09fe13222facbf7017a39a22f9c50b0be1150e2de84ff0be1106620c84e889fb1b143da44eb82ce073225ec50126ad10e605e81be88334af403d84e286470f3c15d824107ea0dfc191829a865f011ca064125824a4b92189c05f26c50aae236907e8523014c2a142798cd64a5a116d3670bc611bc31a856f26fe170c29184ea831f170c24593128273192c3bc867a81e70c0410940b5a6aa08b202cc4fd0e9d000e03b8192800300040018f14808b417c820845120ed000ea5c90910272503c04a90130006002402e838f00e60e6403782ad15d6016403a909101e62bcc022818f016a115c82f40598006002484886e100ea0162111c62f2661000e84881390005050e0cc856a827300440218008819701bc27240b5a996403a047c0410c5e45d202cc5a10b2e01bc2764003835e06d406b86bd01b100068488001011e01640018f0d016a2362001c001212216842cb8003001201ec370813909d102de03d8e2080071024047907b000601ec05b400380b2113c84893170006135478f40038b42165c2749091011e000a02cd09100021bb42d0859700b2032c27140598286023c204907b00b202dc204808f20f6088c02f805b1edd088e204808f20f6404c0da81b300b200b410281430002424498c86e1044501660a1800121224c64204808f20f6404c02c807b0dc2531c111c223052209e481d8f01006e4be2148c1af036a3f548278035208e022c12887e701be49649f34279835e06d413c825101be125c14892eb26d220ba148cfc51fc200d498293e484f321247e290471fc1050e84880010b42165c004814300f64ff20a1d0130286002402e8059212200047a2803101161f9445c939700f23f9497586e120d5088e08d8652835300849554143800242443708419027342443768000816b11c47e9408fa02600440008399071e02d433080cb011e0acc11c408fa122023c065813900220024026802f0b4206bc2cb812509c612f406e825120be018404687e70fca49ec8bb84390be619448ba8fd482730044004804f1e19032e84886e1000102d67f680110012013c0478f0d212200043708225005e004405a80cb1ef220d47c640cb80be043c04587e5117245dc97592a920d502d61cc838f055e00240da81b127a604a4082408f802200240009091011e1bb405a40b7824a388205ac05f0096013c01790911e3e02d47d1811b01161f9445c92eb0dc23eb205ac04f1e3e017c848932b0fca22e497586e12129023e00090910dda023c08d9076811f00040088009009a02d47f6804f011e02dc8208fcf205618bc9e840b78b3a163c0088009009e012c2a39091073206bc1c786e1264e0d0c159937115ee2ad40aa836115d9023e05a8011001201340258f95009e3e74317802f000242442d081af0b2e023c3f3925924f64f948ba849704a21b8406e812509d102d60088009009e000484886ed1e3d000684880b70002113c98b94b52115000e09c94128003422c05b9091035e06d400080cb016a00bc01b80350286000c06f82790fe502d60658001016e02d40d4832f081210dc83d804f24be40ea0d4c0b70002) (ReplayFast.packedGroup 6 0x1904329821f00260044082804d1dee0834a66871328864264a6854d38b3616342a354d1a1f6334405d8bb4a887510c34c8e0517b2356484a80bb101e20ec13150579cbe415c7308c81299f20241ef921f1fa542a61eb8d4719a22ed46208d350f3a0ed448e82411ffb3ff44045099a15203b465d909918aa0ed440780bb048220ec12f5409a812351a87bc0bb21ed510e7028d59212a204c47b8f25288637b2a66cce5057a3342a65c52b0ad1532634c946ca98b19ac3c954c38eae530628f85598bb61562a59d4b303f952fe90b8120a97b4af400892b6a9734c9c27654b781c6047aa5ac8cd118552ce0ca93f8a8c7141ca2b4185830a518a186c393061a09f27e2cfc51a29194e329917ea93f0f941fe543fa87e0ff2329c36b077e194c1f282c907f9194e0f28652a9270efc3a086c10f61194e1688c410ca60efc1fe83e31a09194e329810707b233946a48fd30bba207448089ad135e0efc35d9381262a0ff4a3687b128fe35141c687310e82161c2c5875504fa0a043dd82170d924adca4954978d761bda0ddc0bd0375524e37b8697298a186a13cc56d00e609e28a2c3b50871194e32992e5228a0f9468a546f8d163dd2329c65322fd127624e8532a44f0ed4913545d8d161e6aa2bc44109cd510e28084c6a8431a043cc541b8a021beaa09c5290eba1cb48075403a8be401c30d4fcb8a02122ca014653a28a0f9ca0983cd071a351c1df8ce5188235247e98817101607bc5da83b50d8a3f2c0588652a8270fe48a2410382060ada72cce5d0ea63962a07c59d0b2e15a2a04d4091a91502e1718348a8131ef46a25145a5ca34541b59144a80f23dc3d65145a5ca451468a53f9a0364e528a2d3f9077e0ff2862d0c521ee045c8a250d38b0e162c27650bba18a42ec08690d2a287167c276513f81564af41405137a28644dc193913ea80710fc9fec5e309c53fc62f18ff0a7f30b448bf53f78cd601e411c53f380de027c0098104a7cf1b1490b811ca7cb06641a6517fa5ca34520bfc5e720360774274817f22fd4f8e74c93558f7a3a529a3c04304f54cc63a887baa65701dc055531981c64c5e36d82b2a5f301cc9ce52f780e64a5a19bd455066d4b961f88540a5ab0b2c122926b87da49aa93bc0d50b964d5a7bed1ef0ad115062a092d51dea1cdc7a547e99076206a3f3cc551fa635622a0c5411fea15043f38d4907aa1fa41a9836f2632219c4058f7d0f8a4bda815c439293a364a7bed00125a924461208f7c8fd324449728bb525aa35242a0891120020f543f48867263240ac1e187370f66162c2c387710d66309c4d7820b07160e4c17394a71eca1a043c9866b0cd20abc37884e2a4d71b6c93552298dde1e6a800c3c326293e3627992769b13364c6ce8d891edf02f49634911a5aa0f0c98a8d490a820f5448882e31e96309e1e187370ee21acc8054911976a1fa443393192056339498b8cd08fd3202c3f393531f191f9e1d383a5178915062a082b925aa0f0c3d181070d7613f43d88fc50e621d044d789ad1eca4be48004541a5aa4e042a08d490fce0f541a987c5268d1f9e96a83c309f9150696a81070fd2352496a89110a820b8c35d83c30f46309c7b781b103021f9c1f5834d040e0e7c33582492832008403c94a503ba161c3db4c279a924b54488854105c60f0c3d18107266248d22a0c14d07860f5481587c527c6309c1d385410371244696a87a327ca244496a83c327ca0b8c18d87410e621e8c083932aa06b49c47e94f6f87aa2ed46728c411a5a0e9c9aa8fd28fd31fa412283c30f461aec1658f6f04fa4f0c102821703fa0fb491482e7061a48d481a80d9004e3d929f2d2d5078635241ea902b0f8a13f49a3cc271d8e0e9c9a353e38f8a13f461380bd1d8d4f4e2f188eaa7a31cf40b6831ca773198c3b953a78ea21b243dd53a58f8a3bb29cdc68b09014e5e39b8ef4a62f02ec1e1886b0ee24c5498b869920bd4e0635d8770a6ff110423d444b8dbe00b4837844aa6e309348034ff19fe215a29b4c6bb28d94d8e21f847a8aff487c0768ffd0afe075a488c10712214d569388438a6873fb433582ae9f1b202c9a183a7087220e41e193171b261d0c05d8f8ca6a705340b681bd037216cc05d8d9ca68f150421c53438b92171498b4f8d8f6e0c7434c8f8ca67702f490c53318e621d04995c1fd036206043f383eb073e0d343358249035208e298cc3f512420e9c5e25317874e306c21c891d1b254c5635c87b4a60b0e9c21c53038336236297cc3ed03f93e7635e85010b863e7297bcc2708723b1a976cce501da3102972c107253d4b6e21f84e6a58f13cc20884aca5831b6c28086fca557179c36d92aaa56b16242cc84caa557040c98e52a38306236294fd02503f94a762c3945c922324449155289869e0d0c43d52858f4e09241cf4ffd835a487c4208ffd10b149de20888630959497e2f1931c9fa717747e952539b5e3e5c61552378f524b62916c68b0f2d05e60bf8178a2cb10fc2838480a27b01bc04f4ff981aa3fe2854cb9f01da2f62851c72d0635427639d86870f351f863f0881aa13331547cb8b9ea12b35647cb8bd8a0af415c6b7501b81fe406a841c52325b541ee08381fca0e70f740eb506f82024d0a835c29b06f60cda831c0ed07ba3eda82fd48f20b720ec40750579f2e2fc2815d02b1a89414e10b92b6a09f))))) (q (q (q (ReplayFast.packedGroup 6 0x9fa80fc511203d53ee3778798a9f31c4c3ca54f78312178c97442298d7a08a2a43c155290d53d6319874ca8371b6ca0d54f38cc23f6aa78c7390f3553be1d685b302aa06f27d6c3d91f5951563e08e36a75701549d5433582ea176c19a945503a9527e166949ea9db38dc3e08e18a9d702f481a4307a49e0c1aa74c7390c3540d62dc83b5206a1b12a73c28104fa539602693caa9c7009400b80d8a9c3013402583169cb3538472c8e60a9c3538477787571dc953863aa875b1dc1537e1d28264a9bb453c892810921c9416e0e1905aa9b7009c00c80d6a9b317741f081d4a9af0f0c3a185c50f6d515e07194569e130f8478454d586d60ff2a66c50726fd3cae2278f2aa98b48cc49054b990123e5aa59d4b9056d4c7636d931ca2ff0f3c1fa4213842645fa9d2c6370c660c72109c213059a4e92a54c43f1efb178c7be53a5a2fe0dac9d2547981c60ac2a30d4790561511e20f9264a83f1a04a624a4394861f0454d540b849651daa04c209040e0aba118d06f04614eee2489312a76b1d6c3dd53a5a2fe084c9cdc3b7293d08c615894a9046200b29aac2b3055a199c94b528f878651a2862c5c3251d3ec67d89354a17742ec86281090222444a9aacef1274a3a5a7d8cfb10f824d52109c21306d645fa9a9c52b0b454b961128348a5a318f418c526989d2139c2489446a0b71504a0f83168a830c5c320831a8427084c2a082131a293ec67d88e988b03221c44984ab0b0214ca815c48b0a0213a436994089fcb306c7e9457f9fca15fc6ed4d899b5a1f046d7421383de084a60dc81d06fd281618c863d2015277e34585110de9194e1328837107a160c43184ae8427084c5da457f857e0af46be4213940a194c2bf83c3042621ac3d887b30d3217244ef940a940b4b44329c57f0786084c43587b1262a1a64502865313bf0ec405d82bd0482306c3f3d05b04c9194e50282130afe0f0c3d985a50b16161c3d886b30d4e1a6498a886b0ca636bc1ef89df102e07943f349df8ca6364c4ed89df1016221c0dd8d89029a0c6c28382e70c363de422084e2940b15fc1e1931510d6194c6ac80bb18362024407921f1076079470382130afe0f0c3d987b10d32194c6ac8a051402162c2c386b318d217741f081d701c640ac18c820d299a098a815c38b05ce0ff47bc86f109d115fe2bf902b29ad494e112834aa05715fc615857f17b20f7c1db8c290f3a194c5e283b304820af410981e5173e06b47e9881710721f647dd82d918260c64106850104be098405886991dee131a2bfd2e50afd3ff634c82298a024ed2113c229044e5182523d3570986013c962457f8356084c329857f1d2e376c6be879d07663e5c05d82bd04822024407883b04be083418e816902ba3ff418c83811486291c08394b29ffb0b64171885907ae39122bfc3b719ca3ff40f282130ca64e6c81583b1057a090492982d905c615fa929c0bb0762194c18c831b041a42549a9502b8ca636b46d587bd1b5d3ff667283b70426194c0f294cd1ffa4e6c10582d907160e4c17382e307fa40ac1d882410aff49a47789253197a15fc4045269876206ac3cf885910123e5c6a3502ba73636b44ef92691b5e1f9c1da881710161e6c815868729a93ff618c831b02d24eec3cd42139ffa084ca6bc54117fd502e32985411af94b462a08dda84274b4439b8ffd2816535c12082bd01760ec43a087310e860f0c0d5865305de041c2a08a4714863a64742879f07be2474404880f0426216441d80e301da0b64132825f191e1a6410685e71ef20c5c98e80dd0bce1cdc74a83c3032a07741c683eb1c8a1d5492d8a43148e162c2768697226219a4a5254d78ca635f46d794438f8a36aaa05cddb1c0e1f1470152d19ffa4b42170d2bd00224b12109c3df0f3e090415e8809101e202c3f1884110b21fec41d8867053e0a6c101811d04ca097c36686cb00be18a401a8213104222e411782e1064629143e952d18ca6150474b8ddb1afa0ecc7cb82bd048202ec407883b04ca1a6474c87131afa376c15e824125a239ec5218a47020e1ef474a873b0e5a3de4280940785ae1bea9fbc5c309854b461d98f2525a23eea976c5e7263942a6334876c9ffb07947fe90a925da1d0c1db8bb5262a4e6c60d8809243e31047e98d488aff487c2bf8fd31cc1306e1d8891d18354bb685487431bea2f6448e8809243e31a470383e125da3c22854c65319a11f563ea808ca13315fc4045095a0b6097a81ac813280d3ff60f29099076e3ff417183e3062e40d40ca82e328164fdc1a650358ca61c4c8548ffd07c642549cd8d4719a22ed46a48c41206a3e5a9cdc3dd07be32f284ac6531c0a2f646ac8e0718d242542dc83b507c217744048813243e23dc0ea8f250f5a05cc6f686992816140424584c90686239289bc5072735415e31c86330de93ff632994cd25da510c82b83d71a8e33445da8c410f3a0ecc1208ffd1f2d42a60f281070ca642641db913721520b8c18b816901ae006c0ca940b273a0d32a04c50109d21b5c30d94b10c7e130a854d2ed0ca65334a21905721525022a6ac6ef0d021ba49ef861aa1531cf432990a8a887372c70383db288553461208810a26f041c3299099299a0edc1c583cd07c60c5c0b492c501ae006c93f92ed2886194c1f1905707f2065489b54439c0a381c634909524e23c2284cc1e5020e) (ReplayFast.packedGroup 6 0x55a2079c3d91f9d00f601e80f290c303f4a0546dd8dba4dc2422c39900021a641c382808647211419143db87b6218232bc06d0cad2ebe1d88baeac270f6c6e453218bc64c828cec3d507a20f3c6e85147ab9a567c662d0df08ba43aa14cc2992282455414691468533331414c919cac230ec40df487b831221eab07c5d50bae311ab06c3810699582e2788e74abbb0ec4aee53d186de4f42172cccf1ad905760ae82e4ac1316b42d48bb0ac0f17542eb85d3196d581631f8434ac0717542eb8ae6ac0323ac273507381da41caaffcdb5228a2f2a85fd0bb021e042c08990beabfb0fbc1cf55fb8b2a167c27455f98bc615a285cc11b023242e281dc591207557de00d801101ad57d6336861aabe7013c21855cfab9e46ea7e3cf73089913062608fc6abe349b42b355ef8b52169c69551b9ab02573c08d90c8a36b46d422a91b8a807186c1249402ab9f56048a750d7ab9a434686f95cf21d5433e86b90cf08a64342af6c5ff089957ae15e8d82abd30afc1608d5eaa570faca9555e780be235aaf2c023002a036aae8c2052ba1414e1df827d20a60a02af1c5cd0f6d57862ca859f09c5577e2d585ad159957761da8d80a9c313d427b8c06a883036410b944129c1576e2d685a91585576623091d4a9af1aeca6b55d78b5a22f2499c93309e224b2aeac9a313360afc48b55d3874e06faae6d5cd23b211548f355d1841209f2ae7c45321c5573622d846123a5572e2d485a71ced572673887c31ce956362d485a71bd12b4661d958d15a1571e31e86c6ab8b2dc42788b6485cb14ac17255c3ab862efc15f8bbcab870b0415e8bd0ab2316a42d38b66a24f096412b9126ab075644ac18af2ab834a0c21687d70c7e0c72ad9d5b316c156fe2d585a71d1156f63aa875b1d1d56ee6028e81017a2d7aadccb1516520aec5af50d98b5a16a42d38c0ea17b42f4866811921b10c361df830cab17161cac555b78b92130a308c6030c2108f611e8566ab6b1e1446e4b93817a2e4aad9c4f116d956c621880170c3556be066802ca84b181c30a86c6a77f18f4a1242e585ca4efa464c5ff119156b62d585ad0b52305aad5c5ab0b522dbaad4c01300220412ad3c4f51cd156962d585ad0b4e3072ad1ce7d1afe333c60055a19016333aacfd1e323ea116c8725321a642138aacec63b08593f1e31d8fc6ab3730ec6218359187156661d383a507522f22acbc075008e027aacac81503a9564e05f80bb1735406e023913c82d305a40ae901aab2313dc2788af4ab1f05740b4906e8abb157426d558d858230ca8d4c0bd177d2ba657491a89d4313dc7505581821e044c87251a999b656046644cc5851e0a2c8d44ae9998a2ba214cc299238549de35e850124ed562e2c584e2ab132b4461d82bf1869561e8e0911504ba4632ac2c4f709ea378aac1c4f51a39560615e8af0a077166427645418a8240ea575c70506352ba65748aea998b0b0415f8cc4aaff174c2aa4ae985762ba2abed4ef2af749c47d654e9803a00440b854658e5653a23a5c6170c0a1d2a42dc5c510b50a762ee921f11f221040ea87bb053a05cca32557987aa0f4c65e547383560554a3994eeaaef171489c87b2aaeb08cc36f82b0aae71c84a9f557185b6551aa9cc6410e8d38b671695391c6938b638f8e2c9e7b171c79e41a9aa7606a430d4003a462000aab7cd0519ee0d5468a4e5f9cbe38d29e5d3cb044218f43d8523180460074082470ba4621c2c2d141a98352009c082556d89c2136423c556b85da0e7aab4c6c10e661ec28adc2fd05f6456aab3c36507f91c3638682ecaacb0b6c19ac3d90669558e2e2925aa8670eb42d99432aac306ac0d68b9eaabf17142a2555d8c721d32a84c73d27c10bce0d5950905e607027fcc3c51ff1556e0ca81ccaab30f941649536a76b0f6c9da4fd387be3f4aaabc5e525d138b638e8e2caaab0ef44f2c3e313c9554e16d953eaaa30ef44f8554f8a52168aaa6c75d0a52159aaa5c75d0ec2517a8c0c669230155261ec83e11cc1551e12083ab0fb155161d787ac85ef067c0e6426190721f6417b82608ca70b6c3295253902e206c3ec884305b2494c14d55439f5a34f2988c3c7262155061e3839eaa7f0eb4a9194eeaa7b49c4831553b804a007c08252e586f60b64972829aaa731c8476b543987ae50e2a43c3d705b62042927c3ad29de493ca43470f8e1e14ac176553786e20ff2a9ac6bb29ce1ec265dc7c119754d762c3935ca3e347c43cc55338046005406c53b58bb24ed2a98c6990e261eb2a97c43f090154b637f84d90ded397e1aa8e5e89fb0f1c27e552b83024e52a94d4b50d49549e3b28798aa4b290c54a54eda9da38d24f8c5c513e1548e0aa8306aa43010c06c551f8d72506aa8ec6b90f5d546e1e783d51cc13cde203840b29b63cda35fc5c90d7d54662ed8ee4aa2f1cd43ca5515841a0c22a89c7050ed9544634c947e8d7f1afc39987aeaa1f197c30d53598b921ae425e4a478b921ae42458a4690b71cd43d742f385f60bcc42d825ea603012c9ac9300aa130eaca8454a18e0a52843b642f585ea097a910d2211f5954361aa8e60aa170f3c49054739012203442c884f28e5094e1298858aa132024407885910760bc61bd82f104bd541e129837e867f0cfc1565505848a48eca81c27d009a3c7aa80c2eb29ff1cac95952898eca062494454fd8c6e)) (q (ReplayFast.packedGroup 6 0x5014a69874488ef129c43b443d8c6e01943d387a50f460814156cd29134a349c30d87bd0d023492048c6ed1e2e10dc2cf859508ee509c3738071203613b2038c39b07120ab2032c44f00ca01c404892832c6d02460388065089e0244a00963682db167c2c684c5298e130a048c43d012201440b68f1e887b024431b844f11521a3432d843d298e3f8413988ab27e21bea455c07100ca58da21ec59f0b1a10f477b84c50dda132a454c07100ca22a49d59636915316342cd88a8887b0e6c2cf83890b1a1af426486f305010246048807100ca58e4832409180e2019478b845b20c101c6032804700e23c7c9d580912c664192156c13702820a02048c06500e24eac0238f1f0122114c8474091ac664122038c09100de1654032859f00e213920eec673250501c6048806f0b2a008403287a70b3e1e9410282ad00e2419431b843d0c3501c6048807100ca3ee40398fe700de3dec049859f0b2a0e441cb88ab03ba0d4c193834915de30e40768cd90db613b2156c09105de0e4403880730f460e5c15688ab06a60d247f78fbd064e45c468487bd1a1522ae032844f0b1a166cb19902d280220a47cd42ad812201bc03282ad0dd616548a142ad812201bc2ca807100e601942cf88ab055a10f632d84ec855b0e441cd82ad1f0e40647f9828b034a3f047f98391072e10f481748ab812200843d387a5040a186c31b908e8123011c227809f027e113c023809f00ca0e6c1c488ab208a4184228907880cb113c0488f172b2e14340324f3387360e2410d82210c7a0a02032c44f00ca024478b8f332c6a113c0488f172b2e0e6c1c488aa9e67565cb25839b07124124455cef71e664a0a33bd64b040a190c9fa8ff311563bda339c59f0b1a4cd495384c8812319ccb2580652092165420482050b1a1e9c2cf839d0c86460485593f51fe6113ca0092832756024433b90a681230bbc18880908cef0bbc2cd871326720c3c048c091205d19ce032844f08c619cc33b90450efa165420482050b1a1e9c2cf839d0c863fae8c0909e9eff1dd43c08779204e422482a4677886e08148228ef70c8619ec941825127ea191c33284971fd6425c33d86470cee017c94184971dee094446088bf119622e43d092f5086e4f6484093351efd4f669ec963c9fd73fac7fd868f2a5258ea339c065081210dc22787a70b3e0e742ca858d040a187430f867327ea46047f5904507220e5c9d5940128d20c4439e834b205a427c1948d0680cb5944b26845d08c2113c0328f169f073c84781839b07220abcb238f0480cb08143d287a70812186c33293f5008e565c10f8251020e41e484b812f02823e0c80a8fef00ca2122b28d64d08c2103c22796352ca201d478b5651aca2011c78b56518bfe113426b863d1e2e593e204839b0b3e0e241029597055605040578281005a057410d564da11e592e10286372a1d591e1468cd89f23135c7c84fb58cf22304462925925be57d48048f9f1f6a046c01c55f5806e4e4a9fac7a70f4a1024afa4719a04e4124804905502361e149fa867c8d43232c38c86a0a1531e94854541d88a618aa844c7a50f46591a842c643080e0814808862121354176838877920e94046a0e87a70b3e0e742ca858d20ba421c8c090890ef219da7bfd01126824bac842905d09c23dfaa34c61f0c4242c484393d920e114be31187a50f460c44320874d2a7214bc3ba841d249251a2474c67911d23f42b24c7e525be45dc46286590cfa15443ba876eac8f0c44a9c48ab84a219ec321805f2032199485296471eb622ac83e811b1091591e33d8665214a094402f9019022a2122a87c7a70f4a1024a874903809a09cc0938902ac8b1e9c2cf839d0b2a163482c90372c8710248c048dd8c3e2372b20c03100663cb2b1fc4a7083502463bf8090ac7b135c7c54feb9fd63f8c7f393d91fed58ee30f8676ac73423c22d8f16ac6f3c5c8308455208958d6822845d20f158ce8308453208920ae3c0902c8cf71e9c3d28205080e190c30d42778cf63f7c13b90268cf710243d3859f0f4a0e742ca858d040a20ac8c0861b0c8e199433d905120b21e0494d467b8c464cfc33d878121694ae6857933f209920ae31e86411056193c95c8ffe905720ac9c190b0ac6319343278fe6a44b188c3109054811f4894047562f84b245d205ac065051602d2b0ec63f2c3953961b6949ea597188c22992caa8d3193c33d48e18d1e097435248d3861e4b4a05ac64f01690cfe1c9833e90af0f0c2df946890ab122c4694727806e189c20e45f7862253921aec32706ba215439388b90bed1c9e42b885511c222e43935171a2e24bfa9e7c32111724bfa953c2731ded196632c92a6a667129c01d87eb26651c9e39385f9279d58b622a918eac5716442f853b1abee4ec2b14c5c30a89589e0398238a87f0ee4a1f5625a3be1eac8ed5623a1da1eac8785621a4aa17aa979c5bd25e617c2b0fc3bd0f6158762dd9222ac370dc4a2e5619a44e49c40ea561785c60d849f056158d72216aaefc3bd262957763e18acaabb7576caef86b92bbe16b4aee8abf077a1ed4aed55dd8b5a57743e78acaabbb16b42d38ac52bbe5544ab4cabf292f1f1c56746ad8d5a4f7a9a5c5e9269546d61d681bc87f701e41fd4fc79f8e139a8d8d1b508c2116c8d8548b85a2525a0ddc5b70375502e2e3948aa6e30e9caee4fcf878e) (q (ReplayFast.packedGroup 6 0x4efc12d8f631e42144428a811515e514be032933f11824964849802f80ca51d412d802f1f0911f6028806507360e44102904d20a2402431e93f52c8a3f8c1578f7f051a22b466e805f08da3c2a13bc40900ca1e9c2cf839d0b2a1634102847d25724cfca63863d1ec64fd48c0803b1ff609dc85a852f027242ca2afc065267e408223ed64b081201943d3859f073a16542c6820508fa408480e94c70c7a3cec9fa918100763f74811877d0f7235343c8852f0f3111f645f88b9040a11f4857863d27ea3fec9a084d71f1d11f620487a5040a11f4334945f212511f6461884b04a20e6c1c887a30abe0abc23e9003051a33ac67487c10585157e1cd83910a9b49bc1a1447d87360e44157931b1fdd09d613986f884b71e9c3d195c683f7188c315855f24b217e49cc41258eea3fcc3c187871ffe42247ef40998b3e165434d409194be2a0453e868b0f7a29e2033c7a70f4618f413a86c680a302440b68065013207ec7cf9405119a4124326922500a23d0c33c88bf22ee019c0928f7680cf019c9a24051813207ec7cf940520aa0144048903d02da1e8c12d9009281a41342528f5084b702c4466809903f63e7ca028051012240f403282b902323ccc187847d04a2096ca3a904c88fb409c82a90490c9a4e0c156d3ff118507ee0488099207a05b421b80650f4e1e8c102854d209a531c31e86c71e86094413a9009023207ec156904908fa578408c87a50f461d6416389b90cb22bf23acc1190f4a26fc57f8659a0ce3f8c440812b1eed0b1e3e087bd23e60b1a0fdc7a31a4e34a457987bf0f8207ea2a6c14d0122026481e816d00ca1e9c3d287a3040a1a6446690490c9a187c33c88bf0eb226946938d1d0d3e12946658f4304e61be42a68cf12542416432c8fe28a9b01942c687a30b36190410c854d10fe41523acc8cd1a011a6e14b84e48cb345dc45c840104024bfc32c87590eb61f4c6a7869b1a65233603282050c6e0ab22a9c65b2bc113163458683136a186a04cc09102da01943d387a5040a26ac04c86371e5a128468e89a91ecd02664d584c5007e0534048816d00ca16342cd88cd0c821534577864d0132154c8434099a726492404c4aefa0fa429c25085311a5523364d58699098a00fc0488065119a2bbc7d786fe919b26ac31384c5007e02440b6843700ca1e94102907d094234744d4841b08fa21c402388cd043e094497a8f7921492bbe313864d0cf2230492c939311be3d324d5c091135641e2156c7a70f4a1e8c156868b0d06186c4dc89bf0f7a26d24d5c065040a26ac320826f0eea2bbc3d387a5211e1a0434589a50c352bbe2cf85950b1a166c7ab8877a126531c43b49ab898a0534a698091086e01944d5867108f2347c298909a935713140a694d3012205b40328aef1eba14c468f89ab21261e9c3d28205298e18f47b38f5a95df128c695853121622bbc37090a69f134a84af044c58b1a166c7d394050a8a13127b3c6830c353d7685894c71ecd3d463d58d30898b1314796c09120f13496345847891bf00ecb1f44c59f4e024421b88df0942131484986e12bc1348641a90ae898b128c250940500ca13146808d1f082610540cf8d211e7e3d9c7ad8efb0f0a01847ae92ca9a435014a639031214242c4ada8f1c9a03024421b8478898b5014048843700ca1e8c3b5830f0c7a13148584aef886e578246fc09102da1e8c6988d331352019468e84370f4e1e9410284790c6e186c34287bd1a5d195625084a31f56531c79644c588f221fa21ec68b1fa909be32084c4832f1904a02831129a61d32048c06504de1954048843d208a40b43c2909f0c9a4e0c46088bf24b222e48bb941d1a023e9c78b81971fde49b49778fbc832f4c8c0cb48a9a5b2237a048c091211e22a431190449153195457788c124b222a2680c64d1ea133c68bb87a70f4a269430d866b25523f8a454c06507120e443d19045205a426c32094051f4e00fc20d8477202a0ff41f988a91a3511de2cf85950b1a166c378847695df1934032909b0c8213143ba867491c71e943358f888cab09bc0488437211e427c3268aef2136411484780650caa154c4718fa695df1e2c84448e380ca16343d1859b280a0c3c2a2909b10ff349c68f872519e11dee0d18fa68aa7188c2a94655a08a423c311806508fe20a484d81a31f4e154e315925911821e0c33a426f812210dc471826f211e1dec23f426f8caa0244032908f208a188c5778fbd0aa621fc462826e95df4114048908f11c601942ca84370ea2166c2b3865526c234a469088bf0eb622e497f8d0106723fba23bd0931f5e11da471c655012210dc0329045211e20ac3118675117e45dc2a98fbd209e423c415875111c5237e68d8d1511571efc68c48a99a1a346428b87bf1a291dee82286230caa0194414909b0ef219d446088bf24b245dca0e85531f4e065e0cb8fbc8ed701449f447458eea1de4262909a887b0244847433d8efa1ddc8534091887a142421e80910c6e10dc03287a70f4a16541c8858d072e166c102833d0ea2159c34584c50a8a411484d87451f4e4fac816877b1a9a34fc4da875b0c36341c330834a8e8b195403085310c5621b48bb843b1a761d4c69b433d887a1a2c2cd86370de610dc3d3839b0f4a0e242ca8391040a427c32e876d0ed6237c30d94af0dce0cf415783fd2baa4052262c7a50f46) (ReplayFast.packedGroup 6 0x157c31e93f5005e13bc0b680672c96001c0288065209209dcb2290091fc63dfc02f88ac80e30a34297403b800e020c2af964b005e13bc241802f09de05b40328d1c800f00bc277816d00a2019410280070c6e592c81b803b20d21284af087a70f4a196c30d87a3012100ee028964b206e18dc01784ef02da01943d387a50f460814a6386e11e8e41b425180910c36197434188db20e9001e01784ef00a2001c7878047007601c409e942280e300bc277859f0b2a032a01dc02f00a240dc832803b20d2128402384ef02da01941cb859b040a40340388f4701323f9c26689a91ef601bc0974099805e13bcaf0802f09de0262038c6232666211c038906d052e3dea01dc051206e00bc277816d00ca531c033825b1e8e4034128803b09464b9c43892590fe223040518f7b00e20a5c99f906c80e358c43494007805e001c09d80711e3a3c2ca63830f1df619243494071881200bc277816d072e166c102804700ea09d413b830f215e0c4c7af812f1f1601c480e84cd032d01c613a8277061e0c4c7af82050f4a1e9c20490af0cca186c32090b10346188c03a8047005e13bc0b68065054a04d41398ff70436037403882ef02ca07ec32a431384ea09dc18790af0346188c01792e724b2230403286750c9e065e0cb8ff6861f102401787a70f4a0814a63863d0c36191c33286931ec509de20487a70f4a081482690510c7a199430d4275805e13bc0b6805100ca081413a904d298e18f4033825b1e864fd4b22900904a23f8c7bf8119051a4f1a13ac649005e019431181a30cea230492c92e704df167c2ca858d0b3621da0d1c77504de10243d3859f073a16542c682052126426c31e87791fd504ee0038409005e13bc0b680650f4e0e6c3d28391040a42848248f1b298e18f40338f5b27ea186c80c84a31fe6199408c90a5055e0a346f1809d1639001e0038f17211e4114017807509de04ec1a181a3045f0a9415195fa834704ec017869909de1be40cbc6db068504ee84b802f0942187c7f78071840a1e943d384090cca186c320802f09de05b42c687a30b36193c03883531a6215143cd8d2b1a5e1c7484d4071840a1e943d384090cca186c320802f00ca01c48b99259118219d43c1909a80e300fc3bd902c800f00bc0038f1b1e1619240388f0502761a4c77d413b805e1b24277816d120657ea038c02f0d921a64038412f8246029495b802d02b606640a54007a08a04bc320908f0b3616342a2802f09420ffc324861f0d1e13bc0b680650f46426c003841714de3af443692590fa6230438a92f0800f12841ff86490c3e1a3c03285311f4e068c81687850c5a230492c86a1000e4e4a097d08f008e00bc364869909de087c13a8047043e094430f802f00a20194102812f2c8a3d0c7bf84a50c5a52d497a412f808e087c1288595081208142c687a70b3e0e748c086490c3e00bc03284a125ea233c465928111824b9c97887451ed501c627793fa805f00bc0288071119a4192038d64d005f0144830802f20f2135484b402f80e2405483c8071032e04ec0978649005e3c5c117925904ee00bc30f805100ca08148168679117e22e418790550c824fd4b2292ad1fc50c3e03280371dfa426c320847684ef41e40178071032e40b438986710f461e143d5879b1a9508be324861f00ca4eda0cbc13b025e1924017868f0c3e019418788c1117e496445c87db202a065c189822f1e163c8c46f862b1df609dc77f4313a63e0d0a117c19724b200bc30f8065045e1e847f18fff11be18ac79a8f9904ef09cc469422f805e065c324868f00ca3e443ac820100be08bc19082770625065e3d287a3032d0c4e324868f0f4a1e8c18986690ee61eac21f8d2686271c4c30f867106261c04439879113650c4e26b8f9284ef4964017861f00ca1dd413b90892152416485b83ff0e4e1c5c439430f805e187c03286750eea4224017806504ee1e0c85b857711c63ffa13bc775211219c419e413b825e1924017861f00a2019481b900d1e1e04ec13b9259118215dc33a8fe70eea238c844905c84ef019446f8f4704e617dc9699071061e18ac7d0413b806e192430f806507120e5c9b088c124b2237c77e8f47092e04ec13980dd20b64b4a097c05104ee4182038d079005e1a642af8313008e01d42369597025e01c4b2795ed043d0c4e83c855f05721924017861f00ca0e6c1c8864d1e1619e445f88b9062615347f14313851a0c4a32cc30f2855193683c802f00ca187c999855f267e22fc3ed864d0cb20a1c14683431e6919663248f01005d1936032933f117e1f6c83c855f0c9200bc347864d0da20a1c14683431e0519360329079005e4cfc01b86c90abe231496f86590d36043c45f87db0c921a3c326475989ae3dc2326c2b907360e4436884d724de0a34326469b8a0e2bca32cc2b907360e4408381291fa2022c159805b0c9b0d0c7b8455f80a24182017c051005e40dc83494c71e8e1bb483286f1201a1b8c836855f1e1e4efc128863d008e0884032838907221e8c99f88c3109642b47bd812f2036145ca6a88a88abf1bb483280650abe4cfc371906c8bf321bc7e8455fa98e3d1c0328958805f592c017908e8a5f045402f93d6805f135401786f1212511f633682350b2a166c2b588ea84ef11b409f9596805f11f413b852f203a157c924802e8a5f019429790af298e)))) (q (q (ReplayFast.packedGroup 6 0xce3b08566805f1efc6a54007800e144c0194007805e001c9d580390e7a0c44816867b00ca0144019c02f280a3e9c003867b0c8e0194941847308ce3c5c8308033118d01463d1841f00a21dfc3c3909f0cba423a028ceab00773acc3df8eb08073001c9d5802f062250143d283890f460e5ca0094110a8211cc2388467097612e43ba8f17211e4184849964111b900be003802f0c861dac2c6859b0a920154946402f800e00bc02a8643251900be00393ab07120e5c9f0400b800e19ec005866909de198caf0400b80a2001c9d580390ce2002c94a802f1dee094403287a3212609bc84f93351056405408c8d4d058e352a005c0510016001c321858d0b3620a401d405189de001c321800b0ade57840038643080e1e941028f788073002c003803908ea423a01cc02f000e3bdc94186bd2125002e01780070c860184005876b1e2e00e4028964b0cee4cd48504051800e19ec323806520d241947d094c7266a196c33080331e8e403483680711fcd00e678b80070c86002c3b593ab0622018401784ef0cf6191c77b8251080e01943d387a5040a014483490711f42531c99a862100663d1c09c900d00ce40447f388c3118a4a8442592df20da0b148568039050e3dec7dc833928f5014600584ef000e014410280070c864fd47f780070cf64eac78b82050c864fd409c8595080e16343d3859f073a4604005831100c200bc277864700ca017c088808b25be2314842400b80c2001c33d8643080e1e9c2cf839d0b2a0e442c68397040a02440058f0f1e0e4fd48c086651e060d2c79383291f05002e0488061000e3bdc128867b0c86101c03287a70f4a04e400586610cda4a843359065201a40a483690750f020ab494d400b812204e403080071dee094433d800b0cee41948068fe70cb6017c424906c8017024409c8061005e001c33d864700ca028ca63800b1e8e40348148fe7006214bc02f88d7051a41d4331906c801719c409c80070cf6191c77b82510c86101c03287a70b3e0e742ca858d040a460433280b50132002c802903300e23f7a005c12520061e04005412580be235c81188492169028e0038ef704a219ec834901d1fee199402f8849215d02460178007266a424a030c02f09de001c33d843700c2077495393351e3a3d7c04888a7215d024632d848080a319cc028941080c310dc27787a7000e101c3d286431f1200bc003867b00c20244051901d2032531c32d8f3b114e4082051c065000e19ec0308091027200bc32380a30cb6198c85094c701324aba051c02f014604e401780070cf6190c77b80650f4e1e941028835215e4294a63865d025e42d40188657098a1af49414091886e13bc2a98f1a80c3019404880611e0a3c0c41a8f2080c319c421b80070cf619bc017806500c2049409a8139011600c409794c71a42407209cc02f0236045c80e94c71e7504d63f293cf2c9104be79d88351ec5049601780a39fee3feca6388a71e6902460488fef000e018433d8663005e044480a806100ca046c0518fd0822319c4003864300ca00cc04c94c7241a3eac46b876b2061028e03291828133001c3218065006259043b580b48123001c33d8663275601947818f2700da235c78383111e464e2409c402f89de001c33d864700ca167c2ca869901220264088802f1e36187c0518f0f09c6199c9d98f02805f001c77b869907360e2404c828109de00bc09280070cf64eac02a84070b3e16541cb859b040a139436f806f02460294082929102d205e40a5402f800e3bdc34c839b07120264140802f024b001c77b846b2b2e033c9414111800e13bc088867a813313bc003867b01320446b25855281971cf43cd4099800e3bdc165809909de19cca0881dd0cf60e441cb80510902032c33593e51f85032e27780070d3219ec06586630de9032e00380990cf6190c20387a5040a3de43374099800e13bc0ee809108d63c5a048c69909de001c33d8083013207743418090816b3d6c79a8f6b2bce3cfa04cc4ef000e19ec04c964b0147199437c4099800e13bc33d8553000e13bc32184070f4a08147bc86f8812311042404051800e190c02a858d0b363e9201dc76b0a9100be27795e0800f00bc277855f00760d0c040822f040a157c01d93f50c3a0144b258007005e01940489049203200dc250841b02364dba048c55f00a2592c0038083005e13bc0b680650122128404c4091805e08142af803b27ea1904b25800700ca1c6401780072012046c02882050abe00ec9fa861d06860a1c993806524ae0cec82c8f7f0c964f1c7da82510cb100ee028855f2c96001c01780650076024430f80a320123f8c05a805f1eee22d42709050814700bc0288065000e157cb25803b012257d492c88c10aee3fba048d04920323fcc01b86270942046c2fc841a807701442af964b000e00bc032803b209200dc31384a1083621c444784f90abe592c003802f09de05b408881171f0e240c7ad403b80a2001c01784ef02da01943d180911fc615dc461888f007612947a18faf120619047bb9055022213ec2f488a90f560b5457e409989063472048c065000e014401795f524b223042bb855f2c96049433e40678c9e046c4744051a12600ec2af964b0812001c01784ef02da01943d28205298e18f4033825b28be4fd4332805109463d6c7b18f3b1e6a188c18a4051840a) (ReplayFast.packedGroup 6 0x1bac37186e7022210240108019080e009c09281ef077a1b6c283850d01b200ac1fe838d0502027c48b899b134a265c15e800a805751fc2e2858f2c3e0dac1de87a30e9655541fb802a824b141c0a541118a0204b40888125087a04b40a5c0370296299a238c05f15621f3452c405f8f8e017a233c969139a333c51c44178bae17aa206c00704f90e763f081d680a30b24028430f876e0c3a1cbd62129dd0cf61ec833b82ea530213bc3c9262a09da19cc71305590ca62f58315911222ca146c3c7055a1aecab1874a85170a2c14643138812101c01b8d2514650bb63fe85ea849f00dc17b402b8c26181401580190c2e009c11082ed073e093c35d827e862320542f5430f86da0ff217bc92d139e297c4c18f6113f50b1e00393ac858b1ae4a3642c38b661c8491742ad878e1aec3d842a5878e5112146c4fd1e6d0a2e28a812d8b9204b213bc019004e17341e4946d0d76036c17b4275a9de226429b42738d16412a137c1d504b749c4a7742598b8a08be35d947e84470f240e6421f86be4e8210dc5c9251d07ee39b81dd87860c6a0d1c2db06ae1d5c19a419785c60d7c1f1834882db1a2c37f41698ea215b209ec091006e04f4531814b8f7e29b209ec409080e04f20a0c73d1f4504fe2ea85d7132504f6345813b8a0e11e2033c409080e1464033412d8816101ca4641298592494205ac50508f1024628584090816178427280910042009c0fb81e71099028e3a6879a8117177c2b4405f8f7e294a028c3e5230901162df80418bbe17c201bc037089e183430284090042006404f80410442017c045868d06de011405a91ca808b113c00c8021006e027c083804100be022c30282210c1a1a341b780a308a2001c20484070252014402293ad234904a62278019004200dc04f81070082017c045860504421834346836f0146114410f825100da212409491cf0dce4742094c05f003200842278037013e02d61f981f51345028e30280190442087c306868d27021dd412882ef000e0084203904123924eb48d0806d109226e48b891dd06521b848f087892c49022e01b80190042113c04f8407016a00640108407081200dc227809f23a6028c8f3405f80321814020821f004200dc227809f0812101c16991b7027e04a2020c0190042113c01b809f0812017c020813d236d0106227860d0812017c09691e7232200640108037013e102c045804104ae096489191e902461b847e34041857210248c8840723a618bc02081070c1a00844cb9175104a212c16282870472468c146828b23d64534370812304fd022e15c844f0812017c09691e72322101c8e98019004200dc04f907f0dda1454891827f23d2095c045412d8812017c20391d30032008401b844f013e028e22e813f23c5017e00c8021089e00dc04f8407014604b402f8141237e114c8d9412d81460064010844f006e027c203812d027604f4094413b889e00640108037013e101c83f81410dda145413f91152366022c8e0412d889e028c00c8021006e027c096907f02821bb4ac3412d806e113c30680210816101c094812d0dd23f1a094d1bb08a246ca051c019004200dc227809f080e028c09486ed0276265c0a582570266449422891208297102420388fb232904ee35d89b903ea07dc4d187cd135d04a600c8021006e113c04f84070169028e00c8021006e113c04f8407014602d609f805e8147028c15c80190042113c01b809f0dce04a42289195016a47da094c2b9003200842278037013e101c8c791db016b09644cb813304fd028e028808f85721bea045c4a713a9017e02f91d508a647d202fc45708a24762028c019004200dc227850d013d00de20484072c6e022c05180b51e1a573437386ed0de604ec047814b006a26bc01b845523b6477431482590ca21a3c0289175104220943ed884b0d9e1f1c16140378de6183420480210032009c8f4805f04b24a5c11c899724560fa412282b32a0a09fc01b83c502520362047c0a3080e102405a95cd089e181430686f302761bb4373868d1e1a022cb1b80210032088410f93ad0ee20efc0b484552346023c8f54169880e46848ee808f851a26e44d7899b0f9a53944d1405f8812101c8e991a323d247ac02f8259011e4baa0a5c0b50812101cb169190827702d42048407027346cc22a91b6826b26e409a89ae816b04e4227860d0c0a1a3405a413982721ea405186050032101c86f80b50dda1bcc373877121da435487782210c4e1a3c865804104b21a8c46887dd2c5d026639a80988273022c09c8a9f011604e409d8a931532028c05a86ed0dce588c87787890f7243ca09dc08b02722a643de8a9e827326e409ac7bf137d04be1dc949e824b2a943df8aaa82231f243e18ab0816b102420390d08133101c206955e8117101c20496370132028c205840d0115028e20484070146437c871845121c9028e20484070146116422f91d28147102420391d508aa478a04cc409080e3c3478a40918bc222ea045c5ef0bda168a043c2cb278501c6095847a80cf027423d4065817a50c2030c80d112a14d201bc409080e094424b80370c52018497a91dd23d611541114061806a094498488d0806f1024203919b231e464434780370c4e11543f586a480ab4b9c22e924a80a30a1c147828d22960fec8d040398212021a005d1b1219d001e005800720f1)) (q (ReplayFast.packedGroup 6 0x4141f1801703de035c38c8171138e249412989608e33005c01280d7138a248c4af8253857a03b487b417183ea1e7c0d68009079a0b6c0b888171fa6251448c95510e8624d20b8c00907c60f343b595472aa21c62014c00907ca00943cf83e3079a005c0148205138228244f989f5123e0eac16d87792aa207bc4ff817112b6035c48e80bb02aa094a3bcc3e5140e1f0c0fc8a008ed728b44f39571143d1d6651587c3144d1d2e408943484a7202487e825321fd1d0e16d81ad07561e7c120954710b2205c4048fd329de07d4485471980120f941f389ed138a25ec4e089d712aa53bc404921f1fa607d448c471793c21f0c4ed40df8a223efa004c1f901be00243a18a8f0f7a2a6a004c00901be07e43d18aad15421f0c54a40df86e2037a33bc9bb07771efc4d640df80120e241fe4009802e082400f820b004a0eec1de8677073e000400486990f6a037a1ddc717132a07e41dd82070412254c4db89ad03ea16e4489949d1012487c0f289790bae41cc38c47178412082c1cf81f50e2d1d1622e93d48e871f243df8aa68e4f07d448947199e32266238bc017003e00940d780d700111c061f383bd247917ce2f981f10052005c0b886758b761a4a2f9c1f90d3626dc38081f70d36181c00b8619004a19d449381f112ca17842a185f301b228d42dd80bd0e9a28ec392815522090cd63ad83348e2b1f044a547018d36287c0fc8a130f822882375c5171fb10c1e18392268dbf0f4c1ea898e8da30b6c92746cf8cea26da352c50f0be11a8e28b85f08d43005c01280d709fa538a34dc5bf0d27142c997454f8312153a33dc735244519e63ec8ef88cef06bc3d183c9247919d63e089ba8ce70e041a4465986aa559232bc3552aa519563a193c08c9b42ec85f90b9218e045487c464b817e02f45e54649a64e0062321c3d91cc918b61098b848c57006c00880d880b3178c21f80588c43050494193d08c3f1e742d8885c8c3b49c40e8461b8a064d5a0adc5cd02b6073230bc40f0a71184e319925c8c1b516c42f426184c25512302c5d720e517e605d87e7116d17de21f95f88bdb147c2f5934d0a6d165612280c701fa51da2bbc5bf0adf141499742758b66055413a432b86560c9c8cf4095813602540164277878e4c447e7925b0d5e09ca02dc66324b61a4413b4039848a491c1c0827c8063016c01880388acb047490b81be8abf1a2c3c845538d92270a2a6c5d72b2a17aa260c04f098210d431f87b68017002cad845458016500a2a0c00b2b1d14be005957689f7002ca324179801605e227cc00b2a9508c60058230899b002c815417f801605fa262c00b24d112e60058f788947002c9fc4477801641ba225c00b089511d60058fe888e7002c8094471801627f2233c00b28bd10f60058f64881b002c7c0418b8016062a205c00b24cd102600594aa880f002ca53435f801652c217bc00b294905be005816e851b002c958428b801644e213bc00b226909ce005861a805b002c016424f859e0ac209fc047044104f6024842e826b4e741a6927e825b1e942c687a30b361d1c3a4863f0a8d049633092f68223551c43340c599da33bc1ac8cf881330e4c1c283168123002c06295ae80e301c474087cf1d9d01c63e187c71cf9019e37687b0806f00dc033912509424482033c4a5094e475201bd1f7225e128c8ed402b86c24f22005c091135e00ac3e38037001602444d7812d14da049421e405f87d606041b093dc8057002c0388067001600ac02f8071806e28ca02fc111001604b4238827704e500ae0058a5900e2017c01540718222002c14584708057002c4b48a3f0b6602444d7812d08e200ac2ea85eb1162202ca7784672702285a02fc091135e002c02f8099025901563118054804f0f8c038401987ca0b24923400b80160b441dc8027026a07bc35d95df00320a340fa836b288204f200cc1352bbe002c35d81ef05a20ee4302801903ea4e0411092ba826b024409a413da7520ff2038c35f27b9002e0058091135e093c4da400b812226bc0f7800b077a0dc40f281f500e20a2ca4f8037027e141c17b400b812226bc0f281f500e2002c1668037027e04f44a48a670a2211ca005c0710a02002c30986050d8e1bdc01b813d0d16299a1fbc68b0f310c4e0d6879f07c23f9212ec0f9056101c60fa800b080e01c420481ef29b64d92038c071006e269212bc25d04ae46f2127c7c3137d01c612783bd080e102423d800b0c261834302840b0c2e138c27385e700e206a41f282cd0ac9093e204800b0c261834302840b0c2e1b1c27184e70bce01c40d482cd0df501c6005840909ce101c038421f87361032005c00b022302444d74021856a217a005c021137e002c3e383130259008636d81ef137e1f0c10f800b0042250c21e803712590086088821f004e006406c89bf0f7e0fdc00584090042079408288e5049e08bc5068a7d12ea263405e80ed21f1093e00584090042009c10f81e5020a23944df87bf0baa0444203847328fe1b8423c824e88e7283453e89eb1ec226321fbc9bf001604443e1821f07ee10f453c84f512850fde49984f509ee297a015c02b09ea28e210fc21f137e1f1c00581f50625087e0fa812c82970edc10f41258a0e29b2005c00b0a0e00dc092412d825a29643e18a4c825b1f1c3e78aaa824b28cc3e38a6c805724ac3e3894e8017) (q (ReplayFast.packedGroup 6 0x242a0443d801214ba206c00909f5102e004964282f300240bc4409801213e2203c009099905fe004817e873700242624399801212e21afc00909450cfe004847685ef002423842b78012119a14fc00908790a2e004840c831700240c542738012102a111c0090811082e0048406841300241af41a980120bda0b7c009051504160048272805b0024016403d8d1610ca012c0df0b32511a00bc8230079002600b8105004a26841058008804b0414012816f1225041608286cf134105c61b78c26802f005c16a89a102df07dc4dd87c71359040e060905f199d005e0b886db059a05bc00b883102de05c416681a9002e082452a82cb1392249c36d810312fa038c784881710163e5c0f88964841305bc36742078b821a4a081c20704120fb408141a982e205bc16681a882e305bc367817105a2268200bc0172a4905c60b789b70cee07e40b7817103531b3c527417182e205bc15c80171486088c36789c914aa079c1ef82410c2a183c3038619035225f40768fd3102e206c41c88430fe20a7c2a98a34844727dc3e08a0e840b16ec351417182de25140b88715124d05c60b7894512961efc0fc893a82df009448940b787da1a8200bc17104462952005c2050bc61b6c9518675002e0b3c16680b7263a05bc34586f30d0e1bbc27484e70dba124c22481fd073618640058f3c82df148c2f1833f0ace112400b82cf25d21b6c05b82b7263a0b2c16682b9254608141cc81af0b8e4c4c2698493092205bc1cdc4fb10dd0e6616682cf0cea07f219fc017059e0b3419f86752546148c3c59336867f1b6c00b80b70bc64c7416582cd0cea08143cc875d106a1e6c39a833f0de21b743c084fa867f1bd4a1284c4856f1b6c2f183910b3e0e6cafd84ed29660adc28386f30eca11f43cc40b7802e0b3419f80b682df05bca1286f4867f19d43c0416f8e6a5264012879b124e242c497891906a61b7c5d740b7802e040407e82cd059e19d49518205016e13ec3d3816f03f902de00b810101fa0b341678675254621bc0fe40178db608142f18017067e03e405b433f8a460ac419f93270d22512219fc2b10eca0fa497482b3046a0cfc1c28399073611d2102c5230bc600ce2238032816f040407e80170cea4a8c36d85e3016e1d9410284d102de17cc41381fc8be719d41b881fc816f040407e80170cea4a8c36d85230bc64ba42b394f70d2202dc268816f033621dc2688fed07260e1423ac24d29fe11d427d86870f2d13461c8839b1fd905be29185e3035e171c437816f2626136c2a384910ace00cc44542058a464c9c0198fda802f4a8c36d820728120ac41c7839107ca03e40c784d11fb208149e885f30c0e005c2188f3d03f9134629185e30a1613442d185c703f921de1f281fc90e310e445b8d9690df171c0b7922290d31f1c5c74691a64e57c2163c6fd0d221bfa023c073008e1904163485585d2521209fc13f284e18dc10293670cbe11bc34694130a8921360c788ea90971d7c175834c9093171439a885b0d661a9c3d9879107061a049598272908f149442a48358d0e53c2415c2cb247518a61e495e28423129431482111f9a23820e0c14d038120a63b294f68c431cf4a2e862084af095c88941cb83964c02118c3e90461037e2e180de86570f6419542c382aa0b0a19fc38b067d209600393ae808316ec02048218b7615ba2a7c3690a9d19ee2e2867a88e70e342394815800e4ef209fc637027d087e1c4821e85e70ec4a39429d87be0a72113c3b105e508061008226864721a4191437986f24b923fec3d720d50f061e0905a8463502411844c58bc613121edc5d907b5151625c854485e30dd4178444b8c1e112a3f8c3b31f751fae1b795088fcb0da4a934473873611ca3eec2eb0e211f6e29185f68f0f178c98e47018e0216b42d387872bde0b145d947878e021e1c39a8ef52c2a58223c3c7010b5a1e1c3ed82c5176d1f6e38085ad0f9e0b14aef8bac8f0f16b42d48bb11a5e07bc3e78d0e8f0b059c7fc47018b561c0496b8d188e0316ac2d681ef1771082e1e3820a8d431e8caa0420b8d7657420e3c355175d036e05e876a804b00941e381070412081435d828328da1a8206bc2bf0ed500960838017004a082c06d80d7038e4c52105d359020e1e8c3c3820b0f0a0ef438083f9247a163ca3f86f1059a54ec48a47d38bae3d82393c3ad0871082e3c381a501060ae434d819f0416007c4a989ad134e26742d683ad09ea1c9a105c20b040a4ca23c3c0090f0b1a6c3c0c9ad13421f1c4dd477f817e523a3bdd33b26091c060d887a30e011de6058876b8c0a03b43f0475986d24a223a1d47d0be11c9e39394bf037d1c9e05d80bd13a11c66a9e8f968e2f147c13a43e7879e53147cb43bb85760fd2195c17529850c5e2e4951c84a70aec5d742238f7e293a0b8c7cd0f8e2ab2014c5df0a85007e2e682228013002400f80290702082c102836d06321cdc082c9bb136e07e41dd40299376007c1b5861900120f8c307876d0052007c1c0820b040a0c5c082820713621d548d7832b032a45ea082c00907ca26644ca82bd0e4d00a600483e3133d007e4dd85f3077600241f38979137600241f2801f004a0f9c0fa8105035a0f8c1e6802902e207e40f787190eb2094c7e989410f8624ea129c2db0f3e205caa3871682e306b40fa802900120f9400f802507ce) (ReplayFast.packedGroup 6 0x4244b787bf12ed059e20095df12cd032606484f912ce059c0f2895082cf032427c896702ce04244b785d3039e06b44bb879f0d46187436e852706e205cc0ba8751102e258c1f1834d070607d44f2890d059a418c4ae44f981921006084888312dd059e064810912de16ac4b9816712ce16a4aef896a82cf0324084896f0b4e25b42d4896b0b5625cc3e7961512e1032608480c903da155c348893d02ce18b40f781df148a262410983d314361004432949915220d6c490936913b9100608483c90802226c54e84f90c51059e0848a7502ce04240ef8989035a18620b3c5cd07fe100c442889102ce1c2ca6484b082cf04241ff8405029a059c29a8a828c33042430c8a9c8d23032434881ef146e1f1c53f4691819207b434885d30aae13d42d4885d02ce13041ff8405080617ac821903f261d21762d483ff080621fc00f46918d2207bc49446918f8e25322abc55703de227442e85d30d221e743e68a3709ea101420181df0bd625fc45781ad10bd22760f7855702122282385c109016202fc0e683c513b90fde1b883f68aaf04241ff8405128e29ec54b84f50ba616a42ab814d02ce4cf4543455782122a5c2d485d309ea0ffc2028401080622742f588af1162226c443957f0aae12ac3a880bf13d20f140e685c703be2a1c4c5870b02ea28ba44ec109152e16a42e984f507fe100c43f4691821216ac2da8a748c5b04243168a830b5e29d2316c5a70b5229c2064c1ed058a228c2e9862d03de1a4444e80c910bb1f3449440c9835a100c20285ab0f3a217445881ef0f9a17ac27784f7019228c244ec8a303de227452846918d2207bc44f88a28c5b228c316869103de227e0ef87cd12fd1a460ef898a8c5b228c2e98691150e251c3168a2f0b4e06b42e9870b0ea2227c36e470b835a1c2c44fc79f155d1c2e2d385d307fe1014201885d0dba217c45888910bd614cc27b87130eee2994551836924591a460d685d30f3a16ac34886dd02e605d43a8870b0f9a07bc51e889f14291c2e0d68403080a1e742d58585103e07bc3e68929144a181438548a382122a5c08481ef114329143e08a9c913f1e741ff8405080616c4392861490df0ffc20284030b4e21ba44ec7cd0f8e2aba447c3150955222e4a387bf1299220e3e389768c5327c454844c187921734260801f00a60a4421a863b0c5107761b181dc90ff02c419484aa9093055429a46a392a225c40d686a28e1700ac4fc4619880a100c3cf85d910bd042608481f90c32295a36ec405080221fa351c79f080a100420185d90ea6227a30ec79f0bb21a4230cc10903f23cbc51b879f02121874518861903ee079c494897f09e617742db83ff080a100c0d580bd0d451b3e0f289908d231014200870a8b83122c9898523036a06cc2e08187089251222e0c273005a10ac2a3410983ee0422232c6fb040f1ca414f41098d9e3cbc103861d14ba24c453986930b4a16fc2e08a7b12d604240f38984821306ac1d4879d07fe1014200840307a6176c34888a310be21744418809102e1194362810903ad1b3e10385df0d9e1f042a1869b14f51b3e2ef82070a8629fa103c50b040e16ec997420783ce1b7410389870d9e07c44b646cf8bba06b43cf8405080616dc42f8809199e2764a2987c1150d081e36e82070b5e10143cf8403109206b42ee885f10ba205c404888b03ee1b3a445cf0901c61774982907312ba220636d88308d9f1e7c36787c1128d212630e89511302019442446dd8c3a29ac103897700ca1b72129c3d104a521fe293941680cb13cc0324877885e10b400895ec90df4f3429a484983ee243a36ec1f71299187636e861d0aee079c4c548238b7e17c238ac72104e91b7636e87c10e291e5e40590168f031a6437a47158c3a079c4c8470b8a4e22742ab46df911212c236ec61d03f21b720c5c49308f21204024818a8dbb079c4bf406587fe100c98285b700c918762bb861c8d9f101420186cf0b6e07dc42f880928a6333c48d46cf83e207dc48646a3a7da12aa33bc5dd0f75187633b861d03e207dc35187c10f3a06b42028403129a25dc2dc885f101245147978a7e8c3b07c40fb86a307a617442ee85db129a25dc546843f0a0a15bc797858911ca29fc2b480e3228a05cc30e46a38d4607dc0fc861912521b3c52b46a58b7a1a92367c5b10f3a06b420284030bba217c40491451e5e28da351c82103f228f233bc1f703e207e44a3897314a22abc0d6840508061e7c2ee86770b0a204c9828f2f14f51a460d684050806161440f881303ae04340df4679891e09ca33bc5a50add18b6202840102ea155c450881f1f5918660f881f912cd1856a1e88a48c1f0edc95245539f62154c3e687cf0f8e3bca2a9cfb10aa63a6c3e18e9e8c0f1f2c31645f384262d622cfc213170d15ce32f84e68aa71efc3e48e9c8a8b0f543cf8241074a19e22a0cea11d91077617181dc8a5f091416594e68a4f100c202885c89f713fc47744f98aea15cc3a985548193107c2e18167281600949b985270a4a0824064809526fd13b603d88e689d3357c3e38d5484af449c12b44d39c5a38cc76a87251dd9134635e8128899b16dc45e44c58d761bea25cc24b015d128e1c5923e88fb178427f934e8013002442440958012025202dc00900b509de00482768123002404844778012543a23ac0090a8911c6004870a88cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1efc5c140d38d76179c3d181b1246a17249ac848b0a0256dc383863f03b6034c1cc8475086611049a84499855a1aeca498731073211d434186f4887b1a2c4734417856e20aa202c6bb045e51b42e28ac729de2dca201c2d113c910061e384fd085a567431f87b087ff18fc21641678eca009a064c6810415019606480650b5a100c202840102ce2aa42ea81ab0f3e217c44887b71026126436795df14ee0ffc2ab416780ca1f0c20b86cf02ce1264aef8a7f0962587ca3f85c515121a8c51187310731105e24c86cf2bbe032403285ad07fe101430087c314fe12c4b0f947f0e261714544843d0a660b440f288930df6264445884ef082d180620080c900ca16b40d5840508062aa43cf85d50f6e217c409889109321b3caef840114ee032403285ad07fe10142abcccf13c608bc15685c50e2614cc54244b1819201942d683ff08061a6435d8556887b032403285ad07fe101453f8a8913de14cc44c8cce82cf1b3c30085ff093201941de84b1087a06a436e87c3151201943e1816714451b762008a8502ce2872367c6cf080201943e487bf15511b3e200806515461f0c55746198d121bfa258c6b32c3d1266200806509321f3c3e38aa8893310040328a4b0f86295a200c61909621264557879d019201942d681ab080a100c1b881f5129a10044f78f970d9e2022200c0c900ca16b40d584050806079409789910802284224cc4b100ca1864064840508061efc24c87b7102e204c1b881f5111622dc4f481e5025e262c3028a0a8d9f1b3c42f44b18c32554436e881309621ede06480650b5a06ac20284030f3e17542c246dd8c32554406486dd2bbe29c466789d92702286439381f5126d1b7606494ef0dba288c3b8928f0b9229fc66786bb13dd1b3e2eb86ce8dbb1864aef80c900ca16b420184050baa06ac3cf885f1122126445883ff0bd614cc38982ad0dba274c0fa949d12611b7603280c9199e13d40fa891a8c33186406480650b5a06ac202840314ae1e7c2ea87bf10be294440487b71482217451e881f0dba1d6c512485d81921714b0a82a5146e333c4e5481f819201942d68403080a06ac42f889110120ffc43794ef0a66053450a871303b91ede06480650b5a100c20281ab10be20243db80c900ca16b4435867b142a05348da47b7947a53bc2e88a148e1710343c986872a02041236fc2eb0fdd186603287c713791746a0987710e6e0dbc10587610f29059e03280c929de0554406889502cd12c60648405151218644f784b114fe172435c928f0ba21eba30cc0c9080a0ab49c085d18e2609d451144b1819201942d683ff08060304667880f101a222444a84b102ce1a640aa87711445155e4f780c1199e1b7c407453990b6002435986a702131d843ae810480cb01940848557152218645228a9d0f3e03240d583ff080a100c3e08a970ba229d42db885f10122214448853914361dc49c0869913ba03042584539819216dc084870b13ba0a9415685c50e2614e4541470b819216dc08483ff08060304a1a84b115061a6442d45d182122a7430c8a450f822a5c032855715221e7c06481ab080a100cb0a85c90d722a0c94787af0b66286c389885f0e15019608485571522032430c8a45074e2a741ea85d10bba17644c48a8b03c64a8c49e8a03057e084c50d87c1152e05fc53a930500ca202c5308867087e0fd443d8355145105fe3d181b109161afc28093590b921ae498a85a309860e04294852b009e0e640bf455782122a742ab861983ea0424064893d0c3216e454b85b72bbe29d230cc1090c32100c2028109153a1e7c06481ab0f6e217c404821314360eb40df80b10e4e29d4a4e89dd0b0a207c7e984d114051ede0848a9d0bba1862385c8910a711a8e06484050e291a4610586fa8c5b0e14803462985b60d5cab9461d8d821eda30cc1e5131114e606483ff080a055429c45c18b86170230ac8ed1e49155e3e28a448a4f0b143458507098211e227cc195003d108622495f886ef110410441f3aa9a11e42108398819307cc1bb87bf0191059e1ff84050b4e14d2064c1f306ee17540b380c909f21f0c0f781ed148229445258929058a12a451b81a109ea217227cc3770f8e07ca1bbc1f306ee059a254c2230ec250821bbc10903de29141bb84f9021207bc52283c9095113e608481ef148a077c4c485dd035a1e7c1ff840508062a0c3e08a971dea1c4c162862d0c2912a608487c50c510dde3e08a9683e7042454e83771552059c1bb84f90f9e12a42e38aaf14ae51b477a81e12bbe08bc34c899114fe27bc0d685d70a4e07cc4a645278b520ffc202840309ea02fc42e93ef0522410a254c7cf02ce0ddc27c83ff080a100c5578a57151251b477a85a72bbe1a643898a7f0a66225c44484a903e613d44a644f989f21f2455444f982122a721bbc0c902ce0ddc5578109153a07bc3e68a568803175c9b6860486ef0ddca3686b914fd0dde24b810907fe1014201946d29323bd41118699098218b43898a890a66225c44484a9153a13bc2788a8d06ee29aa0b3c40112ce059c0fa890c82cf04244b784f912e6059c4b584f50b520ffc20283bd12ee17543e189712aa225b42ab85330e26149c3d8455782124bf44b7452789f225cc084896f12ee17543cf816712d613d408385a907fe101420186990d7612a44ab80dd110a02fc7a7885e89f3) (ReplayFast.packedGroup 6 0x46ec085914e81bf0a4434d80de8a630e6437a452fa252447c2989100887b0f1c4f84407878e1aec1e7c52f0559037e69e80df05224c541c383a10b921ae43d782c509fa0c6428084bd272202c4afb804f258a098c2f383cf0db6139c37a843d260d0f3e20387c7184a32dc70085ad079e574a203cbfd191a37642d681bf079f49c4302426389161c1c20340df81be07f418c80df0d9e232c06e87d50f8e1f3c1488ec5184a36a477484f5260a0b04266880f01c61fec41d88890242020c3b5886111b206540bc902504c60f3c72d8699175e0d543b88e308ed721fc7008baf02061a643b88e3106aa54ac72d46cf8faa1f1c3e780df05220c6436781fc8563209415846cf855a1c4c15285c525aa1b3c7628c251dd23b4c27a80bd260a4e044078e310ff6195c08f876b1cb51f5618c82911cf2037c5fe94a309ea1b0474987c31d1e1f546bd9621116d098e2568263081e083402b47d589ea4e0470b8679ac421c9a194c6811ed9037e148831901be1f3c3e381df28da1a642e682a506521b6c7628da92c0e1f5465b8ee909ea0b0405f949904463b4c1ce831511823aa218ac5a9082217ac18a84ac8653173415288cc81bf0a442e682a5063239e46bd84f5017e077c64685d70b523a4c3e18e8f0652237a012d01f01be0094afb867891c31ca41cc48dfa932088ca368e830d3212b42088e6d0882149a460c50728ad0bd641c83a307a2090417a9546912f0344016476b81c654aa360c5ad0b523042357c6c10d5e0412148c2911a8118063358772852318040fc82911182225c148c291057218043b588c78bc2142c36d86930dd620bc37e88bf89da562a3b5c3190522344c15f8ce28d9f3a4c15f8e008c0334f43df8d4285230a440fc88bf05230a443b58da706323b8c36788df184622dc404921f1dd6231c1f282cd03ca32d478480e30db60acc1c288cf0c01231e6d38c23116e202490f8dff0c0a231a46fc1ef0d9d231e0f28cb48ed71dac0fc876b117f0a4418c8e911dd6231c6ff81f11846079c65a88bf260a2376404921f0db63c240718830918f3bac0f38cb51fa6205c40581f118464c1445fcf2f1d851dae1488ee30d9e0ee43b588cf0c023baa3dbc3ad037d1dae36782d107720a4477183191bfe079465a8eeb0c020dc40f783fd18460e3406d8ec30d7a1a8c1408ea7016213dc3b540db89ea036a367c2910f6e3b8a148c6cf03f21b3c1488319117e1f046a148bf9d263cbc73c81e7191a0f842ee81f117fa4514404921f0bc2142c36d81d71107038c41742918d9e220c45f88c105220c6245ec6bd25390a460f3887f0752142c79788bd017a4c14404880b0f82487c4338e01196e0fd40768353113a4f9c0e884f3010605cc75481a70d1651741488482917f220c36781f1117d220e367831911062ff474988c71bb1234e058929c918f3cbc73c81e7228a533c646488383e21b3a3bcd30709cd1b3e3bc88830d9d21fe1ea887e8ef31f34367c3190ef2231c36788dd1b4607bc6108f971012487c46982cd07ca233c1c281e519624c647848ee491bb1b3c1dc88cf11a51b3e46e81ef0d9e0c6446f84f709de0b343df8ea90db63f6246fc6cf059a0f9418c88cf070a1efc6128da901764c6444e48dd87721b3c467c371293d17f6164836b2735003e00785fc8ef3233c46387790d9e234e77087bd1dc91de618c83710ef237f40f28cb111ba368c0f78c2111a63e5a46ec3b90d7a0b440f783fd18420e34772879785021e5c7e9477986e20c640f287bf0ef223747008cb71b5209c430248dd83de30923bcc3b90d7a0b4435183fd1d52380465b838d09ee1de414048db8e26586a46bd07304e349c445b426b84d609c41cf48cf919e231a469c809243e3f4c77248cf83ca07bc18c88cf1bfa3b046108cb11dca2346a679144919f233c3df8ec4919f13d43df8cb7184a380405e80ed1139233665b8e011d8a1f4c6d448cb919602fc05e8bc29197364405d8c10918f3a343df8e92918b0bdc37f43cf87aa0f3c72d47d587aa0f4c65b406580ca1f52100c065040117f603285fc90e70194439400f80ca003a29fc0650a7d23063e087cb1dd122fe3e08c24917b1f0476248bb8d7a506a3cbc797102d1a8e16886a291730d4c09748b58c4a516493a48ad8dfa229e3408fec88070ee420148a58b621c94aa248a3817e090415e82649143145c0b647f1857a09043f8489f8e5a1cec1cc489da4321b123f0c7e11e11225e74987bd1d1d222e207853291071f04772487f87a23802437c74923891b3e3df86ce8f031b243c0486585a20c3a42ec4f50bd5207e3df87cd1d251ede74886dd8f8e3baa367c7c91dd11a8e35e913a8c031f0c3df8ee68aaf314c15e8c668963173411744058d32040a18ccb83080a2e0434d8318880b1f045ab81f906332e0c5be87c716ae07942ab8ac709622e045be87c716ae1f0c5bf955116e60ef418c8b0d27020b4435d82ad166a5554a9b8713075a10140aa8b47071a203416d827d109e545218ccadf07c2155c56381ab16fa1f1c5ab84b11702577c5b483bd0f862dfc3cf83b10182333c404880f243e20eca6c8f0906e20c64a4f8b20863301941b8806312720904077885905b2051c18c8b3505b62d1c0bb955510060ae429f820f04bd0c661de87710e6e099e34c8319041a099a2abcb7d0f8e07bc5ab44b196fa)) (q (ReplayFast.packedGroup 6 0xe349bb83fc8e0308bc156948b21a618cc380497f817a1eda48dcecf1de6451461748e59c161efc704402f91ca1f0c01748e59a9a1f246a74701888e1a32123c2470ad91b9e46c85f68433086403e83b909b213844b781e52b521b9c472806f24fa4af489f827b0dc211e421a81990fb51b9e03e821912de0794ad484e109b20ee4373848126c61b843448435227e061c3ed46e780fa190410c896f03ca1b9c32d868d129e07bca5e46e780fa08644b781e52b52138426c86ff24361aec8a389408c6f1f2476742198432196c4b789850c8201f41dc85e30e020ff40f7838d07221b9c370943f050218dc026839901b214a424985a310aa1a32380c21912de1b9c0d2819b2952260210cc07d077225bc41285e312de190403e86d704321c0426a81990ada246c2b4470187721bfc15b8529034a0ff40cc838d1efa52a42109597268e027a10cc07d03ca25bc32083b9130e13bc26a86e313120ff4a1f838b071a1c04140804d0bc608643018529044215a42b3819515d508661cc8219279625fa4c4c19b0ada246cafc4987aa5e2602185c21f07720c2c1fe476d84661db2094c2c9048a0ee40944985800201744c1c699239925d63908cac92e71e8c2e29312929f18c4a7e49218c064912472c1e527e51db63b4834e848f14a43b640af848e02ba2e0c5e30b8121d61c98249069a1d9c0824855887e23920e1c897038606360c688548c8301f41dc95590c8104a6094892104f919263ae86488c8301f41dc896f0c821a04343868b12ea0ff41c6838b10ea07942f1894f08ea1d74294890b0ad6539c0cc86bd0dda25cc4c0d5832b9d190603e896f12ea1e643cd92e108121d84a1f864108e925fe4b6831112d525f6a81828092f71abc3cd4979a1ca449408a91ba92ef0e7c2c0870d0ad525d61b8807c92e752f4ad4944a8d631e94358821e8c931d843c586488d5f11e4357848092e30424206879492df0b4403e43cf8b3a0f3a357c0492c09192635787b088ff16742c0444589c219220cec4450f3211fc0ce856c92db311c3df8c4492d733ac3df8ce892d331bc3df8c6c92cf327c3df8c9c8623175c188860481474b8405149639bf21efc6fd49619bce1efc6f249419a521efc69349378822327a43ac1ef00f91c3e95e863d80ee11242b6427b850218f413d47078e0e53d22c0c59b0e1e0e7a1e7c5290e1e4a14082408782121c34942407d8bd2021c03e8f30810f17a403e808709fa154a043c3cf12c621ac03e8087054a524c1568731073211d4223958b0a0e01c42d287130d7651b4ae485810f86346a2c0c4f5126e3a1c74e84110baa16042f5408780fa0f3c4b082a50b1e0ab439894930d7621d43e387cf073211d404384471c1601c461790d3057e13d498280bd01c6486243ad36912c10f3e1e78963054a171415687130d7651b403e807109ea21d43e18c051d16387c13a857b115521d670d8c011d0e3a742ea88aa879f258c35d83c7079e1f1c3e78963054a171415687130d7651b403e8071185e3b744a08e3b1c1613d432b80bd101e0afc06b8e650ff63304a5b887492cb0ebc1d68c0292c701f44b0c5e90aa5257e6ef87c91bb901f6019807c915716b41cb407d80fa22ac4af4305860a55124afc07d1a3525762f488a892b7387c3df8e1c92b339fc3df8e8080fb17a496b936900fa07f24abce2b18fa371c4ab8bea80fb01f496b494f86de253a4aac3d3057e25524abc2bf01b525567e4860492a70a7c0434951a4aa4512499c9331ce919562f482b1a54607f210bc5c50ca9021e1658245077e021c13e90530dee18ac10b82b0929f4274a09894f0ec211d24a7c7950f321cec3408474929b19a432e8480929710fc7f849498a4652b24a3c5ab0b5a300a4a2c5ad0b4e2fea4a1d557121f1d8448749419c763b74a778c2e927b500413f493b9cd62fdca778e10816f091405b49398916140427149379cfa02f46004921809a4ada0c8d279124100ce2f182a51f9e0ab42c48729006611d203ed2d50bc60a947e782ad0b121ca423a83990ec21a04223866f0ae201f40c8927e83e714042f1843f0d1607cc7e549358f7e3a22499c7bf1ce512462e28491092605bc1398548924324845bb493183664d4a30ec3c70e661872368c3550da124be98681a6925b388c60681551d4924ae8d28327239d24a61e2802d112e058c0e64927a3de15c227cc18702fa225c27c48c18a0e10fc46048df91be32aa492c9251c363a6c3928e86924b4b3c70e871d1c2909de2e6876104ed1b0e3618f3c924716249e2492197161c9459c491f8d2e0412361d45121051ac636186b10209246e2949240892b02bc1348495021124661ea83df2c25245e27b84f51d45245622387610ad9244e294856a8507001c141490f8a46103408484292c51243627b95a6921714a43884903a07657e2015c189005523660c388d8912f031c44b48fb887e21ea474c5a711d123be12282cb04f523a62d48ebe8fe7148c2e187f291c732543df8c9291bf1c9438e8c7891b305f401648cd919a2e343e48b8e919b1efc3e18b8a9197232c66087c91985232e3df87c3197d0a36146839e8b03160445848c1a59a061c7f8486991821f3443448c196be1efc5ae487f85a220961f195668fab1f546a187c31a7d1f5614882ad01be0b4435d83bd270254dc1c694e68ed707bc06f46cfa24a) (ReplayFast.packedGroup 6 0x288c1b18a2583c631da14ecd4904820aec1e88ccf175e040c3e2880906a61a6490f829d1e121b240718a2506c633da512ce33078614349ae925a944333441e882bb04822882511c1e319712886506879f1a91279e0f68bb491330da442d89e72a2d1c8e5f2871baade2eba1adc11117e10c0e2db80c12c22203442787e306aa0b6c1819507175d0cc61d694330e42548a161d43311320b0a121c093005908061ad8d44829f0ed43ce82db029e1c6c17f87230fb20cc41218200943f543471b4a1d81c6240a50dcd7d01822ffa50cc51f0e29285e24284aa92fb1a0415b897c91933fb44648a158d021bda509d27120e526ce12089b293eb27d47d646b78d0e1adc37f46618bba15c219ac2db0669093e16783c30f66496c3a08731053e082c37e8661049d0c2e12283e505a20ee411786bb055a163c18594e686370c6c40b47e99fa61fa43f84a11818242546674a0fa51e161c2c5946a82230f441aa82db02220eea506c5b70182089c5d74a0b85760d5416d8544941316dcae94a078a0a4d8a48ecb6d1d76365448e8c14940b227c37a4a039b2e52745b74a018f7e32924ffcca30f86329a1ddc3a507a20eea4fecd75199e2fda4fdc4f5062127e61ef954686c70f0c39b877106c60b8c50249c588821aba4d6c9c50f7e26b240fc81f1d21126624c8e7493ef3a4c3e18e8e93eb207448093b48637202c476831a93e72b146678b0a93df2c146678abe83bb1cdc0ee49ed9aae333c5eb49eb8d924d724f4d5bd0ea6391a4f3c6b30d4e0a2a3c8c799069a0d2c34090468e971d2c4cd82c70d66082c08487290f2105a60b48d830f9a36d20b4c7c70f7e3602028c3e1243e23e4a6c8f0902e6038c25980510d924c9c0b487ba8fdf14a43f749e395ce1f1c56b49e195ce1efc57249dd95ce1f0c57149db93a21f3461849d99a361f3c6a6458193b216046c149d98f8e1f0c6bf49af935e1efc3e18db093af2c143e38b1493ab2d3c3df8b4c93a72c543e18b1093931b6c4e4499b8db2266a4e4c2cf01f22722471c8e30f8e1f3466149d198061efc60249cf99821f3c64a4983930630124e6cc050f9e30ba4e5c23f292127262869460938f1b6ca3049c598621f0c61649c3959e27063df8acc937f333c2789620937b37cc3e18dee91cb23943e487c31c19249e60c87c3182921566cc87c31b29016e21f83dd03ae0754071817309ce215402d892693772f2c3e98ace937313c42f549b7a9261cc44dac50d07321bea3f3cccf01821f9a4d9c3b30d3e1e7466780c11012203c81a8859107650da18dc3b52c321b140a680b1063654c414049b19cce1f2473249af9b661f246da49ad985e1f2461849ab83562044a4e49a9835652741d88810898b143426248e189e213d458344c5855a3f3c47084c4934f13c427a8b62934b13c445549a387be1e7cab849a1ab5a554486c499fa13a0e6211ec5890479267605f8b9292071424a54413182620a621b6d26312050c3e1de87370ee24e04187836d071628124cdc6830df9266662d8ccf1749265e4cb80bd017e2ef24cbd4bb1571192e3258acf01822c520c5c507031519261e38648908f245cae244998a0e1262266c2c10999056601f81588bdb174c2f6460f87c6183a3eac7a5108d101e9c084068e8b00643ea46df8ebe1b7a309c7890c250c8e1d283228c47188c3a2415b8792056a2f6c5a70bd926562f0882e8bf30ec42fc49938b5a17aa4c8d4d717c5263e397873f0735263636b8761088e4c824c5c3d107aa0f4c637498987a20f54594498780322c222b8c3e10ae1249e2f189268ae310fc2f1921f11f2075c0ea80e302e64b6c8f786c9266215c20c5c5e5087e1a2c272818b295106a61e181a90f6524d649a8e8a930b392c3df8e489307333c6c144158b5a16a45e940878eca021a209c4150826003a1cdc39907350b961728bec9303377c4b2c7bf1bc117f62fe8c0491670b6ca68484587861d043d8474b8a3205b2380c39926b91ac61d881ab05b61d2a2fec7c3180112be2d487f90ff6221c45984af0afa17aa2c0c7cf1b6511166aa80bf1ba90b26af58de080fb504c39d8104806756644b28d68803b4dc40df401980fa0ee401982c907ca0ff42fe882506e2066c2228019003911161f282c9048a0ee4358858107ca0b2412284212bf211149aa46b18002260c422423d8bc6498c11e95f884332d943df8b62806700cc03e8259043100ce03e82d107720794019836b07fa07bc1c6821909fa08bc35d82ad2702524c2c390530e620e644608700806701f41dc82d1104a086411782ad00665284358838d2a691ac61fe819b1245086610c866795fe1efc57e428d8e1a0a3211ed263047919063d393ba84775644aa895aa846b2b54a778ab2843301f410c82c90c820ee44c0801d104a0066222812f03360ee416488250ada08ec4c48018803b04bc1f282c9048a0ee425980510cce08d435885fd104a4d54993856d003a1c34a07839e930301f410c82c9130a04bc1f28245077226042fe88250336160422295f89303086403e812f059219041dc84b300a22094993898892df2f7c3e18bda8077522401d4219843219044b745478b8610a42a3496f89fa00ba11bc237289e198437b421980fa07bc4b781e50c820864a5e95a9130200ba10cc2190bc601f40f288c10c821c04017498187721aec156828104fe))) (q (q (ReplayFast.packedGroup 6 0xf7c4428019077e1d1402f85530f860ab498a94d714921c4c0388e8709ea147c4c985ed115e22c40a888f91136217c40588930f763d54abf8489090e10e429986cd00d60dd4381841280bf1d4402f89e8910b17544e585ad0bd2154c2c083c3262a22dc038880b09ea4bea1bbc1e50d3a0ddc68d483f929a1dca1bbc69d13961e7c2ea83df0f7e0ddc9c0895c86ef0dbc0d58377160a21a41d8824120021cdc435877116a651745aa869901822d442788411095a22144468859107e099a1bbc36f06ee0f0c39b931510d61dc4a2e869913b224c46bc49d9921a264c458880b110e22dc6bb8f6f1ae90dde1b78169116e202c458899309ea13dc4ac8e7306ee5172495c92b230d272e0f289cb03be17f24e5c36f03be2afc4e88737043621ac3b8945d17f22fec9c08bf72b8253845df80dd2b86104405f91110de2447a4dbc69f0d2124c615e869091e313dc2f543778d161404396889f26a20ddc37a488b8f8e382a3eac6d709161f541cc820908524fda34ec1e30d39214e3e387cf1c751a7634e87eb87e21f1c4ec46cb8e26222a363cdb1116e30b234ed2d70d3a1b1c9c087228d8f1a7496b874527021b2c3e386c68d9716b42e984fd0f8e38ac27a962126091a7634e86cb0e7b1f1c59446cb8d3a4b5c36587238f8e2cf2365c1df292e0fc410d87710d321f1c4eb810316e11a7696b869d0d961c6e3e38dc68d97077c36587c717bd1b2e1f885d101be174c39b836f07e2086ca2e886b0ee2561434c87c709d237cc6f38dfb01760c52363c1df17d51a7696b869d0f8e33f234ec3f106de077c39b87c7251e21ac3b885c90d321b1c2e880df0ba6307c60c869d28ba13d405f831518191b1e0ef928f0b921dc434c886b0f8e1cdc1b782bf07e2174406f85d30d221a766cc8da128ba13d432583151b191a4612085f88cf730c46da88b7171d19ce3e387cd1c19186e3af950085bf0dbc39e87eb2c2e1e543cd82e70d021dca147c7c70f9a38f2007c5dd0f3e0f7412083ab199e202490f88f910b2536478482d905be0b740b9834d0ea21eec36686cb051e003a10ec21d28521bda2aac2d50aa909861d7879d11da09822bcc369034d0de607183788aab3454264c0cd25b10f6e7378eaf0f823ab21adccc521c9070631c94950d8d04d609a8348819f198c08240cd819a1aec06781f51a2a070469640cf819e172430d40cd819a0f0c98a867286b305d412ec75b2981093e286935d049d094e28f8554849f143407c824e82e303e41294111859e1b6c12e40cd99a213240888171007b1ae42e487af0e52585435f851526b24e441cc80cd007a1bd20b8c1f51c3205c4712411183c6132408880090ea2216c34c96150af227c41c28381113214e40f681f52ac219ec6478e7b1d1a391416d83591bb60b3cab7835b0d924d0a1acc2db07c21e7c1d5824113460f6c1ac8817051e03ca33dc1f502e2328476086591ca504460f184c903ea352433985c9058a1ae420287af0e2619ec68a879f0d2204446e586571be90446ab081111a091a465cf8a2317b119ee26486730b921ae43d78713262a0e041c182c50fea2ed428a8d351a7a53bc2d981550a3e203444a8617272119ce0fa8d1503ea05c4696457983ea3a640b88eca81e30e0c33940ef85d2057ca26400f84820eac3f38a111e121a7410780f101de003a264c1f51e95123e120846587621f9a215c867077502462f189310121101616785c90d72145435f84650f5d0dee67b82db1a090d6e1f081750eb6214c9da43599afa2ffc50d81ab106d0cde0ba83371f590c0e26384c90856123c01642f58bba54620dcc80b2c2206e42bc82f485e723c49644201840233da14ece3305131f1471b41fb8d760b4c4db82ac838305c435d82d31e823f3c1568729136905c60e081fb1e820a240b88a0f1ac905c614e82cf144a0dbc39b877102e21acc1c5839305ce082c14f941f055d0a7614e8ccf1012487c67b8d050ba2550a14ec1ed141e2f92144ccd10512078c620428983f63d046a4879f05de279cab785b701825844404921f2a3606b41d18baf1a0a0b6c1818fad05e6053469e867b1a69099e16c837b0786099c3d841fb8382078c1f481ed1e820da41b18bb503f638dc6b28c7701820a2450441fb83da0da444c8bb503c60fa40fd8daf18aa3674a7782899012487ca6c8f0902e6038c4258253859e1434aba86db0d2107ee0f68bb503c655e41f48d490f3e07ec1f989cb141907ee0f68bb503c631040f18d490f3e22641b4957907d20b3c6678baf101234d4179921f05b253640b9884b258608cc105850d270907066728cd1053a0a244f383a70b6e06ac1ad879f07a20aec12080c104a60d641b787710d32099441b883d05b21f8c0e081fa86b31c6c4f34253853a0a241ad89e7080a09041d383d104a60d640d5879f03c6333c65c8809243e216419294d88e370aec0db83d10e45101670784050f8a39721adcdaf1c6e07b4615835b080b10143b8435b9b5e07b461582bb1cc20f447778359175d0a2614e835b1b5e35bc0f68bc50f8a36ac0d5835505b61e7c1d183d103c6315419a8da30a723674a7788091016487c42c88671e120a241fa435b85de0a741e882bb0e3628843cf81e303da55841ad4a23835a282c5f8435b83da0d6a510c1ed18550a764f38a21053a36bc6b2836328850a766a4829d0f8a) (ReplayFast.packedGroup 6 0x41cc9388a0291af235c60c491d83ea00642eb81ef10d6174449388d70f8624745098b6c91af175c5b888d71b3110ce0fa801906d607bcaef843312bf175c4d689af11ae233247bc9b10f861efc73147c991ee1f243df8edc91ef3b7c3e18eda91370e6436e4885891614042f189390832111c10484bc8737085c02f839a8fe71a0437486ef0e374f7c082439b873607d438d4243812e090a38dc71b194e1744500471b80320dac0f78433a13a1fcca0985e30a0207cc44283992b520b8449c8433088e0824263439b873627fa36ec6fb0dfa1a04104439babbe232a10bc36300be1c6c10b80df0736226c47b81ed0dba0f0c39b93810f621a644af87c71b51257e08187c7184923de02f871b042e0e6c44d87c71d89226e6468e790bae207c3f3c36f07861cdc9c0939710d61ec4a2e8d7b17fa3a0c34c889b1cd90e6e10b839b0f9e1f1c774439b93ee085e2f482170ba222a210bc71b06c617a447b821700e2257c2a987c7139a0e6c0fd874487370e9c1e183dd0bae267c2c082410576333c3f388090d32143490f88450f62075c39880e30735260e28e85f6842f23dc38d83630bd2260c10b8552930701c42f4895f1306154c0fd89bc930717a42a995cb00e226f42eb83c30a1a260cad18e9d1012202c2b888b1137239c24c1c5d70f86260c404880b243e22c402d960b0bd526f600c899e92bf01c44af81ed133f16043e98f2892bf07b43a248f780be23dc3e787c7198123de02f886599221f0c64a46dd8f9a1b7238dd00112b91b2e10486f48ce713dc18845098a46178c21f8509013a11ec21286e7092603d4272453193fa39a2281c5e30a06520a1b1c05f063631742eb85311b7207d458b83630ce636f42d4885c8ce70c6c2988db92bbe37143df8dc686c70c6c2988db906c607d458b86731b7e017c62e88af1162487c4058fad1b6e100c0f78d51116e2f32339c363063614c46dc837100be31742eb8dc70f7e0f846e295512bbe12a40fa958d1b7a2f3458b8019132e3544b0888091016487c45881d503ae23c40b980e31b76183e28394a88a630c6c38d43638636183c6e1431b8d2a0dbc02f8673076e0d8c0fa938108060b4443280190e8a07bc1c5838d079a581c16f86cb0a621efc6378dd117be3eb40ba831a8a6331b47068dcf06b237e20a0d3d11dee05021b1c3630a621efc6af453186c61efc1b1895f133e175c0fa85ab0f522ca47cb880b102622c447b88f112c2586c29887131e4a37ca298c3b50b56586c34585110e261cec39687ad0d3214c24cfc1ef13031efc5ef495f8f5225a2445c0e313d50d8e4c0888b06c6357470681f5164e16b4a4e8809243e3c2407194d9101622c42eb895f1be213d44c9495f82e607d459385d70a0222146ff85eb02ea13dc6e78961004e586c34582f714092216280836f2826267c9d14363911607bc0fa85d70ee21cdcaa8821b0ba20d8c34c961b12be0f844de8885111926f62eb888516022c7444d8b1a910b16b42eb95850a9a264c458880b116e22140ba8d52911707bc5ee93970ba20d8c5ef888b17ae2f3c1f08358930331b46248c6f272e1dc439b9551043617545ca869918ca318c06083152c3631824b2c1750a9922365939551163d222e5ee955117a919ce33987cd12c919ce34a888b270219ca445c88b10d619ca445c69500be223444586730bae0dbc1e187370f661dc42e4869928ba13a44c087c712be2f7a4c0cdd717a2375444d8dd292bf357c6fd8df31bce226e060831589e20c5239ec73d1631223634a93970ce719cc6ef488b98be1f1c637469580be1b34445869511c921fe3e18dfa8d2b07bc2eb83b703ea21acaef86cb137a21fc59284f50bd622bc458921f10161a5243fc6cb0bae1f0c5ef8b2909ea17ac458880b199e357c43f87451ba20f640ba832b0a9a37a427a8b1e8d2b1a5443f87451f5a3732445cc6b0f8631ba442c9ed1bd51b36366888b1bb91b363e787c31bc11b2e2d685a717a91a76339898082ff4e041b1405f83c6017c34e817f03ca36e2307c7c31b8d05fe0f28de10c1e05fc3df93811bbd05fe307836f1bc22c640bf8dd51aaa11140ef8bd10f7e333c6ef880f0e6e1dc443588890d32375ca2e92c71ba505fe0f286cb02fe3782365d00112bd1a565ed88b71ab5186692a88b68c1f37843e18ddc82ff086c3df8dde80bf078c02f869d0c1e017c0bf869d003207944ad8e170826528c35d843d09fa0ab49b48fcf128a385470987130e522f8428f84f5132622c44498533082211d41cc83291c2105fe02f869d02fe183e0f28b2c82ff017c34e81df03ca05fa24ccd6b0f86359a244cbe70f862faa0bfcd6117c20af445b8691035616b4404880d10161a642098e1f12b62254458885b0f3e175470a817f1c2e147c4c9885f09de13d42428e130b9256dc36587ae82ff387c2ea88b7101622c42f385ad02fe21747094487817a02ec6b144139c3e1f0c70d437799fa1efc67d43758a2218620a8c6950c1d017e0f1869d06ee079479489cb0b5a17a402f815100321d14a51855309fa535c15680711d161c4c27a851f0bd622c44498533082212620a8c05f139616b42f48d83059222dc05d8691101e202c34c88891162154c1e1931510d61ec492d884500e23a2c398839909ea575c4c980e30afa4d742558507082239d202fc9cb0b5a06ac2f4879f0baa)) (q (ReplayFast.packedGroup 6 0x1ca440585732ba602c413f82810492041434086f70cca088404b90d68a93257401e85488ae73a9438b8e228a93257426281ed02de1f1c5dd85ad0a921a2c04e8483081e34cc66b8d3b12b633f22a4c4c50ba609d42a484f11a6515262d685511d463a947118d8d0a3e018408884a10206379a13ac5ad0bd622c44059213125a09d471582f91ad509d645589d91b4105be13a82c2824f1714152858105f201c435c87af0e5e1cfc98a838526b226d41cc9007024e1bd42b9816e85f316b44df42c39a361f0c68b427592ba09d42e285510e6a226400482c30a320274a2e894d0ee6068629281a10a910b0e13a895d001227c41c383850702216c35386b311321cd4b0a85c50aa250bc2c885990a4a102c30093b909c61bc4157813119b509d64ae81ed0586172435c87af0e260be41b685fd0a3e09d217cc95d007a0b0e4ae81ed05f20db428f85fd05861604156871304eb09d420942c385f207b42fe81ab06da147c03889450ba60304161879f0f86386c0aa943510122034405885f112a22c415a85ea8587387c1618e9c86db3a2c3e18e8685f307b44a2895d05f21464345809d098a120c2078bad06da203444a8d110a3e2124677495b8a3e018217cc1ed128a257417c84c50ba60db440588b10bd634342788d0e85f307b44a2895d0ba615445f08bf917f630145fb84f10822147c3cf85eb1162224c29a853306020be428684c5022246545df8e2117a240e44fc406182aa0184a1a428f851e256a088c6db022203e4b00462186de1882215c80b08550b9645788b1243e202c7d682e4906f1e7c41b4a2394423a7c6ef89a31c9128863ce87bf1bc255c47254a1b8f8a32fa48cc9191bc20f5c725499183c63302373c5a92b5a264486c44c585a61312295c52b0dcd1a160f18ba4833b1a140ce4a118b4e23c23eac5010fa90c0e2e18302941f0fa494c4a0587622842164d5e905910dd635a837484d7001c13549e787a6279a34ac3bd293d00662a880188a070bbc34a40f781ee140a17ac5d705e902de0d880b68fdf1d743f74a0186c637020a0c2ef02810c6e177831a92af017c4ab48c18bc623024ffc3c72a6921d61c688748a4f5264293454585761512470c8e1161213dc6c2454b8b5a16a45e0441f883e46d43db814d01621d1c2a586390ac51d1e2a594470a4a1d1a12bc25723290c4e120831293fb46848ec932322f9190ea778809243e05cc0c4826f29b2190a137c5d704dd27ce07186c928751d8607380eb00c906763b0819c93df068400f49ed8f3e2d7a4f5c2230952066c48a49e9a4be037a4f3c3e107ba37820bdc501148d03be0bd80ee8fe714042e486b9262a1ebc37a86bf2a3e0e1439487f293b70b6c60d8fac8ae3384470b85711c3d05c6425817086db0db46bc94ef1ac10db6667836d1cee055470949d99016333c4d3c7c71d7d0b961728e408a8317a44d3854116dd25ce88083012251250e9498a5a8ac74ad493244918a4612444b9448d8b8606c42f281830a4615a497489430f4e12342b149d1962a13d46cc49cb959e13d460c49c1a556017a4dec64b16e126ee5f9955117d926e692a87b6842f192c1618b8c832f11cc34b4027832e009c10b900a936f4e5c0fe430f8ee21cdc3cd86ef061d26be4d795a484e309c483149b1ab422d0a0d4c5cd28da1a9c0d449af83de56fa3c9c64b1b3103261e187370f6616243d88793201e03224cfc36b293d26769e9946a80571d940154999933a564c627495f9f5a30ea363c6c7171524de4f98b66926b27bc5a949338f862bfa219c9350f9a10ca48ec4f70af9032e34580ca8d832e94573949d18b509e699382788d231d4c685461992661f343e38eb48afb18644c9455793b61f1c4e844338f8e3b7a1cdc45923cd0db61d885ad0379091e1238568842f19ac9964167990a1efc6414141842e059c00c821706c6017c0a081ef03ea577c18c86c12c0e0db48398817243e202c457839b116e36a447887c31b0e369439b961a87372f0c3e98c1086db314c5ce8557196e1a443e186990ee232ca0b3c1f50e8905060fa829080b71f0c5d24019842e0e6c0fa805f06c610cc00c805b03de05040b38b130f7e2c520b3c5a913f50506219805b0032257c24b836b213a0504a0980dd07ba175c0d682410fa6270c0608ccf0762202490f81d703aa038c0b9816713aa15f43cf8859064a0cb41cc836d221515f65c78b7b0bc60e6434f88c109570c545b242679012333c4e0405b803210cc1b583b703de174402d879f0f8612ac66984970ba2006490a83dd0bae06b42d482410fa6333c1d88809101e202c42c85e3107622c413387410e620e6446095b30bd512ae48e8aca80b700642d489bb00b627ec58a405b8bae16a424b8ccf1012202c90f88b10bd613bc02d884688670dac2d481f5086612ac465941303de42742be85d50f7e2e8c62c8ae5199e178c1cc880b118222c44788c9c8afb2e946618ae718b60af44db44ab886607d42d481ef0ba212ac2ea87c315c6315c5d082bd0d22333c34c880b0bc6587c42288b10e620e6447888c1193512ae43581ef086607d42d48ba515ce192c4cc8c5b195e13d415e8691101e202c34c88891162178cb0f88450bd61cc41cc857d118224dc255491d8fa62f1a219c1f500310e6e1cd85d7042e0d8c02f81f5003210cc48e81ef2b5a235c3df8b6f182e) (q (ReplayFast.packedGroup 6 0xabcb0d400f835a090400781ff14090cde01e8af484df2dc45678b7b134a1c5c46d8b64842f07bc01e84eb0a4a156419b821706320f74b01848f04de1f0c5b68acb16ee2694a778b61101214c6283866084df2dc45678b8d16f62694137871516ca05cc4c1448f807a576c27585250ab20cdc10b8745035a0ef42e2947f0d32123c298879f0f862b2c5a5894316220eb43db8241290d14c606e8b71159e2c544de8b4f075a333c12088091ea650e210bc1ef042d0cde01e89dc842f0ef401e8549042e15043e18acb16ee55f45a54217807a0cdc1f18365104a0b442988acf042e2dea2a4c3bd04b21714a8885488ab300f459487c31649152601e83dd091e15043cf87c316222d2c12083ab080915065c681a3169d123e01e83e306ca209429882b916e22b3c2478b14866f0cdc5614531835a00f43e18b6d127e2b2c0078b108a4b00f4b0184eb0bd20b14aef86b9062e3cc44f1885b0e261ccc39489e70a2a146438b94ef01be202490f81d701c60e6492f4519807a55a228ac03d16aa1f1c5bd4509807a2d3c3e38b3e898700f442387bf0a81099e01e95db1386202413387b685c3170c1b8848b0a020f8c2018503097a130c05882e12bee10a43db8809243e07540b9884b0732139c37a865f004a3f1a281c6a905ee508438544eb807a199a133c03d137a1efc5b782671625131601e8b790f7e2dea10cc03d043111962e384ea85e7181407683dd05e510061ec8175080110ae90c87b6881709044d543978ba60e5a202c1ad13b510062ac85750a990f0e86c831086fb0eb421c8271067753bc6c7433796da28645b3431b87720b44a9b42e585b60f6419b42af8e261c5a127c5010d95021601e8084824f0e8c8bf40f999fa1f0c67c40f797761f0c5db409199d61f0c67340679ae21efc6b9403d83ea019c2f4803d0aa603dc3e387cf1dd2024407b87c7007a019c3e78ee90bd2154c03881ed185e093c07c81e30b8a330415283d30b02333c404921f24220b940eb40f9807a03dc3e387cf00ce093c2f48553024e03e471d424f8bae2642093c0f70f9e1f1c01e80671dd201c40f68c2f1dba53bc404921f134a3acc0f18cc107a6190c50e81d681ef00f42f4855300ce27dc09380918b921e8c9ac848b01ee0242093c067007a17a42a98127082603e60a080f90db6093a093c067007a01c44fb85e90aa60abc3e181ed180a0c6c0f1949b0a1a142409395c886371f0c602836d0c521c54725851d0af606244d285f72b910abe033803d13ee17a42a98e9d03da078c64882af0b8a0a94ad18809243e3c24a6c82e581c605cc29185c50a1a240c4c7942f0f5d0abe01e81e319223a742ea81ed180201c403389f706da190ca778809243e3c2407189a5120657220b8c0b1062900f601e82af02e21f1c0338d4282e300f403381ed02e20b9420384050676174470f8be11c26358418d85d505f2384219dd4a31c2e1f9c73c4171807a0abc0b8431b859e1464345874a82e300f417281ed00ce3a4c4e48bfd11320fa40f183691d0632341f0826f02e605c2172c067103e00f4157c9c90fca153c0c4887b0eca1a2c134899c807b00f4262895c807b00f43e38067028233f401e87c719d600f43e38cd7007a1f1c172875903da257429c8d0b17760abc69d403d92ba13144ae803d03da019c0a081e329360c6c6388be11ac2384c66788090a1a0be42b8431b99b6332468782e50eb225740f68539123233fc1208d1b1a222eb43cf86b085cb019c17287c71a850b960338d1285a753bc3db8d9b01823ada157c355085653ba13ac2db04822044a7742498e4a1c5a0fdc3832c1906861b082e3078621143a092d082df31f43e18c788263310c3e18c4682231e74aa3406783ea019a04ecba50f7e2e8a04bcbb90f7e2eea047cbf50f7e2fca033c95d012e4004033886b03da43642e9816f0f8e1f3c4e68edd0a3e044443587cf0f8e3b74800807107860be46678eb31016146404e88b10bd6023c09887b10b0e162c34c946b0206140a0b7c067058504460fd8580811f333c4068895101206ac38987310e8214cc3068399081e12841be94cd08ca082c047406783da257404b816f00ce1f1c9c0873702fe21ac800836f28ba03240d0850d0ea243642a881e3022224641248e771c820cec64442498ba613c417c85eb05ca31320d0c5311c7e202490f81e31f5a321a033c7710d324e0439b817f10d6400486c83c303420dbca2e80c90492019c3cd42498aa209243a881e30222262c13a8ebf1caa0cec65342758ba613c417c8d7312ca316a124cd8d1d46040c088831a83434e0439b90010ba63a046c1836f28ba0be473a416f8a1a07b44ae809710d605bc3e38bfb20022fe439b836f28ba2fdc20884f12b8247520b7c95d012e1cdc0bf886b03da400486c85d318322fd41b7945d181a13c42f588af243e3eb434241318f661ebc1c083850d3252440818e0a812f05bc3f5895d012e27c41c2838110b61cd4b0a85c502de1f1c2a888990012068428c86e30de250bc2928601055e04c467541a1812e25742e2885b0e6a1acc00486a704920274a2e894d03420412124c09712ba1714b0a885b0e6a1acc4f8889900120e1c3538551285e16442cc852508164ee427140978a92145428c84ef03da25740b787c7177616b42e982750bd60b4c7e783c7055a1aec20088b10e26) (ReplayFast.packedGroup 6 0x2684aa8800f2aaa1d6415c9607020626645c887b7101622c442e8c3c82072684081811109ea0f0a088c605243e22bc40c87df007a235c5e08c0f18220bcc508851f07861ee4603957f09de1a2cb0d84370d5d040e302881710160df4169408f83de009400781e5026218140478817057a202c07b87271999023e04780f681672f1c3e18bca811f181440b880b007a16b406d87b711ae1f0c4a14085810a023c2d48926811f02144fd8926810b00f413880db1b2a1f0c46b405992d60794012800f03de25b43028817101601643df8bb90e4e34c202cc605102e202cad6809712fe34ca02ac605102e202caff88d6804b07bc0f280552bbe003c01e802505221d1404289690166175c04787bf07c2357445b88091016487c47c88b129b23c240b980e324be01642f186c912c21eec508875125d2258a047c5d70eb2357c6e888b707b22024405921f116207540eb817301c607cc2f1925f12c21b4c5088963121e4ba2042c759001e021404e808f035a0f7430282db102e040c3df89a31791040e6188111179502163ac800f035616b41d68085029e1e7c3df82351012487c30281670206316211ad49d29de367a0a7c3ad0b5a06ac11a8809243e181462d8167198609040a74235a93a53bc6d04085875a16b43ac800f010a1e7c3df83df046a059c62c82db081508d629185c30b5a003c01e8605102e202c8da814d2446151c3958399110902161d685ad03561d6401e808518b61b040b38cc3048220240a7c79d287102162e183ad0b5a003c01e8605102e202c47687b7236a19ec058814d24461c4c15a4025abbe021401280b393022f72012d5df010a015400785ad016600944b183970e2e13dc389961b12c102ce2d680552bbe003c1dc82d106361a8c35e838d12c20a0405380b1137100962d695df010a25a42e9805506e2003c01e80250f7e0f846ae88b71012487c7d682e11b9d00962d6803d1abe22dc404880b243e22c47d680a71ba225842818024810b0154aef800f010a5694059809d20c6205c90f88af014e053c3518c0b0f7e30320a7c8ed035a577c0a787bf1792302c15e82f313460fdc34585110d92023c17b86f4829f30c45e58c1f181a229415e82f30d1614443c040b3abbe569405985d3029e1efc11a8c59195a1c5c48e87132c36327211ac27120c6096c6cf414f829e09c46618249195d053e6d082491b690216aef809700aa577c00785ad010a02ce1dc82d106361a8c35e838d050202c43db88091016487c458860512ce029e2e988f0810b0eb4aef800f007a02143cf87bf07be02cc62c9063103a24040538067276a10143ad80b985260b92053d5df014e3162059c5d304e224c434c8025123a3272042c3ad0b5a06acaef800f007a021462d8db520c60f7440b8819101623b429687b7236a02c405c80b3046a35cc0ba814f056b3ff43d6423598b6029e2d680550ba600f417040858ba609c44988699004a247464f4055abbe003c4d688e500aa079446540558c0a205c40594ef0f9216b41778605102e202c20f86730075003e00781df00aa13ac00781e5046a00f42f48f312bb614640d583ad014e1454a778155101220344058895116202143cf87c70baa2d4c01080df0e8a1d644eb850902070904a1c40218a3e00842f5408589d6003c02a81e50a3208d401e85e91e622dc45af8989010a037c3a2875913ae56e40e38508810b00f45b88519014e1454a77880b1162203444a81552bb6174c28f87170bd614d438984a1055a02144eb40a78a320eb40d5803d0bd23cc421e885b1132275c34c8509048202143cf87c72872202449a408596e2040c5af405589d600f42f482c52bbe4c5435c831709fa146479882350742216c38989d70a2a1c5c12080df00aa1d642844055a9de20240d5865713da50e2007c4eb0f460bbc01e85e90a4a003c79889e30eea08d404281af044652641e4946d26d21304323860b0bfe182434095910d32275c12082af07de142402a80df095227bcaf280a72ad501561d589e71f5a05d420288170a9a1e7c8469043107256e402a8264855f0da413ac28b0f3109be11d87c716a60c545a8423b89562dc2042c00f010908d601e873c842f146401e95db035a17a479882170a2a53bc0aa851f0e2e0e5cabe880d10261c4c284889506d25174423879f0f8e161415a8b52842f00f42f48f31087a226428480091f5a1d4440b8659101624d2007c1ef09d6085caa88525007a580c177800f15ce2b4c5598adb15ba0f7c11a89a5101208ec56c400f842e149401e960309d61ea40078b29163a2ae444683e129de26944048b1b047723e41fb961b0ea21c4c3dd87170d92230418c400f835a00f42928217047613acaa883f12c061ea41ee800f06321d143ac826f04ea2b0c55e8ab71346205c45881d503ae05cc07185eb09de13c4a548ac084eb1e7c1ee81ad075a09d415794ef134a202419b9439048214c458343378a622d02157cb45161622cc49b4275875a261c5a1827516cd09be01e80dd0eea2dc45678b7b0fa22c544de8b4f134a241c1208b6511861ac4345867d1eb1003e1ee84eb042e5544292803d2c0609bc0078337055e2b141ac8abc855f554457b89a52afa0abc5a0433795862d0cabe8b66801f00f4b018525042e13acaa8826f2aaa0ae419b8ab508060f8c1b8823b001e2c2c1cb88e1055f))))) (q (q (q (ReplayFast.packedGroup 6 0x17145dd82bf0e2e3afc27a8727017a036c405842b195e219c07181692a56395a030c03d00121d142e98025001e05e415686bb054a13f4389946d0b4a17140308fcf0e52062c28f871717f2217445888930a66104423a839906522fda0c5cbfb1cee1c9c40588b1014e39ac1cc868b1ed9018603087c318021c5c1b64061980a1c5c7454009801201843e38cea82d30d5409340918ba615f2030c02500121a74048800f007a37842ea806129320b1477a946d044613046eb84451baa1ccc34c86a70d0213d418a8dd3033a0abc06f8dc90eb610040ef8c5e80c3003c012800909d22f446f085d500c23754075c4f50af901860078025001213a42d6949d101622c46f085d50d3a024401e83172c2a1c4c6eb87171422037c0f98dd280130244004802500c205a41629499001e00f407587c711d227440ef831118b503ae012806102d200240489499001e0b146bb84f52b960c440ef8c4c80c3090400782bd0012024403087c702f20b1477a946d04461ccc34c86a70d0203ac0ef82232932329c65780bf29be20f443192c7193e053e220852681d70eac3e9895506aa0abc72a4061801e0024048802500c252641628ef528da088c34c86a70d0203ac0a781df0baa1a046448c8b017e0c5464385071389053e0db924c81d73bd439981ad0c0a1f4c40b8e8113460abc72040618012009400780610f7e03ac73f87d3029d03ae004802501d6053e0ef88e281d700242e5806107be1e7c120800f057a0eac0488025007a06b430280ed05e6205c40d86c91072288c421850106d20a6c11294070d320bdc1329253069e02c41c0955a80c3003c00481b7004a018474087d3249901860128e9f001206dc04880612499023e2f680de80c316ac120800f057a009401e81ad13ce18141798817243e1b245108261115e1d6434c80df014e277c30c400980c21f1c0488025001e00f40478169177e03ac6bb8ae90b5a175427a8727101223e405e83ad03560f7c3cf80db08563134071952b1ada50e414a87bb276a1d4406f8009031635e44d28d7481d7009403087c7011e2efc0b48091001e00f435c87b5062e58541c38d7929de202490f8605011a3132047c06107be17543e387bf0f3e0244012800f007a0eac15e8241011e155c07580dd17f213d42d480bf0fa62e640a78bfb03ae2fb40ed94390b063d242838bf70822223c50841db915e17aa0ebd52b01c60bb20a7c3ab10b622644dd86990ca503ae012808f0aae01843e3803d0d721ed418b838701d602345cc40eb807a4d2a047c241001e0af41d5806107be17543e3879f0122009401e85e90b5a527405d893113562024407869904060b6c16e921f10821fec41d860504be083c047895d10b607f40758e411c8613d44d2842b0ec20482075c3eb06d20604073c3792a55023e012803d02f21ed418b8387187602362e4814e80c3003c01282c9007a05e40308d8317960e8c1e885ad011a36644e88727017a036c215880b18b6038c43383f52a560d546b9408d804a360c048803d062e58543898da10cae1c5c6b9875901bd01865dd803d03ae03740bc87a9001e009416480910eea16b4a4e893110161a64433885b00c20f441dd835305ae023a030c0bb04820eac2d6949d101e20ec12f820f03fe1fec74087d11d1613d44828909085604843f680e701d6023429f84110a4201820ebc179001e00941648091007a0c5c35f8729038e075c0ed8ba483af003c0488025059205e40e383170e521c4c35f9615007a075c0edc17b07324bb20ebccaf0e2e05ec1cc89e8838f0c5c3949315070a1afcb0a86b90bae18141798817243e1b2440588af0d5a22dc0828c1f0d02284437a8511181905e6012895c82cf3a043e68ed08123009436680250b0217a42a9800f01220b1403887d302ce1f0c3e381df1921059e0ef89ce829f179c0bd82628123003c012858100b602ec12082bd075616b4a4e880f1076097c1068809243e181444487fb0bf21a640d5803d012201c406e84f5085604840718083029e1e7c3e187c728723244a958e46829f16b42f48553139e54ac0a781671d3a39941e881c682cf1f3c725862906d9053e2f387a30b8a496c3d78381070a0e1ca3b939502f2065402b840f142e076a048c05b0356160412083ab0bd2154c01e80910f3e1f0c3e394391922391c0bd952a812317a42a99315070e172418b803d02f6098c2f389ce80b717f43e389cc80b31fac161402585de00f402c805b004a096425882ad0e8a1c4c048810385a20c6c1c689fe812325bc38b887f1bed00960f7809100b20794aa8805b004a105401e83bd001e337c4cb8ba90e4e202490f8103104a33646758c3519c2583cabe94d91e122694671817301c6183c66e41038e4e202490f84f5057210ac0718ceb186a3384b0794d9134a0e5c0b98cdd0c1e338a048c05b0121023e15e82410176443c79c822680b701641de8025001e0bbc04782d104b208bc25882ad13fe1694389838d07fa00f43a285d306e2079408184f52c421c9c5db831100b5040e49387171d761f0c75f408f83de009404789a1001e0794081814f13322e443db880918660eb40d58241188e30e43cf9438829f040c04780592aa20094007803d0c0a205c405814f02231c9c088414f829e1f4c5d3414f835a235c5e089a317dd044645b833a8207023c02c81e5004a) (ReplayFast.packedGroup 6 0x236c597402f8012023c02a805f005e25b202ac3b7133d00be0f78097005e01545e587bf179100be04784eb076e00241b5949f012e0d8c030805900c20b440178403011e00241db836b293e006408084c307ee586c39693b880c3023c01784eb00120edc1b5949f06c6181490f88af02820fc400c82df135e029c351894080ab13ac004808f076e0daca4f83630c0a487c457814107e2006401782df135e029c04b88190fbe01841fb875100aa019c0ba8f5524e6368202ac08f005e00f42758009076e0daca4f83630c0a487c457814107e2006416f89af014e025c030961b0e761a2c1fb89e5055e0ae406d80550a2203a202ac605102e202c01e80550f7e280a074c7a705ee1bd42d08150812f13ac004808f076e0daca4f8363028209c40f78096811f00241bb40598c0a487c45785d70622264c373854a804b169c5ef83111749008641a897080171b6c35c85c90fe605ec28093910ef21bd2004c0250016002401e8059080e00840749499058a3bd4a3681df0e261a640a789eb11c2581c07b87c71b3236840478d8c81ef2384a4c8d771af235d4047c171011d03a6004800b00b2101c012803d0042275c36d87f30a9603a43e389d117963664982880b116217ac2e985d701be4a8c62d40e9880e1b6c3f9854b1b0635dc5df85d509ea19e2072c03d13ae01943e3879280cb46a46bb40218012002c02c8025007a0084a4c82c51dea51b40ef87130d32058c07b814f13d6037c0ad96070f8e0b0448b8d331a7617b418a84af02ae054c5348c9f023e048407480e500c9056ea4d8d111a1e0c5468640f782c6088c058816b003e056c07b416b9dea1c4c1629499007a02c405f808f134e39da0b1d46d0d323bd438982c5293200f428a960302c602c4137814f829e088a0b1c223003e056c04780f790c2058c277844a811f007c4f7814d0952023a010c02500422eb43e38bba804303dc010803d001200942f488b71016219c0bc87c7058205a40ce84f5012205aa0ced29f1ca905e6004803d004a343c27a81790317024406f4179807a19520b5c2b101bd008607b8025001200f4aed8519035605ac28a815529de2024406880b112a22c40bc879f0f8e17545a989a500422d4406f8507254619844f14179807a2bfa0b5c02501ee00240058059007a216c39a89f10a720e1406f85d3042e278c9359303245103de004800b00b20c5c35f8729053e1fca059c36905163e52051c03d1e52016c2be85d30bae175406f92a3139d016602c80258012002c18583bd119e07bc01280b30146002400583bd119e0c2caef802510aa13d40f7854b03ca1c9c40588b10bd6175c09840258146002401e800b0616577c0f780dd077a1a540f281a5119e0b3407b960f0176009488a811b2181028e01e800900160ef446780a2822300f44e940a395f600f4499409d807a5774567403b807a2db43e18b70804b03dc2be8cd70f86334a005c95d005e00241f2803d03de233c1b8803b07060e1400582910fea0b341f286db0bc6209c46493271271002e0178009059a009404e816b03de00ec00595a50986028c458880b0222025a051c5d30bd502760b585d30aa200bc00482cd03ca233c1c283a107ca07bc01d837100160bbc05186db2836140496088270dba50ec34c868109da038c7ed89390ebe212c2c887dd02e61c4c0c581d3013a05e438b84f7192d062ead28817243e202c47688af0f5a029c11a8c0a81471a2c1ba80a282f302740bc809100c105e62e988ab123a31420b5c02f00120b340f288cf070a002c0f7803d13862784262824929de2e3c40483e1243e3edc0b3c6db01c650ea0afc9850f8e1f34733400b8016257203cc9590f8e059a005c1ef001501866c58d8c80174b5c005803b0aae251c2f48553007a21a43a28009059601844ac8727101622c405380250c31018600482cb117500ee004812f06a60ee4165803d0e8a07944678825119623344d688f70b5a068c19a8fad1de6205c40591450f6e18dc007c0b109a1002e4ae800f001500062e187870db6506c280848b0dfa1a6435a93fd000211dc26d400b801200f4148800b005d009634586db1ee9003e00787bf177200ec01295ad0f7e002416683ad10e22024405921f1162029c01788cf070a079436d943b01c63c24a378c9c8077009400482cd07ca00f44668267119e0dc490f838503ca278478494d91f5a038c0b989d50566212c41a829e804b002416683e5004a01844d640258f861efc00482cd07ca16b4012803b00c3233c1b883850db6506c28086fd0a06229a01dc00905de00f4363880b1162029c01d851106ea1d1c0b5815f0db608c419f9460804b0024166803d119a0dc40f289e10db6506c4138503044a27543ad82e4801f174c00482cd007a003c06e95ad004a26b45678bcb1862272c60c88cf06e202fc1c286db10c2209ca1d807904e617ac88e910311620bfc30a4025ab5a174c00482cd004a00bc36d8061020313bc7ec84c280c315f42f58db512a23662012c5d3007a23345b88b8f137a2c5434f90350e26586c17c8218801f0024166802f119e0dc41c286db28361404413943b0a061b74080860b252d002601e802500121d1400786cd0d3a4da421e82ad0e2601843e38dfb0e2e2f7a030cbd10e2e375a007c03d00121d1400780610f8e05e415686bb054a13f4389946d0b4a)) (q (ReplayFast.packedGroup 6 0x418c40b88ed11263a6407685db035a147c39285b1114a187c34c848500b239ec2e580d51ff2132c0a6861680b3002424f849b1f8a1f8202ac00927c600960f8800919ca07c40048d470012009401d803d0f8a015465c82c5293251b49b48ca119521a6462a80bf291e053c41e8f8d193101561e485cd20c6205c98a946d054a20e434c80091a5a1dfc668403d8012352201dc00915f100960f78025001207c41628e96805f0524afe4025801200940f88c8f1d2e39ec5ac8ddb1fa6173440b883928da0a9434c8d7d0756228a012c00903e207bc74c4019830219fa005c3c5112e48ea004c019007a021402a900110d60024005805900be00943e3803b0e6e1dc41b785d10d32517406f85d3005e03946cc8da1062a3632017c03d00be00943e3808500aa400401d802f0e6e0dbca2e88470032174406f8091177500ee01e8055005e017c01280850012002c02c83ed003200ec02d80790b01017e0ef800a804b021402a800900160164800886b0032009439b87710d32017c0728d771b0635e41b785d528ba0c546ba405f810a015401287710d321cdc800886b005e006402f8bf9180a2fec05f85d506de517418a8bf680bf021402a8737200200bc00c836f0ba25174a51890d0af9009604280550012002c02c8019004a160202cc2ad0d7602dc165830c804b00bc01d84f50032028c004400b810a0154800802f0016006401e80250f8e1f3c6608ca727024e5c2e884f518b6062c5d24025801600640428055200200bc01e886519124e049cb85d109ea31340c58b988013021402a886b200200bc005800900be05042e980590f8e1f3c6608ca7195e4e049cb84f5004a15f462d405980aa05042e9800900be0214800802f001600644328c8927024e5c27a8c4d0afa2e6202ac05503be00bc03887c70012006404b808500aa017c203806707da00f402c80611c5601e627a84cd01c603840c540718012015402f80850032025c203803d00c2077c02c802f00ce384c27a92a30315018600489c100ab002c00c800918fa1f1c638402f810a006401e85e91e6201849c0821b272e1cdc3b8886b13ae1a6428a836f0ba2517406f85d3005e1f1c4de823a805f174c00c8519007a2d4c17c8b50804f1a641d289108017006401384ef005e13d401d800b06de0154800873728ba24343e3891680ab009c277802f09ea002c01d803d06de13dc00c861900f21a2c0f980cb28ba1e6406f843325c2227c3a8824f0ec60cf40af400b80760064004803d051e002c70987c71c55002e16284fd0d720c5c35f800b0e520e64a03403b803200242f48553012e4004038402f803200f42f488691e6201849c0821b02fe4e5c43585090ba20dbc06f80c90ea200ea013c1cf003200f42f4808500aa26dc04280552002009c00c8009007a01c42d4802f0b020ab435d82a529261cc4a36858f0622254c1b1402f8032021402a900100e221ac01385d700121f4c05f8363005e51b40d486990db2023c3e387cf07a60b0476e839d062a038ca318eb2811f0214017946d0d320154800886b0982009c0d4801900e202fc2eb836d062a57243418507088211e202ac085004e175c00c8009012e01542038067011e00bca3694990d3202743e38e2b1c5e02fc18a814f1c450276042802f28da1a640048019012e023ca4c8055080e019c01385d71c26385405f8315029e3842047c0090032025c0428055080e00f4162800a80cf0064004808e80b300640048be10f8e2faa02ac009010a009c1b1806700aa09449b4805880ab00241b180670032025c042802700aa1f1c06b895702d635aa04bc8530825019e0428019001213f4033808f9ad61f1c6b04067804e181440b880b010a0b1427e80670032002415e88b7038e1f1c5f040678012019c45b8488810b00644ae4027803200f42f488691e6201849c0821b02fe4e5c43589d72b22142428c83d90ba2009c06f40618032002401e87231659015600c80091c261f4c6b0403b87b200f401d402f807a4d2c00cc02f00c20dac187801900c2002402a805f02610186030802f0206006400481e5189602140f78b96810b00bc0f280190012577c6398c7d010a175407540858032002401e81e515a9018600c800903ca05ba00cc02f00c20dac187801880773eb40ba88172982202c49b40278bae17ac2a688b102ea26c200cc02f2bbe0184435805503de43641b5800906c605041de803d0032009ca4982ad0d760a94168873107fa0e34829831109de1c02013d0d9010a0af44fd88548033018402a836b005e07bc0048363077a577c01e801929260ab435d82d10e62052c1fe8399071a08dc829829880330184017805503de0274aef803b00120d8c1ee80190282175c01e8111199e202490f8fad03aa05cc0138b4b0f862d3a013c36b077a0684171802680c300bc047810303de0184004802f077a023c46783632bbe331c302881710161f4c45b8be2811f002407c406780121262030c02f001200f459e87c31672040c0f78009005e0ef401e8b3d0f862ce44678363160609041b883e10f3e577c59881ad157603741d880c1199e202490f885929b20b640b9806106321d643f789151656082c196832528fe08f48854061807a002401795df16622aec667880b1162203444a8809167a1f0c59c9551166616a43cf85d7035a147c2f582f90c1a) (q (ReplayFast.packedGroup 6 0xa4e0048ed4851f002476b428d80123b62144c0091d190a0e0048ee085030024772427b8012320213bc00918ed09c60048c8e84df002465c426b80123a5a133c0091cf509960048e6e84c7002474a42618012359212fc0091c49096e0048b36849f002470c4249801238ca11ec0091c6908ee0048e36846f00245874235801236b2118c00918a908be0048d92843f00246be421b8012367210cc0091b55085e0048cf684270024672420f80123342101c009178907ce0048bfe83bb002461541db801230220ecc0091825075e0048be483a7002456441cd801234d20e3c009176907160048d2c838700245c341af801237b20d4c00917b106860048dda833b0024701418b801232f20bdc0091d9505e60048ef082e30024777416f8012381a0b5c0091b5d05960048eaa82c7091c36b8ff082c31d244854123814a048ca9040538fae014c45a415f8f4a1e9c082415baaf645120abc157174e02fc5d84157817602f46664019851600620a9c3812751054614f891e829f00247788c2b1cc238dc3688ed8829700247778e6106ae38da05cc75b07ba101405c89f48293029c00481f7099105061208a0c826318241b482af0ec608cc32d8a0e823f00240668552822f06943cd4103820607c4454409180120242088c0091b11032600480c90f82287a081c0250ed627ac07c4101820231d438e8c7a82031c7c4ba40f983e2036a07bc6e11295035e25d941481a300247fa40c786b6031c8fa845f23b1031e23195d8816f43348d58117221d01e603c80090afd02ae0048c40810f00241008d1481030024691407980122d6458782bb1645002e0f7800a80cf019c69c871f19e9019e38e872119f500be0048d451a921d54682400b804a1dac03c83c5035e0204017800b08120b2c415821f0392034406388d90bc60cfc2ae94ca801700bc122808103e200943b58079078a18f403382cb010e02ac0ca817d112e002c477827b039a1a642c485870b4a159c004820d0596091436d844708ea55bc7f6838b0e221c4c05b80091a8e33dc1bd83a9060902de0048e191d2e39141d782db060902ae012876b0c7a248c05b4087878a0da40c481c307d21db4425841680cf00943b580810c7a00bc2e680b6805f02040ef8079078a00943b581af2b5248c4017876507de1024033818726564af4141828c80cf0024012876b00f200bc3b281f1010209dc0d783c503be48c41f780872ade1a1c93b84090e1a56a403380ab085e4fcc06b81a7038a03dc86b855d09ae58d481740f780120f6a06bc6870f1654b41358644815717dc21f913724fa11fa017c08103be48c4012876b00f20f140d7870f0c7a02ac0178189033606541f781cd0b1a0e7c3848794805f178c1e281af124615ac0e6859b0a521d64017408183e2020445440c98012397a02fc00916b2017c5c34091997632f2040c1df004a1dac03c85cd09f209dc30e856d0102024422480b78b2a3d1449440918b9a187413b83c507de178c48a83cf0ad502062b683690a9e02043368f45038621d4a3b8928811f3ecc082407983e201e2042c8df197d01e69b4855280cf1f6c361402583de007e004807903e2084c004801f03e2032200fc01f00f207c405b401f80f2007c0f887a901ad007e004801f00f207c404280b6803f01e40b287a90f46077c00f802500ce0b8c1b083c080cf002403c81f103be025c1778067011d009603c81f1012e0bbc01281af2456019c048407983e201e2074c783240d039607287bd0f8a3462072cd4f0f96346a03cc00901d22cdc03c80e51c1e07bc70c8e370f8238d49b481df1aca31dcab792212a15039600480e503de53b203cc00901d238cc03c8009051103a60f780e90f5222a2079c7a90aa503a607480eb8012351a074c009007a03a40ef8c4100123414004956f066903a606d80e59dea51b411187330d4e1a0415740e180123a6206dc03d01ab029c3e280cb80123512053c0091a2901c60048b88804b07c401240278f821f2c71d40258012009405381ef03be00240138071004a035406580d7a72e02da06ac009166e383c63b8e1907ae05d42ed80ed03b22074a2a8009166e03b40d68e351c6e1e7c19193691ac9009e0f781df001201c4012802702ca077405b80cb84260024064c05f16b102de004859e804f002470c9455001231dc59b8e1920c6205c41c82bf1c6a0b149b4946d1c4a009c6b240a79402084c5914071804a07bc038809d0147025c798409d80120a7204bc009042502460048b87011f21ac5ba40858c0e00242f9407983de3862038c00916b2084c70c406780ce00241098ae1170a0cac5a44067801238cc707832b18ed00960ef802480c31f043e58edc80ab002402f402583e2015491b802480bf1f045c4405583e207bc02a405b8012341202cc0091cb101560048025191e01540048ddb16b203b474c80591afa0af402d8e4506d209041ee81ad075e1e7483187e9102e206c73d88ed108614042e592c90d92017c25e869905ee22949298e850702119202fc83904820af41d780b104ca1a64a03405b87ba06b41d7879d02ea0b6c3ad80f3243a205c40d88190fb2210c29682930ff9016600483c51d32376c076906310361fec02c8e850f0a11947e28009016239ec3f0811d09de13cc0418e6f0d1644dc24184430882108c44b84750e56058202cc0091bb6) (ReplayFast.packedGroup 6 0x7d401d414b812e052c093829b11a20a720a5c27711a2097a064c79929fe25f2046c03b005e1ea404b81dd03ca0384064814f07ce05ac04692d502dd02360ee803b01c20f9c0b582bf02d2219c40586c51f3a02320a4c775000200bc3d481e50aa50006000812d03b90006000812d0315000600082b5025b1ef40174001861a0c3c3ba803b012e00bc3d487bd05b2154c0a581a305b61c7c1408149029a1c7c314828d076a1e7401d8775012e0004094817b017a45144d99035101220340b586992872213c1dc82d1047e0582094c5230b8204b499c40018a4605bc07d86db000200ec0bd80bd206a1a6434f816b025212ca0b0c27d041a51c20a4c3ad060d050e1b7909c824f53bc92188a48213140444d4061870a0e0c1f285dd07c2487c47c81d51e1205cc071834d274e50ea013c109004e0c54030872501f230b4a778809243e049c7048fd31de5049e28594ef1012487c36d8ef31e12038c4ca4061821224940308eda804f38e40848027124904260fc8314814705bc3de819c80e3180c294868d0212050a02cc1890ece0bac9748160805f03ac0a4810700b2025c01783c70d76002c03882d104b2587c4ff838d07fa1c4c1a981c7042e0c8ca9f81cc80e3052408380eb00b2025c017800b017e028c15c8071048a27fa05fc0bf049e0e9c0eb40bf87460eb40f940a3829203ac02c8097020e00bc0058311042e016c0e281c7014e049c21c402f8146025c10b820f064607141d580bf03b207bc01781e50d2a00f40558313042500be0e383bd00b60c8c10b835306e2032c0f283310156073421c83d90b8a2024a3f87b3243e214401e802f0d661cbc1998fd31e120e6411294790425028e04b82b9042e083c191805b038a0eac05f81d901f609041eb834f036e51b40518699035a20dc01e434f841e09040e283ab00b607940e383d70156426421c41c383de040a02cc0eb0292041caef8103029203ac02c95df20f50166aef8107012e040c0e18059062e1c4c0e38217039a195c02d4059abbe025c18881072c2a00841b980590ede034c06891af25560b5a0e1d5df014d030608380c082930cf40a481c2867b033401d40d181a2029a060c183018208ba04ec09d049d06e60d583a3017606e219cc7bd02d50cde01081fc85e7040c0fe4289ab3e0a2419b90e280cf019c1798d4a860b30b43908c1c85f316fc06642f38f52019c69b872519f10b7e11e82d984761ef412442b18042037a0ecc1070206074c05381c705822ebc1ea803c83a7074c04b810702064a7c18841d3892e094408380970206037405f830b05ae084c79c81d3049e0f440ec41d3814e084c120830b017e125c128810701ba0b5c79c83d103a5076610b8241014e074e50681c68183076416c80c103a5076605f80bb03b1021e128808713790a3e357855e850b39fc3de8e8080cb060c03280bb17f1099e3e08ace84b71f0460642378b764c4a0dec1bd03420f7c07041bd87aa0f440b741a98d021a1c0af4183817a02fc07f4179857a083a088c79f0f3a05e206dca01035253bc14a402183ce008203cc0790b660a72010c1e50042036a046c1dd260a05ea03cc3a7260a06f412f8155053901c6185803a80ab034c0464033aa4224ba010d2a30eb2079c02a809703be0cf40c1891503c64a8c0f285e5036201c429c848d25d21d7441a802108ea190403c80330b4a0a1411b8111043d08de04b949d101e202c41d8867046e068413387f104d508de18280c907e901c695181e703ca01540f1809706220d3a02fc299051a1f04147405580aa4a8c3ac405583ce078c0f282df05f2017c158853900a9017e95181e303ce077c0e981ab05e601c40f282df00be174412d8a0b0cae0ce411b405f83ce078c0f2805e80ab01540e1433d867a060c0f385e525d20dbc1b4835303c64a8c0f2834f83be00ec053805b038e085c0e6830b29de049e9198126867b4a8c1b7836903ca079c0ef8353014e084c0e38323007a06ac2a2820f0c9222a219dc7c1029d0ab635d8fcf055a1ca423a839914290cde22b90ea8513118c1cd42718eae1a42114c1fd019a173a101c04f26f904e609c90d483c343548db845b237d0406ace893c81ff03fc5e4869b040503fe07f8bbf0f822f2a07fc1f9040503ee16682128147071c0f080aa810b040404240878c9602ec60c402d8366165c2ce81b5005a236403d8568803f100c44c826b01c203bc16f88290512007c0f983b50b72021c05183eb03024094a9580fb06be03fc13985790616020c0218565017a08a413340a383e60ed41388f09102e202c21c86c51f3a099a043c0e32a5609c407681a1048a0fa416593168013021c0518008810f0b7c04b8086865b18d431d86fe8653102448982b6864b138437e42e7899e168a170c2e706de428a142c2e103e61f040ee414983ea0522015c02b0eb10806336828480130024100432380120dea18cc0090aa9033600480cc862b00242694311801255ba187c0092ac10c360049548861700247e2430580123f5a17cc00916910bce0048b2285df00246ac42ed801231a2172c0091c090b8e0048ec885c3002461442df80122d6216ec0091d8d0b660048b6a85a700246e542c98012394a162c0091c990b0e0048e448577002472e42b580123982158c00916e90a760048eb885370024654429980123a1214ac0091be9)))) (q (q (ReplayFast.packedGroup 6 0x15bc07180ed0b7e20c436d81c884eb0b04669945304cb35343e08d4a836706d40d9809480a30124028425f889e107212dc44f08350966227843a81031184040424d89e60202122c45f0101090622e808084671164040422588ae0202111c455010108862298080841b114404041d588c60202098c5ff026101560ea8054810f192c0434101a82a0402011c0230a55040e083810283db467448c41c383da070a103c021118107ae0af847083c307843e287cb1da1078676787c11d9907260e487c50f8238220e4ce0b0f9638320b4d16702d2440209cc081027214ec0f0415b8eba244a05bc0b702b642f20a9c1c901b9021e0438d98825f04bc0a941dd99ae076e3e28cd283af33341608d0e82ab34445d6815519dd07560f580cc818f031c2418080800f001c9419401096a4312007c00f05c9074e36d86ea839b1a2c14741a38d6a08240af954e82cb05945c78b8b0f8a2d720b2c165171a1f045ad41658f7a1f2c5af415b8236045488d40f381e600ba064c4810512020205cc0970075028e20880818102068c73a81a30102099433a80810346099405181e7190d028e04080a327b6068c040869b04c9028e04081a3014639b405c80191ce502e605c81a301021a4c13240b9839a02e40d1808104ca074c5a8858b0b7a17bc73488d1228a374c404921f1e12038c36d8f72814702040d181d316a2028c40b8fd31e12374c07181a30102220413240a38102068c73580c90146073405c81d316a216cc132880b293a35d40b281cd03460204405893b077e0d840e98b5104ca02e442b8e73244e1b140a685f5273e500435e851325e5032628f85dd039a02e404081a303a62d440e782652afa1d6c7d6817513ea0cac70888190d9203243ef88570ab639cc21b847d02b5074e0d1930a810307e404041cd83de068c0f882648347068c69441af88ce0c720d1c1a30f82349a0d1c0190f8a0322074c1a30eee03a20d1d2050efa483a0c7c7950e0e1e620b2c0c90f8a4f6ca298d74819305940648e7082cb07e40b2415b9cd2056c643418b8b1258aa0bfc5df0e85058634988bf1061054e55d818317c5052e0aa812f890e4daa00cc7a900321a6c01740b38306303c05d8d8e803302cc35386b3055e00642df80b30dda1a04105962b0dbd006600c836701661acc353828b29f6555200cc019019a040a00cc0cd03fa02cc35d80cd0d720da435386b307d6060400c884b041608cc16b815281670da40a5812f01663f3c0d182a50b163ecc082868104e904be0b0814b059e033417c851b271e496c37a878f031d02ce0d18161029604bcaef86bf262a0e0c1c0838527be02cc082412f831605fc0d78733051604bc1b38798825f51b40e6925b0b7e05fc0d181af0e6604140a5818b0dea05840e982d7025e08cc26b84a283a7041405983eb03f907360bf81a3035e1ccc082816107060e041de80b381660b5a0d7c18b06d21e6a0bfc14b035e162c34b824d02c20b5c42d814b035e162c34b824d071a0e4ca3685bf007603042d2860903161bd427780dd02c20ae40bf80fb06ce07940e6910329d2065411c8348839b085c0e38155085603b414d41af829618b492d418b83460584a36814b0d0e1bcc3408105035e0b5c0c584730b7e1a5c2c985f0835f1a1c34081a3020a05840a5947f2c3e0b341fc83670b161e243c883930d2d068e39486df0b121eba0c5c2d707d2093434b858b0f5e496c3c7878907060d340c081fc82c351b40a595550dee0ab40b0818b019a054a0c5c6810d0e052c18b93150e520e1438d41618296142c37d415381ba00ec06880c106d2443c10781d30389052e3d481530d36033401781610d161a0437086e90446216caaa814b055a062a0a5c1610f521a6c0178317262a1e3c0a5818f8f120e0c1c08790831700ec068853b01ba03048889113222e12840e241618f521a6c01783690f364b840b04169894e12948af415382a61ca40b0c7330731054e371946d0f52587c9c780cd005e1364a9581fc82971ccc103412f8d021d8c36c82330cdd03260b283f10d364f6a05cc1db01721a6c60540b983b6096c0fc8bf68147028c71f81f90589028e72880a30d360b12051c7c11c9d0146218961d085d003e3ba80a280170ef44124001829e07bc08380b902c2025c00583b905a2209401781e50002003c1b888cf063605bc176838b071a052c064883500a250fc0a9804d0441014608387a90d7a10240d7815b0521003e04b800b07720b44412802f03ca09bc124819d02e204bc2ee8353066a0a0c02888090e4e1b1400782dc82c30ee4168882503ca0b4c4678001057502e6005810707720b44412802f03ca000405c827b05760ad47e988d10636205c164880b0d7a1b1405881528173041c0f283b905a22094000802f00160ed404b87a90f3a02ac10b80cb007a02e418d814b11a20a441c78391031e0712005c14f020e025c00581c682970ee41688825005e07940db81f50076000404b816902c2092413b88cf0636052c5004169836e07941dc82d1104a07d4000803b005e0a4c14d88cf06360a540a5c38d02961e5a0b0c3b905a2209401783b503ca53bc09381550e4a20244068699243e213c0b08371119e50fc106830905b609ec7e982d282c353bc404921f057609bc16d8fd32a7e22e40ce414b87720b44412802f03ca1a6435e814b029f) (ReplayFast.packedGroup 6 0xcc045802315d256a4016868b0dd61adc34988ff2ad900b62f0876f124210fc016820702c6137433186d303d623fc0cc847a8047012c0118061011600e415c81a500b9012e15c80330046018401c804b09c21baa025d1370071008e04580330006018401c82b90ede177c03780fd087e008c4a68a07009e544c123819b02fa23640ca804b016e4a44212831d232a019c06282fb22d1008e04d80230129013e3b7843f0bbe25345038247009e2362037c76f00de01dc03d894d048d022e0308505007100ce00180610072041c28291b9034a0664a5485050572271c57480a90edd000e03080390116000c28280b28007000c07e80610072141404581f1033a041c15c81990336032c06f805d04e2028c08780328197178428288d9087e4b74503932509c614a4213829e8007022c030819d0072041c28b80cb0006062c96e40cb8072018428b808b016706648dc40a3a18643a408a912a8117041c03080391ed2037c28282b90146044cac091fd034a022c13840a3820e018401c8f6901be178428282b9014609c42a186750d161bac0e6879909c206948dc40a380c200e4282915723fa028c08c91308147043c0518061007214140838f6901be07c4091827121e6046c8fe40a380c2178401c810703e2067415c854303a652f2025c0611e5e044c277806103e2012c05180b302464522059c04b02324472051c06103e2067401c8107057246e401980b68097012c27780392372041c0ce806103e2028c019d5330c564adc052804f0066281c0c9404b81660674030959b0072012c2bb80e4816700e403084ef0572022e04580a98d161baca2e87990d6e0b1c067408b8072041c15c805d15d101f63e08cd680e3111c0d1405d80321bac345945d1336228436a91f125c201f4206955c809b03941328d16809701840f88d1703922eda01cc039019601840ce81070572012c02680a900ba09342f0808b00ea4d9cacb865f232649d40eb894f04fe11d435580708117041c077938c80bb01340548125034a012c01c806103e2067408380b30316067c0cc805d01164e340b080d98db64fca02ec68703521a043ba82b900ba041c9b3822d2b2e177c014817f232a056c3c4847502ae443488d9107225214bc4b9835c816702a40d2804d009600e403080cb03e2041c15c80d9260e01d4acb865f290249d434686750c6618c44a793a504ae019c07f912922d2052c05940d98152012c030819d020e0364077d3f30db6562c34940d9a71a0182054c04b00720ae44bc80a382360464860404d809600e415c804d0c9a0c94064404d809600e415c80a3009a02a487d81190d9d02a615c83248147012c01c819d020e0ae402680d926b64fca026c11302164492025c50b00c100e6030850b0152041c03081f1033a043ca5e82b901ba4adc027804d01de031ca79804b0db600e2025c061020e067405480cb03e2043c2f080ef01ba52f495b804f00960ae406394f30be216fc2d2818b2716038c05886990c621b84923958b02c20e2c1e6865f056e1a34a0984090652242c0b9871301462eb481a8d188147028c40b81d1172230e46228c3f0da230da051c80b110e574c5d88bb3049a028c256410f9e5e0182077c043227902a603081f1020e02a4021809f0c5601d427d40d9a29e453411291508153018406581f1033a03bc089810f020e0ae42858f111e263cbc05490dd138e56240768675051a028c66f40a98c56013ca0a80d9051e02a411b40ef80c2432408d850b229d032e0fc8061853607bc083806101de052406540ef81de0afc030802f053600041b8825481df0a6c00081790425018607782bd057e0ae414d81ef0016084c0e380eb1f2e2024030803c81df0ae414d819d03de002c077814d000208c407f8235244e202490f82af05de05ac030c365057201843de89e5019503be0778151019604b401e4131826208620a8c29b01de0ae400580cb03ba03aa098c339046903be13182bf020e02e414d800105720dc400c81ef058a2794156838307420e141098131030a071c164826102d6018440484390d8a53bc11780b10436140c077861b0ac60c0c21484b502a10b2615c8f97007a018440442c584c6084c017829b03de0dc415f800104ab233c1c281c7041e16e4186879d020e02e415c80bb1f2e0c8c01e880b13520b1412a875129f240d2162c5dd11fa205c3dd89f31e110afe0ce80aa855f3f4c0b54263853600040bc41f383e6098c50c8298855b08d415e82e50d2a03aa14ec0cb03bb1ef401e4025804a1daa033c067053a077468887211a2d0776a2982c103b90a7667782c128a6331a14dc107033a0bca14ac1070527040c0fe428f8bc20a3c9af937a851f17843a79379250d0a3668882bf19c106760f381e5051a0c2a007c00f03390a360f3828c84e309c4683875b1a990a360f292d501a10a260c5808a85030b54140828383f200ea140c1f901f70794168820f050202ac07d80ed03de0a0ca5c81c68507487c784803c85030714aef80ea838b07940f781c505a207e407d81c7041e02ac01e85b7299e52720e2c1f9038909f63cd8799019e1bf213dc29b04f607e4645427b84f632b400c827d195509ee3d4827b195d09f63e28cae84f71f046564277876a0ecc07f42758bc200ea067c705019d07260418275039215dc79781e083930e9c05e85b70aca)) (q (ReplayFast.packedGroup 6 0x16f4000402380463ea201ec7bd192500e6000843f016900be2828000801f15bc000c00f0002053a00fc8e700224df2007c001067a22a2000c01f03ca00e4000802f001e0164075403980020a72017c1b700ed0006000803b0071000601c8021003e03ec055805f00020f9436d88ad070a233a000c02f038600e401080ab007a17740e385b90002083c02e82128073007c0f28019020e0a4401c804f0d9202ac02d89f50079013e042801f01f6000404b821d0df61a6401c802f0032041c148801f0002025c07d806103de46340e382770156016c2dc830d05ea05d47d69619102e202c4768f970f5a0c041304039803e000404b80fb020e0f8c4f2836700c207bc01c838300f202ac01e805f00f606649d8804f00de030203dc6fb13ca0d9c03d882700fe07ec17b81a7285a01f203fc347238e1ee48e1407b8df61bf44f2838306ce0f8c03d88d5069601fc17b807d09ce56a490d407b86860fec2734079803e03ec0008097020e00e40f7806106ce279436d86d70da601e403d8297047257dc326808580be02aa03dc9e507060d9c1f188d5069601fc145883502721a1c28088c480f30664b1380f0801f00bc3d4879d003e000404b80fb020e071c187814904ee16e41378249043205c415d830d293a177416d88090fc601741bf921f001e08fc0b38f0880b301e400f40018002007a02ac50702d9007e02a8295003e03ca02ac0a7020e01540e7829280ab016402a802f0032041c3e080910112077c046405980aa00bc04b80fe80ab007c14a403b91f60022005c0ad014a4982004c0090a16002a015c1e1050a39f2005c009001607e479785e3011e17c2005c1f70013062400481a5001600ec015809300aa067c099812b031a090c4309477071a04d202ac02b0bc60e4c1748243092603d4a33813709ca51ac1a18054807707d41f1800b001206942f18189017200ec41487650fea248c1348395031d00ee01d807b00160394005807b0172178c02c8009033e00ec03081ef0002069409482df01ba030488790ff05f60bfc8c69539223101ee054828100570084179400b8042033401d82930502033401d802100160a4a004c5e30312002441483690fca1d940ad8915124609a40fd856b0f2a034c2ce802b0e0d0026010800906ca070c08f81fc80130024a7b87690312148c21085e3289200840d38273036a12440428493036a070c0d3803b03fa0a0403083e30002209446a83850712213429e80dd00fa135ca3b40098042062400481a70386071c06d803b01aa07f405c828100f601840008315104a072c09880bb2231036e066808583ea154a004c365023e0022013c191004e0212033c067032103160628f1481ab00ec00480fb0172002c3a440d38416496a05fc0bf05062d4c3e28b70817f2db405f801916dd02fe5b882830f822d4a04ec2c704f9017e285805f00ef070c0e3405f8a1a142c280807700be02743d4879d0076000404b8061035a13bc0db83b50182037444e86c5009e038c076880905be003c36d943b047e02fc186814910b20b6c15d40bfa8760e14412409d805e002c075405f8a16017a03bc5010a1a142c01d81c500bf073c28682f280ab153c2a9401f83ca007c06a801f0aa601dc02f81df00761714152816b036207640bd8055062d01de0f4811f003f079403b805f03c6007c00c92d880ef017c0f180b91292009405f81c7007601841b48019022240940de809d018201dc11e823504d60b940a082e2813b409402f81e306d206c42f385010faa140ca034077837a01840c083eb0b721b14404884100ee1f040d0821f01ce102a03bc6c51016219c407883b0b7206f411d80e102de05ac1fa82f10815017e02f807680f303ec005405f820e0794004c0b90076040c0e38009005e01e402f829905860b6c188924e80f303fc017405f801200bc3d480b90076040c19d4009817200ec08182f301f2027400481f30561002617980b90076018408180bf01de03e404e8009037a071c1fa886710164c1403c80db29de06e402f80d3043503fe11d87c1049d03e600c88a881df409417940e580c2025c18a886e81a31d248f6408985861f0415a406d80da0222067d1d521ca088c8f140cb83aa026c29d9200818b41dc0ea908a816f286c66140b3a1da08cc8f440a983ee0c62051c30517d102068ed80812401026e12291da811f026c04787650312248a04dc5bb0b8e0cda047c0f9004208a42df804c811709340b2407da36646ec12290d480f70a04005407783c600ea037c84b069a042417b832d098d0176509949c809f041c00083710172443c0f281ef00323ce407580ab042e083c0e385b90d8a00f440483e1243e089c7e98f09047e059c10940398032141c34580392c360fdc37e82c706ea033a01cc5070d160dc4b0d86ff058e09f441a81c080671a3c439402d856e023a011c19d020e2b4401c80d1005a07c407f8d830066008c574850b0db6012c40491451e5e075a025c5df243e220c784403981a200cc2ef802d004606740838ad115d2346c0f88bad1f2e202490f8f0901c6142c36d882e806700b4011819d020e2b440688ae90066346c0f88bad11ba3e5a019c10701a200b40118d8315d20ae43de88c71afd00b601182c100f9008e01682c1004500b6068869b1a31008e66b8cd50032076a001c039020e0ae40ce80610006) (q (ReplayFast.packedGroup 6 0x70c03b894b012600240099521006e00340d2819900d2000401c80051296024c00480771fe2565c0e180132a42008c0378037017e000c0cf80eb002a470c88a918d0422470200ac04500ee06644a58ff100ea027c00a9597001206940e1806100de01fc02c80c1012216342c7861327e60a8415381af05960f2c4bb4023806e003412092012406465c108912c801b24ac6814005807200040348199033e070c030806f00ee01fc07b815b0a9e03bc03f808f008a03ac21f86db0732138400995970d0e191439d9521000a1c4c01b804b017e03b46f98df10f823752002d1412266453c8a99151007e128432786228003066413c800900020a5ca54819904f200bc0044001833e066413c818d0012025405081b3064201a40d28551000245b48e89189007e0514002846d0ada47ac335806b008d00162a8803923f2482431384a104b621b4400817700c601ac8aa91eb08de0012000c19904f2002421f8000800b080437c4001833209e40cf818d001202540d9832100e601a407581a5038601bc03b85510ada57e443d875125f219ac1a283410ece14742cc859b001a000400291cb22ba01ac328814525c60962006c24b09720acc13680dd00be082406d4001849602941518001221245e401194190d42019c3a4918a800b092c0508073000a018c035914d014a0a8c0009123236e008ca0c86a100ce0342002c321008e458c328825910f221f492c927b063e05dc0068005028e01b48ac862f1e56097c24b85af010e45bc29b9349112218e4381803322d5021e8ac871305fa0c7410a825101ba04bc881406d902a04ea023c03f028a05dc401831f0ffe14fc43e81590bf607fc12c9191008e47b2034c199034a067c2a891c922fa45840a2809900d209e4004806d23a6021c03591dd02ee194418f887d04b1021e0348297010d01b60cc806904f210fc0044069833206948e48099033e45848be814500c201dc2a891a100d205dc403831f106621f44fe806d010e11bc9f98287045501b62a8806d23a502668be8321064e09e48d04087a29601dc0438043013202e403a843f013d02e60cc8f7c8133010c0cf9161033245f40d291c90aa20aac8e98099100a468204cc07700e6137a043c0772242021c02e91d4810f13bc0868039098e021601b80be80e32bf4032c7c115fd013e3e08d08803710fc0cc95f90b12025a009c0130036027a025cc7304f6322463f8657173500ee01d865f0d1a0024490804b03360302025d3a5032a030201dc04f00764e940cd80ee8077013c02580410076019432e868c80cb01fc032403b808a057403f8683048e057c0cd8199030e11ec01d806581a6159a01dc07f0ac2184c18e941100764a42027c19501dd012e0c480ee8077013c0da9238807301c403780770d32070c03f80450076066405c86ef00b2023c06080ef0b4a19a401c83290f361c4c0258afd04ee1eb447a80650fc640d449a87c1010d01961338abe809700ec0cf80b9065e01c437780390f3602140758045033201fc0ad955d0132057431c871300b2023c03b80c101de19a419481530b4a1b9415c806100de1a640e1806501f2060c07a87f70ff2202c00e8c3100962e8a07ccc17194a3b44501804b1011019613b87ad11e61fec07a80f9206a021c3e0806481f32fe43e08c1881eb020c0c18121023a09340718495012900e603f80b900760664060808f065e1bbc0cf808501d60114038806100de01dc34c81c301f60c7407a80ff0072009c7138e3929d62f9a01cd2bf01f238a401c824c81f31f2c08140f5808a01bc03b8165008a00ec0cf80b9065e01c404280eb0332030407d831d00fe023c377806100ee00e407a80270e424afc38f824d1d7902e601d819f010a0664038806f00ee070c07c80ef08de002405c41039c262494a758be081ff2ce459d87cb165902e602280eb0182184c077813f0d320c7407f8003017103fe18e918d01fe456c8d640ff99f633f43e08cee81f301c407c80f681f718e492e40f98f3618e404e40eb8a4603aa07bc04500de013207ad1fb240a09048ef4085807601fc024863b010a016201dc03b01ea010403f808f2b3903d601d807f2a5e1b84234958b00b102e655a8afd15da049c57b403b80e201bc03b80c70dde02e401d868b00fa000c06283f315e103168e791c9048a436a05cc0c5018e1bbc03780b90012000c03e40f38e92249407840c5808a01bc03b816480e3066c03880f7034a54bc038c1a501e6010406380c5019201fcace84bf096e01c2079c19b0c621e3406040a38f8a028c7338edf0c5238f2078d1fb21e209148ef400b801647548e9822523b1002e00591e3044247d2005c20d0482479a000c00b0001019e033800080a3014400040ef85120002075d38b0001039e14780008097012c00040e5a71a0002070c577000100a6014800081b74e1c00040d58d4a0002069c18b000101160228000819b08dc00040c182fe000205dc8230001014e02980008173281c00040b589f60002056d38f000102ae1028000815319d4000404180820002053c8210001025e349800081274bcc000409190620002047c54300010236797800081131894000408591fe000203fc5df000101ee2f0800080f316ec000407783ee0002037c1f9000101860f3800080bf143c000405d8a16000202dc4ff000101662f88000809f) (ReplayFast.packedGroup 6 0x1bc00b8009038601840058019001a02a4046800106a60da41b780070db607b40018011076a00148a29227018634aa002c8091016487c433800507ea257a003c00700161a2c2838001034a031c046800f0152006403080170012041ca3786f526ba18ec94595a900260b2c30840018016001c04680a9001a1a2c03780170012070c083850728ba1e64970897b0e2619a4000863f073211d437a8699005640d40084001800e002c283868b090606640cf8083011a02a44bd87990cd25174007858b001a034c030806f002e00240e18107000247c49ba8095002a18e482b80550db6138415c82d7015e02c400893e700361f0467580ed188d006e61d80ed19b500560058007011a02a4283868b12f61e6433492e1001e005c004810700de02741cc847526ba03f416b401380160dbc1b48007034a006428380010e9a20fc2af401197761f045d6400d801600640e18bb9011a005c004800b0032003405e8d30801b0234003800b0d16006400b80090a0e01bc00a80131cfe16dc006881710161c9c21c81bb003a38741d0814d028618841b782e112f61e643348474801b004400b800920c6008478480e30019004e00a808d0022002c00c801700120f4c6988a091012487c8318fb7002633a200ac00b0032070c5dc401180c2002c00c8c4480170184003806f0036002c0088c9501c200f2008c08d0016006c003806f002e0024008801f002e0084004801501c603b4006c00700de03840068dde802b0f8400b87530bb6001c283806f1e12206440e87df120219dc36480e1014e0054744843704a50086003806f01c23a7a00fc5db035a070c08387bd2b763a0400f80a71d15007e362880d112a20242dc879d0a3e1c7442f849d20690046005800700de070c00d8c050f7a0384601400b8036018403780170012070c6488e9d18020f840058e9b076a16e400f8f97228a06fc6bf8e7d0162004200fc06f00c2324400b80091012487c8318fb70026377200dc00701c2006c3e282648037005c00f80211c16006c1e980231012487c0098fb680473bcc00380170012070c617850712361b147cb80d5016222f46d94021800e005c00481c3003e3bcc617801b0bb6141c38c90731b66205c405891b0d8a035435e88d2803f1f2c6a7401b80c200b200bc00100de01dc06f400980ee002c0048afc8027038c006c6db01210026032808d00de2d7c003806f04ea00040128abf017e002c28385d9001a1a2c03080ab00b22b5c5aa83e10a3e00241b4945d0f321c4c3a8801311fa205c33b888b1e11004e1da81ab0b6a004a004cad707c22cfc004825c8027202c476861f037e127c3d6400d8f7a2d6a005c0e1000f01740034009801205d400d4009967e2d343e08b4e800f00040048007003e0694006800b06a21e62006c00700c201dc000936701ca036400a4007800e000400b800d00ee13b4046801301221ba4370864d0109005e00080c9018e004e046809700f221da008c6bd01110036009808d00450026037807b01760132003c08d000e010c03b8001004a18ac09180e6800f001c046801304060322003c00100ee009404680770c56113447385ff2be6031c091804301cd000603f808f0386005c0008029085a0ffc29d8007001a002449080e8800f00a4000801707fe5674056800d00ee001c4a1810105020132003c017000200341ff959d015a505403b805d00de0044892400180ba001c00080c6800f005c03b805d008a00e40e1802100520034037803b0e920024000800701e603c401387ab014500a602e8040801b006403b800d050601c4578400d8002005c014805d007201bc05481c30032002400680c9018e1bd41ff941509c21e6c1b794dd049a2ec46798d0f1a0634ac3688d30801b025c00b800900de000c02e898d0002162c0148039004202a403f81c300ee1a1c29d807d001a1ba43ae815b282602447a2819b032a1e54389802f1e3e50a416595a8805f017406280e3000601f403b802f0832000c0198035049a1dec018919505f62eaa01acbb119e6340c32b8d2a8067343c0aa8031849a05a2017c33f0596037402b402d816e1f043e58cc0802f01fc047850700024d8c01686890a0e0104030807708d210d40728017002900b600091648057055c7d4401f811a012409e937d08621ce408b401b95ae2b943e08ae6802f1b6cad44007800e017400b823323ed001e003805d0166479200bc00700ba02cc873400d8dd2003401682d6800f01748768007048a47da008c08b0055001e046800700224284826863508ed004602e8011002e026c8eb40178022001c84880170036033429d80cb23fd006e00f9200802f162c00d4011800e424487090f51e3a18d4046842d086201e400888e700fe00bc9894007a1da00cc0ea807723ee001c47591a709ae016c26a91532506482401291990f4220b4419927b006a4b7c154803104a20374897400783aa47dc849909100fe001c03c852305cd001e03f9091000e466406b912f09ae016c029915307fe45ac0188017241500ce3388080805f133c02c4023815214ea00dc07b00b10056ac580968027033c00990df041a438a009c0cf046609148e9400d820a0a7c0cb40059a16013c67f4001800201dc0028049033e006c028913d01690016024807508d6027a000c05d000a00e40008199034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35546 : (runProg 6 (evenMask 217) (s35546,get4 s35546 0) p35546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h64 h76 h80 h84 h103 h108 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z6442,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4402,(R (R Z7818 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5145,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R Z5576 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3651,Z6612,(R u65 Z130 65)⟩,⟨Z1145,(R Z4620 u127 127),Z1145,Z1145⟩,⟨(R Z1869 u108 108),Z5253,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2659 120),(R Z5724 u127 127),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,Z6909,(R u103 Z345 103)⟩,⟨Z1327,Z4799,Z1327,Z1327⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z5353 u20 20) u84 84),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u49 Z2895 49),Z5974,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z544 76),Z4215,Z7364,(R u76 Z544 76)⟩,⟨(R u93 Z1484 93),Z4892,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5462,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3061,(R (R Z6142 u44 44) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z6480,(R u65 Z27 65)⟩,⟨(R Z933 u84 84),(R Z4466 u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,Z5178,Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z5608,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3724,Z6656,Z194⟩,⟨Z1177,Z4722,Z1177,Z1177⟩,⟨Z1936,Z5280,Z1936,Z1936⟩,⟨(R Z2755 u56 56),Z5759,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z3996,(R (R Z6994 u44 44) u108 108),(R Z379 u16 16)⟩,⟨Z1360,Z4820,Z1360,Z1360⟩,⟨(R u45 Z2090 45),(R (R Z5376 u20 20) u84 84),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2962,Z6016,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4270 u20 20) u84 84),(R (R Z7590 u44 44) u108 108),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1500,Z5070,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R Z5493 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6200,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R (R Z6542 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4531,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),(R (R Z5203 u20 20) u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),Z5654,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3794,(R (R Z6724 u44 44) u108 108),Z267⟩,⟨Z1215,Z4758,Z1215,Z1215⟩,⟨Z1969,(R Z5311 u127 127),Z1969,Z1969⟩,⟨Z2778,Z5802,Z2778,Z2778⟩⟩,⟨⟨Z398,Z4038,(R (R Z7100 u44 44) u108 108),Z398⟩,⟨Z1401,Z4839,Z1401,Z1401⟩,⟨Z2180,(R (R Z5406 u20 20) u84 84),Z2180,Z2180⟩,⟨Z2990,Z6062,Z2990,Z2990⟩⟩,⟨⟨Z696,Z4314,(R (R Z7668 u44 44) u108 108),Z696⟩,⟨(R u93 Z1532 93),Z5093,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z5516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3268 64),Z6272,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R (R Z6576 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1117,Z4571,Z1117,Z1117⟩,⟨Z1834,Z5225,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z5701 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z299,Z3843,Z6843,Z299⟩,⟨(R u29 Z1267 29),Z4779,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),(R (R Z5333 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2867 120),Z5854,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z492,Z4142,(R (R Z7250 u44 44) u108 108),Z492⟩,⟨(R u76 Z1442 76),Z4865,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2231,Z5432,Z2231,Z2231⟩,⟨Z3033,Z6086,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z806 80),Z4358,(R (R Z7752 u44 44) u108 108),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),Z5116,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5541 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3335,Z6410,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z6456,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4414,(R (R Z7823 u44 44) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5152,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z5584,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3675,Z6624,(R Z163 u12 12)⟩,⟨Z1151,(R Z4671 u127 127),Z1151,Z1151⟩,⟨(R u45 Z1880 45),Z5259,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2666 120),Z5736,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z354,Z3892,(R (R Z6925 u44 44) u108 108),Z354⟩,⟨Z1332,Z4804,Z1332,Z1332⟩,⟨(R u103 Z2063 103),(R (R Z5361 u20 20) u84 84),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u113 Z2928 113),Z5990,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z548 76),Z4235,(R (R Z7379 u44 44) u108 108),(R u76 Z548 76)⟩,⟨(R u93 Z1488 93),(R Z4897 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z5468,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,Z6150,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z6500,(R u65 Z31 65)⟩,⟨Z954,Z4495,Z954,Z954⟩,⟨Z1755,Z5185,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z5623,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,Z6666,(R u65 Z227 65)⟩,⟨Z1186,(R Z4727 u127 127),Z1186,Z1186⟩,⟨Z1945,Z5293,Z1945,Z1945⟩,⟨(R u120 Z2763 120),(R Z5778 u127 127),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z383,Z4007,Z7013,Z383⟩,⟨Z1369,(R Z4825 u127 127),Z1369,Z1369⟩,⟨(R u109 Z2121 109),(R (R (R Z5381 u20 20) u84 84) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2973,Z6030,Z2973,Z2973⟩⟩,⟨⟨Z618,(R (R Z4280 u20 20) u84 84),(R (R Z7614 u44 44) u108 108),Z618⟩,⟨(R u29 Z1504 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R Z5498 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z6210,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,Z6548,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4541,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1809 103),Z5208,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),Z5661,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3810,(R (R Z6741 u44 44) u108 108),Z282⟩,⟨Z1229,Z4763,Z1229,Z1229⟩,⟨Z1974,(R (R Z5316 u20 20) u84 84),Z1974,Z1974⟩,⟨Z2787,Z5809,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R (R Z7121 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1407,Z4844,Z1407,Z1407⟩,⟨(R Z2185 u108 108),(R (R (R Z5411 u20 20) u84 84) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2995,Z6069,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z712 80),Z4326,(R (R Z7690 u44 44) u108 108),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),Z5100,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z5521,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3276 64),Z6362,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z6584,(R u1 Z102 1)⟩,⟨Z1121,(R Z4585 u127 127),Z1121,Z1121⟩,⟨Z1847,Z5230,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z5708,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z305,Z3866,Z6861,Z305⟩,⟨(R u93 Z1292 93),(R (R Z4784 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),(R (R Z5338 u20 20) u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2873 120),(R Z5861 u127 127),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4148,Z7269,(R u76 Z499 76)⟩,⟨(R u76 Z1449 76),Z4870,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2237 u108 108),Z5441,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3045,Z6094,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z811 80),Z4363,(R (R Z7777 u44 44) u108 108),(R u80 Z811 80)⟩,⟨(R u93 Z1590 93),Z5125,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z5552,Z2435,Z2435⟩,⟨Z3353,Z6418,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z6464,(R u65 Z19 65)⟩,⟨(R Z906 u20 20),(R Z4419 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1723,Z5159,Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z5598,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3707,(R (R Z6634 u44 44) u108 108),(R (R Z167 u12 12) u20 20)⟩,⟨Z1160,Z4699,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5265,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z5741,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R (R Z3985 u20 20) u84 84),Z6972,Z360⟩,⟨Z1348,Z4810,Z1348,Z1348⟩,⟨(R u120 Z2068 120),(R (R Z5366 u20 20) u84 84),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2942,Z5998,Z2942,Z2942⟩⟩,⟨⟨Z557,(R Z4251 u127 127),(R (R Z7532 u44 44) u108 108),Z557⟩,⟨(R u93 Z1492 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z5475,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6160,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z6516,(R u1 Z36 1)⟩,⟨Z979,Z4515,Z979,Z979⟩,⟨Z1761,(R Z5192 u127 127),Z1761,Z1761⟩,⟨(R u113 Z2549 113),(R Z5642 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3759,Z6680,Z247⟩,⟨Z1197,(R Z4732 u127 127),Z1197,Z1197⟩,⟨Z1949,Z5298,Z1949,Z1949⟩,⟨Z2770,Z5786,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z388 80),Z4015,(R (R Z7020 u44 44) u108 108),(R u80 Z388 80)⟩,⟨Z1381,Z4829,Z1381,Z1381⟩,⟨Z2156,(R (R Z5388 u20 20) u84 84),Z2156,Z2156⟩,⟨Z2979,Z6046,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4302 u20 20) u84 84),Z7643,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5079 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z5506,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),Z6226,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z6556,(R u65 Z69 65)⟩,⟨Z1095,Z4547,Z1095,Z1095⟩,⟨Z1819,Z5215,Z1819,Z1819⟩,⟨(R u49 Z2587 49),(R Z5671 u127 127),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3817,Z6820,Z290⟩,⟨(R u120 Z1242 120),(R (R Z4768 u20 20) u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u103 Z2007 103),(R (R Z5322 u20 20) u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z5816 u127 127),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z466,Z4123,(R (R Z7152 u44 44) u108 108),Z466⟩,⟨Z1411,Z4849,Z1411,Z1411⟩,⟨Z2189,Z5418,Z2189,Z2189⟩,⟨Z2999,(R (R Z6074 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),Z4334,(R (R Z7714 u44 44) u108 108),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5104,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R Z5531 u127 127),Z2382,Z2382⟩,⟨(R u64 (R Z3286 u56 56) 64),Z6378,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,Z6592,(R u65 Z116 65)⟩,⟨Z1132,Z4595,Z1132,Z1132⟩,⟨Z1856,Z5236,Z1856,Z1856⟩,⟨Z2628,Z5714,Z2628,Z2628⟩⟩,⟨⟨Z317,Z3876,(R (R Z6866 u44 44) u108 108),Z317⟩,⟨Z1309,(R (R Z4788 u20 20) u84 84),Z1309,Z1309⟩,⟨Z2041,(R (R Z5342 u20 20) u84 84),Z2041,Z2041⟩,⟨(R u120 Z2882 120),(R Z5868 u127 127),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z510,Z4179,Z7323,Z510⟩,⟨(R u76 Z1458 76),(R Z4875 u127 127),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨Z2241,Z5452,Z2241,Z2241⟩,⟨(R Z3050 u127 127),Z6120,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4368 u127 127),Z7783,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1606,Z5133,Z1606,Z1606⟩,⟨(R (R Z2482 u108 108) u128 128),Z5557,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3375,Z6426,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z6472,(R u65 Z23 65)⟩,⟨Z927,Z4443,Z927,Z927⟩,⟨Z1734,(R Z5164 u127 127),Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z5603,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z180,Z3715,(R (R Z6642 u44 44) u108 108),Z180⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨Z1925,Z5272,Z1925,Z1925⟩,⟨Z2734,(R Z5746 u127 127),Z2734,Z2734⟩⟩,⟨⟨Z369,Z3990,Z6979,Z369⟩,⟨Z1355,Z4815,Z1355,Z1355⟩,⟨(R u120 Z2075 120),(R (R Z5371 u20 20) u84 84),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2952,Z6006,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4258 u20 20) u84 84),(R (R Z7547 u44 44) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1496 93),Z5062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R Z5480 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6184,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,Z6537,(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z4520,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),(R (R Z5196 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z5650,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z258,Z3765,Z6713,Z258⟩,⟨Z1201,Z4754,Z1201,Z1201⟩,⟨Z1962,Z5304,Z1962,Z1962⟩,⟨(R u120 Z2774 120),Z5797,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u80 Z394 80),Z4025,Z7059,(R u80 Z394 80)⟩,⟨Z1394,Z4835,Z1394,Z1394⟩,⟨Z2161,(R (R Z5401 u20 20) u84 84),Z2161,Z2161⟩,⟨Z2986,Z6055,Z2986,Z2986⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4308 u20 20) u84 84),Z7654,(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5086 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z5510,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3216 64),Z6260,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z6564,Z88⟩,⟨Z1108,(R Z4552 u127 127),Z1108,Z1108⟩,⟨Z1825,Z5220,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z5693,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z295,Z3824,Z6831,Z295⟩,⟨Z1254,Z4774,Z1254,Z1254⟩,⟨(R u103 Z2013 103),(R (R Z5328 u20 20) u84 84),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2820 120),(R Z5846 u127 127),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4132,(R (R Z7208 u44 44) u108 108),(R Z483 u12 12)⟩,⟨Z1420,Z4854,Z1420,Z1420⟩,⟨(R Z2212 u44 44),Z5426,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3015,Z6079,Z3015,Z3015⟩⟩,⟨⟨Z750,Z4343,(R (R Z7748 u44 44) u108 108),Z750⟩,⟨(R u29 Z1565 29),Z5110,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2394 45),Z5536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z6394,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R (R Z6604 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1140,Z4612,Z1140,Z1140⟩,⟨(R Z1865 u108 108),Z5244,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5719,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z336 103),Z3880,Z6893,(R u103 Z336 103)⟩,⟨Z1317,(R (R Z4794 u20 20) u84 84),Z1317,Z1317⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5349 u20 20) u84 84),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2889 120),Z5954,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4190 u20 20) u84 84),(R (R Z7336 u44 44) u108 108),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),Z4887,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z5457,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3054,Z6134,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4379,(R (R Z7799 u44 44) u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1640 80),Z5139,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2496 49),Z5570,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3393,Z6434,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z6444,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4403,(R (R Z7819 u44 44) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z5578,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3656,Z6614,Z141⟩,⟨Z1146,Z4655,Z1146,Z1146⟩,⟨(R Z1870 u108 108),Z5256,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2660 120),Z5732,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R (R Z6910 u44 44) u108 108),(R u103 Z346 103)⟩,⟨Z1328,Z4800,Z1328,Z1328⟩,⟨(R u103 Z2060 103),(R (R Z5354 u20 20) u84 84),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2916,Z5980,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z545 76),Z4216,Z7366,(R u76 Z545 76)⟩,⟨(R u93 Z1485 93),(R Z4893 u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),(R Z5463 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3063 64),(R (R Z6144 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z6488,(R u65 Z28 65)⟩,⟨Z934,(R Z4467 u127 127),Z934,Z934⟩,⟨Z1752,Z5181,Z1752,Z1752⟩,⟨(R u49 Z2525 49),(R Z5616 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,Z6658,(R u1 Z195 1)⟩,⟨Z1180,Z4723,Z1180,Z1180⟩,⟨Z1937,Z5282,Z1937,Z1937⟩,⟨(R Z2756 u56 56),(R Z5760 u127 127),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z380,Z3998,(R (R Z7002 u44 44) u108 108),Z380⟩,⟨Z1362,Z4821,Z1362,Z1362⟩,⟨(R u109 Z2110 109),(R (R Z5377 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2964,Z6020,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4272 u20 20) u84 84),(R (R Z7598 u44 44) u108 108),(R u76 Z605 76)⟩,⟨(R u29 Z1501 29),Z5071,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z5494,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6202,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z6543 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u29 Z1057 29),Z4534,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1798 103),(R (R Z5205 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),Z5656,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3795,Z6729,Z270⟩,⟨(R (R Z1223 u20 20) u56 56),Z4759,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1971,(R Z5312 u127 127),Z1971,Z1971⟩,⟨Z2779,Z5805,Z2779,Z2779⟩⟩,⟨⟨Z402,Z4040,Z7107,Z402⟩,⟨Z1403,Z4840,Z1403,Z1403⟩,⟨Z2182,(R (R (R Z5407 u20 20) u84 84) u127 127),Z2182,Z2182⟩,⟨Z2991,Z6064,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z708 80),Z4316,(R (R Z7669 u44 44) u108 108),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),Z5096,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z5518,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3270 64),Z6286,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z6578,(R u1 Z99 1)⟩,⟨Z1118,Z4572,Z1118,Z1118⟩,⟨Z1837,Z5226,Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z5705,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3848,(R (R Z6849 u44 44) u108 108),Z300⟩,⟨(R u93 Z1281 93),Z4781,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),(R (R Z5334 u20 20) u84 84),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2869 120),Z5855,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4143,(R (R Z7258 u44 44) u108 108),(R u76 Z496 76)⟩,⟨Z1443,Z4866,Z1443,Z1443⟩,⟨Z2232,Z5434,Z2232,Z2232⟩,⟨Z3034,Z6088,Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4359,(R (R Z7769 u44 44) u108 108),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1580 93),Z5118,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5542,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,Z6412,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3452,Z6458,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4415,(R (R Z7824 u44 44) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5155,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5585 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3677,(R (R Z6630 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z1154,Z4675,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5261,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2671 120),(R Z5737 u127 127),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z356,Z3978,Z6960,Z356⟩,⟨Z1335,Z4806,Z1335,Z1335⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R (R Z5362 u20 20) u84 84) u127 127),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u113 Z2933 113),Z5992,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,Z4247,(R (R Z7380 u44 44) u108 108),Z551⟩,⟨(R u93 Z1489 93),Z4901,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z5471,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,Z6152,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R (R Z6506 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R Z957 u20 20),Z4502,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,(R Z5186 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z5624 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3741,Z6668,(R u65 Z232 65)⟩,⟨Z1193,(R Z4728 u127 127),Z1193,Z1193⟩,⟨Z1946,Z5295,Z1946,Z1946⟩,⟨(R u120 Z2764 120),Z5780,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4008,Z7014,(R u80 Z384 80)⟩,⟨Z1370,Z4826,Z1370,Z1370⟩,⟨(R u109 Z2122 109),(R (R Z5383 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2975,Z6034,Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4288 u20 20) u84 84),Z7635,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5075 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),Z5500,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3169 64),Z6216,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z6550,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4543,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1810 103),Z5209,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2577 49),(R Z5662 u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z285,Z3811,(R (R Z6799 u44 44) u108 108),Z285⟩,⟨(R u120 Z1231 120),Z4765,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1975,(R (R Z5317 u20 20) u84 84),Z1975,Z1975⟩,⟨Z2802,(R Z5810 u127 127),Z2802,Z2802⟩⟩,⟨⟨Z455,(R Z4046 u127 127),(R (R Z7130 u44 44) u108 108),Z455⟩,⟨Z1408,Z4846,Z1408,Z1408⟩,⟨(R Z2186 u108 108),(R (R Z5415 u20 20) u84 84),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,Z6070,Z2996,Z2996⟩⟩,⟨⟨Z714,Z4327,(R (R Z7698 u44 44) u108 108),Z714⟩,⟨Z1552,(R Z5101 u127 127),Z1552,Z1552⟩,⟨(R u109 Z2364 109),Z5527,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3277 64),Z6366,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,Z6586,(R u1 Z103 1)⟩,⟨Z1122,(R Z4587 u127 127),Z1122,Z1122⟩,⟨Z1848,Z5232,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z5710,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z306,Z3868,(R (R Z6863 u44 44) u108 108),Z306⟩,⟨(R u93 Z1293 93),(R (R Z4785 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2028 103),(R (R (R Z5339 u20 20) u84 84) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2876 120),(R Z5862 u127 127),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4155,(R (R Z7273 u44 44) u108 108),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),Z4871,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2238 u108 108),(R Z5442 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3046 u127 127),Z6096,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 Z812 80),Z4364,(R (R Z7778 u44 44) u108 108),(R u80 Z812 80)⟩,⟨(R u93 Z1591 93),(R Z5126 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5553,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3357,Z6420,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R Z6466 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z907 u20 20),Z4426,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1729,Z5160,Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z5599,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3708,(R (R Z6636 u44 44) u108 108),(R u76 Z172 76)⟩,⟨Z1161,Z4700,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5266,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R Z5742 u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,(R (R Z3986 u20 20) u84 84),Z6974,Z363⟩,⟨Z1349,Z4811,Z1349,Z1349⟩,⟨(R u120 Z2070 120),(R (R Z5367 u20 20) u84 84),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2946,Z6000,Z2946,Z2946⟩⟩,⟨⟨Z564,(R Z4252 u127 127),Z7535,Z564⟩,⟨(R u93 Z1493 93),Z5058,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z5476,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3100 u128 128),Z6164,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z6520,(R u1 Z37 1)⟩,⟨Z980,Z4516,Z980,Z980⟩,⟨Z1762,(R (R Z5193 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z5644,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z249,Z3761,Z6692,Z249⟩,⟨Z1198,Z4751,Z1198,Z1198⟩,⟨Z1950,Z5300,Z1950,Z1950⟩,⟨(R u120 Z2771 120),(R Z5787 u127 127),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u80 Z390 80),Z4016,(R (R Z7046 u44 44) u108 108),(R u80 Z390 80)⟩,⟨Z1382,Z4831,Z1382,Z1382⟩,⟨(R Z2157 u44 44),(R (R (R Z5389 u20 20) u84 84) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2983,Z6050,Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4303 u20 20) u84 84),(R (R Z7645 u44 44) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5081 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),(R Z5507 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),Z6242,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z6558,(R u65 Z70 65)⟩,⟨Z1096,Z4548,Z1096,Z1096⟩,⟨Z1821,Z5216,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z5675,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3818,Z6821,Z292⟩,⟨(R u120 Z1243 120),Z4770,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u103 Z2008 103),(R (R Z5324 u20 20) u84 84),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z5842 u127 127),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z469,(R (R Z4126 u20 20) u84 84),(R (R Z7153 u44 44) u108 108),Z469⟩,⟨Z1413,Z4850,Z1413,Z1413⟩,⟨Z2209,Z5419,Z2209,Z2209⟩,⟨Z3005,(R (R Z6075 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R Z746 u16 16),Z4335,(R (R Z7734 u44 44) u108 108),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5106,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z5532,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z6382,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z6594,(R u65 Z117 65)⟩,⟨Z1133,Z4599,Z1133,Z1133⟩,⟨Z1857,Z5238,Z1857,Z1857⟩,⟨Z2642,Z5715,Z2642,Z2642⟩⟩,⟨⟨(R Z323 u39 39),Z3877,(R (R Z6867 u44 44) u108 108),(R Z323 u39 39)⟩,⟨Z1310,(R (R Z4789 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2043,(R (R Z5343 u20 20) u84 84),Z2043,Z2043⟩,⟨(R u120 Z2885 120),(R Z5872 u127 127),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z512,Z4183,Z7324,Z512⟩,⟨(R Z1461 u84 84),Z4883,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2297 45),(R Z5453 u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3051 u127 127),Z6122,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 Z817 80),Z4370,Z7792,(R u80 Z817 80)⟩,⟨(R u64 Z1624 64),Z5136,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2490 49),(R Z5558 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3385,Z6428,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,Z6474,(R u65 Z24 65)⟩,⟨(R Z930 u84 84),Z4451,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,Z5173,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z5605,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3716,(R (R Z6644 u44 44) u108 108),(R u76 Z182 76)⟩,⟨Z1169,(R Z4706 u127 127),Z1169,Z1169⟩,⟨Z1927,Z5274,Z1927,Z1927⟩,⟨Z2742,Z5750,Z2742,Z2742⟩⟩,⟨⟨Z372,Z3991,Z6984,Z372⟩,⟨Z1356,Z4816,Z1356,Z1356⟩,⟨(R u120 Z2076 120),(R (R (R Z5372 u20 20) u84 84) u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2953,Z6008,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4260 u20 20) u84 84),(R (R Z7548 u44 44) u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z5488,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6186,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z6538,(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4526,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R (R Z5197 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z5651 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3767,Z6719,Z261⟩,⟨Z1203,Z4755,Z1203,Z1203⟩,⟨Z1963,Z5305,Z1963,Z1963⟩,⟨(R u120 Z2775 120),Z5799,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z395,Z4030,Z7060,Z395⟩,⟨Z1395,Z4836,Z1395,Z1395⟩,⟨Z2170,(R (R (R Z5402 u20 20) u84 84) u127 127),Z2170,Z2170⟩,⟨Z2987,Z6056,Z2987,Z2987⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4310 u20 20) u84 84) u127 127),(R (R Z7660 u44 44) u108 108),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),Z5511,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z6262,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z6570,(R u1 Z89 1)⟩,⟨Z1111,Z4553,Z1111,Z1111⟩,⟨Z1828,(R Z5221 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R Z5697 u127 127),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3825,(R (R Z6832 u44 44) u108 108),Z296⟩,⟨(R u29 Z1255 29),Z4775,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R (R Z5329 u20 20) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z5850,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R u76 Z486 76),Z4134,Z7235,(R u76 Z486 76)⟩,⟨Z1426,Z4856,Z1426,Z1426⟩,⟨Z2215,Z5428,Z2215,Z2215⟩,⟨Z3018,Z6080,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z755 80),Z4350,(R (R Z7749 u44 44) u108 108),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5112,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2395 45),Z5537,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z6402,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,Z6606,(R u65 Z127 65)⟩,⟨Z1142,Z4615,Z1142,Z1142⟩,⟨(R Z1866 u108 108),Z5245,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2652 u20 20),Z5720,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R (R Z6894 u44 44) u108 108),(R u103 Z341 103)⟩,⟨Z1321,(R (R Z4796 u20 20) u84 84),Z1321,Z1321⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5350 u20 20) u84 84),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R u120 Z2890 120) u128 128),Z5956,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u76 Z541 76),Z4194,Z7341,(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),(R Z4888 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z5458,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3056,Z6136,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z823 80),Z4384,(R (R Z7800 u44 44) u108 108),(R u80 Z823 80)⟩,⟨(R u80 Z1646 80),Z5141,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2498 49),(R Z5571 u127 127),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3395,Z6436,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z6452,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4404,(R (R Z7820 u44 44) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5147 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z5579,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z148,Z3671,Z6616,Z148⟩,⟨Z1147,Z4663,Z1147,Z1147⟩,⟨Z1871,(R Z5257 u127 127),Z1871,Z1871⟩,⟨Z2662,Z5733,Z2662,Z2662⟩⟩,⟨⟨Z347,Z3888,Z6914,Z347⟩,⟨Z1329,Z4802,Z1329,Z1329⟩,⟨(R u103 Z2061 103),(R (R Z5358 u20 20) u84 84),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2921 113),Z5984,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4219,Z7368,(R u76 Z546 76)⟩,⟨(R u93 Z1486 93),Z4895,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),Z5464,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,Z6146,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,Z6494,(R u65 Z29 65)⟩,⟨Z936,Z4471,Z936,Z936⟩,⟨Z1753,(R Z5182 u127 127),Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z5620,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z6660,(R u65 Z221 65)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨Z1940,Z5283,Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R Z5773 u127 127),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z381 80),Z4002,(R (R Z7009 u44 44) u108 108),(R u80 Z381 80)⟩,⟨Z1363,Z4823,Z1363,Z1363⟩,⟨(R u109 Z2115 109),(R (R Z5379 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2965,Z6022,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4276 u20 20) u84 84),(R (R Z7605 u44 44) u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5072 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5496,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6206 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R (R Z6544 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,(R (R Z5206 u20 20) u84 84),Z1799,Z1799⟩,⟨Z2574,Z5658,Z2574,Z2574⟩⟩,⟨⟨Z277,Z3799,Z6736,Z277⟩,⟨(R (R Z1224 u20 20) u56 56),Z4761,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1972,(R (R Z5313 u20 20) u84 84),Z1972,Z1972⟩,⟨Z2780,(R Z5806 u127 127),Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),Z4042,Z7110,(R u1 Z408 1)⟩,⟨Z1404,Z4842,Z1404,Z1404⟩,⟨(R Z2183 u108 108),(R (R Z5409 u20 20) u84 84),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2993,Z6066,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z710 80),Z4318,(R (R Z7670 u44 44) u108 108),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),Z5097,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),Z5519,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3271 64),Z6350,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z6580,(R u1 Z100 1)⟩,⟨Z1119,Z4583,Z1119,Z1119⟩,⟨(R Z1840 u44 44),Z5228,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2613 113),(R Z5706 u127 127),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z302,Z3854,(R (R Z6856 u44 44) u108 108),Z302⟩,⟨(R u93 Z1286 93),Z4782,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),(R (R Z5335 u20 20) u84 84),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2870 120),(R Z5856 u127 127),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4146,Z7261,(R u76 Z497 76)⟩,⟨(R u76 Z1445 76),(R Z4867 u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2235,Z5438,Z2235,Z2235⟩,⟨Z3035,Z6090,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4360,Z7771,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1581 93),Z5122,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z5549,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,Z6414,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3454,Z6460,(R u1 Z15 1)⟩,⟨Z883,Z4416,(R (R Z7825 u44 44) u108 108),Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5156 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5586 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3679,(R (R Z6631 u44 44) u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1155,(R Z4691 u127 127),Z1155,Z1155⟩,⟨(R u109 Z1905 109),Z5262,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2678 u84 84),Z5738,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z357,Z3979,Z6963,Z357⟩,⟨Z1342,Z4807,Z1342,Z1342⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5363 u20 20) u84 84),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2934 113),Z5994,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,Z4248,(R (R Z7505 u44 44) u108 108),Z554⟩,⟨(R u93 Z1490 93),(R Z4902 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),(R Z5472 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,Z6154,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R (R Z6508 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),Z4506,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1759,Z5190,Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z5633,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3756,Z6674,(R u65 Z233 65)⟩,⟨Z1195,(R Z4730 u127 127),Z1195,Z1195⟩,⟨Z1947,Z5296,Z1947,Z1947⟩,⟨Z2768,Z5781,Z2768,Z2768⟩⟩,⟨⟨Z385,Z4012,(R (R Z7016 u44 44) u108 108),Z385⟩,⟨Z1374,Z4827,Z1374,Z1374⟩,⟨(R u109 Z2128 109),(R (R Z5385 u20 20) u84 84),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2976,Z6036,Z2976,Z2976⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4294 u20 20) u84 84),(R (R Z7636 u44 44) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5077 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),Z5501,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z6218,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,Z6552,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4544,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1815,Z5211,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z5667,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z286,Z3813,Z6818,Z286⟩,⟨(R u120 Z1236 120),Z4766,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1976,(R (R Z5318 u20 20) u84 84),Z1976,Z1976⟩,⟨Z2805,Z5814,Z2805,Z2805⟩⟩,⟨⟨Z459,(R Z4047 u127 127),(R (R Z7138 u44 44) u108 108),Z459⟩,⟨Z1409,Z4847,Z1409,Z1409⟩,⟨Z2187,(R (R (R Z5416 u20 20) u84 84) u127 127),Z2187,Z2187⟩,⟨Z2997,Z6072,Z2997,Z2997⟩⟩,⟨⟨Z722,Z4328,Z7701,Z722⟩,⟨Z1553,Z5102,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z5529,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3280 64),Z6368,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,Z6588,(R u1 Z104 1)⟩,⟨Z1124,(R Z4588 u127 127),Z1124,Z1124⟩,⟨Z1851,Z5233,Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z5711,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z308,Z3874,(R (R Z6864 u44 44) u108 108),Z308⟩,⟨Z1304,(R (R Z4786 u20 20) u84 84),Z1304,Z1304⟩,⟨(R u103 Z2029 103),(R (R Z5340 u20 20) u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2878 120),Z5866,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4163,(R (R Z7274 u44 44) u108 108),(R u76 Z501 76)⟩,⟨Z1452,Z4873,Z1452,Z1452⟩,⟨(R Z2239 u108 108),Z5443,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3047 u127 127),Z6114,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4366 u127 127),(R (R Z7779 u44 44) u108 108),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1593 93),Z5127,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2470 80),Z5554,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3359,(R (R Z6422 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R (R Z6468 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z908,Z4427,Z908,Z908⟩,⟨Z1730,Z5162,Z1730,Z1730⟩,⟨(R u113 Z2517 113),Z5601,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3710,(R (R Z6638 u44 44) u108 108),(R u76 Z176 76)⟩,⟨Z1164,Z4702,Z1164,Z1164⟩,⟨(R u109 Z1917 109),(R Z5267 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z5744,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,(R (R Z3987 u20 20) u84 84),(R (R Z6975 u44 44) u108 108),Z365⟩,⟨Z1353,(R Z4812 u127 127),Z1353,Z1353⟩,⟨(R u120 Z2072 120),(R (R Z5368 u20 20) u84 84),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2947,(R (R Z6002 u44 44) u108 108),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4254 u20 20) u84 84),(R (R Z7539 u44 44) u108 108),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1494 93),Z5059,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z5478,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6178,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z6534,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),Z4518,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1763,(R (R Z5194 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z5645,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z3763,Z6696,Z255⟩,⟨Z1199,(R (R Z4752 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1951,Z5301,Z1951,Z1951⟩,⟨(R u120 Z2772 120),(R Z5788 u127 127),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z391,Z4022,Z7055,Z391⟩,⟨Z1383,Z4832,Z1383,Z1383⟩,⟨(R Z2158 u44 44),(R (R Z5398 u20 20) u84 84),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2984,Z6052,Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4304 u20 20) u84 84),Z7646,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z5083 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),(R Z5508 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),Z6256,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,Z6560,(R u65 Z71 65)⟩,⟨Z1099,(R Z4550 u127 127),Z1099,Z1099⟩,⟨Z1822,Z5217,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z5679 u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z293,Z3821,(R (R Z6822 u44 44) u108 108),Z293⟩,⟨(R u120 Z1247 120),Z4771,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2009 103),(R (R Z5325 u20 20) u84 84),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2817 120),Z5844,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z478,Z4130,(R (R Z7154 u44 44) u108 108),Z478⟩,⟨Z1414,Z4852,Z1414,Z1414⟩,⟨(R Z2210 u44 44),Z5420,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3006,(R (R Z6076 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R Z747 u16 16),Z4336,(R (R Z7741 u44 44) u108 108),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5108,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5533,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z6596,(R u65 Z118 65)⟩,⟨Z1134,Z4603,Z1134,Z1134⟩,⟨Z1860,Z5240,Z1860,Z1860⟩,⟨(R Z2649 u56 56),(R Z5716 u127 127),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u103 Z330 103),Z3878,Z6869,(R u103 Z330 103)⟩,⟨Z1315,(R (R Z4790 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2045,(R (R Z5345 u20 20) u84 84),Z2045,Z2045⟩,⟨(R (R u120 Z2887 120) u128 128),Z5915,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z531,Z4184,Z7334,Z531⟩,⟨(R u29 Z1469 29),Z4884,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z5454,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3052,Z6130,Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4374,(R (R Z7797 u44 44) u108 108),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1627 u16 16),(R Z5137 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2491 49),Z5567,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3388,Z6430,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z6476,(R u65 Z25 65)⟩,⟨(R Z931 u84 84),Z4459,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,Z5176,Z1736,Z1736⟩,⟨Z2522,Z5606,Z2522,Z2522⟩⟩,⟨⟨(R u76 Z185 76),Z3718,(R (R Z6646 u44 44) u108 108),(R u76 Z185 76)⟩,⟨Z1170,(R Z4707 u127 127),Z1170,Z1170⟩,⟨Z1930,Z5275,Z1930,Z1930⟩,⟨Z2753,(R Z5751 u127 127),Z2753,Z2753⟩⟩,⟨⟨(R Z374 u16 16),Z3992,(R (R Z6985 u44 44) u108 108),(R Z374 u16 16)⟩,⟨Z1357,Z4817,Z1357,Z1357⟩,⟨Z2083,(R (R Z5373 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2958,Z6012,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4262 u20 20) u84 84),(R (R Z7571 u44 44) u108 108),(R u76 Z599 76)⟩,⟨(R u93 Z1498 93),Z5067,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z5489,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6194,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,Z6540,(R u1 Z43 1)⟩,⟨Z988,Z4527,Z988,Z988⟩,⟨(R Z1791 u39 39),(R (R Z5199 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R Z5652 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3773,Z6720,Z262⟩,⟨Z1204,Z4756,Z1204,Z1204⟩,⟨Z1966,(R Z5306 u127 127),Z1966,Z1966⟩,⟨(R u120 Z2776 120),Z5800,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u80 Z396 80),Z4031,(R (R Z7061 u44 44) u108 108),(R u80 Z396 80)⟩,⟨Z1396,(R Z4837 u127 127),Z1396,Z1396⟩,⟨Z2171,(R (R Z5403 u20 20) u84 84),Z2171,Z2171⟩,⟨Z2988,Z6058,Z2988,Z2988⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4311 u20 20) u84 84) u127 127),Z7662,(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z5088,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),Z5512,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3265 64),(R (R Z6268 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,Z6572,(R u1 Z90 1)⟩,⟨Z1114,Z4555,Z1114,Z1114⟩,⟨Z1830,Z5222,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z5699,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z297,Z3830,Z6840,Z297⟩,⟨(R u29 Z1260 29),Z4777,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2019 103),(R (R Z5330 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R Z5851 u127 127),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z488 76),Z4135,(R (R Z7241 u44 44) u108 108),(R u76 Z488 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4857,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2229,Z5429,Z2229,Z2229⟩,⟨Z3028,Z6082,Z3028,Z3028⟩⟩,⟨⟨Z776,Z4351,(R (R Z7750 u44 44) u108 108),Z776⟩,⟨(R u29 Z1567 29),Z5113,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z5539,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3328,Z6404,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,Z6608,(R u65 Z128 65)⟩,⟨Z1143,Z4616,Z1143,Z1143⟩,⟨Z1867,(R Z5246 u127 127),Z1867,Z1867⟩,⟨(R (R Z2653 u20 20) u56 56),Z5722,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z342 103),Z3882,Z6903,(R u103 Z342 103)⟩,⟨Z1322,(R (R Z4797 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u103 Z2057 103),(R (R (R Z5351 u20 20) u84 84) u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R u120 Z2891 120) u128 128),Z5958,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u76 Z542 76),Z4210,(R (R Z7355 u44 44) u108 108),(R u76 Z542 76)⟩,⟨(R u29 Z1481 29),Z4889,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2303 45),Z5459,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3057 64),Z6138,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z827 80),Z4388,(R (R Z7801 u44 44) u108 108),(R u80 Z827 80)⟩,⟨(R Z1654 u128 128),Z5142,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2505 49),Z5572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,Z6438,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3428,Z6454,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4410,(R (R Z7821 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5148,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5580 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3672,Z6620,(R (R Z162 u12 12) u20 20)⟩,⟨Z1148,Z4667,Z1148,Z1148⟩,⟨(R u45 Z1879 45),Z5258,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2665 120),Z5735,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z353,Z3889,Z6924,Z353⟩,⟨Z1330,Z4803,Z1330,Z1330⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5360 u20 20) u84 84),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u113 Z2927 113),Z5988,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z547 76),Z4227,(R (R Z7370 u44 44) u108 108),(R u76 Z547 76)⟩,⟨(R u93 Z1487 93),Z4896,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z5467,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3070 64),Z6148,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z6496,(R u65 Z30 65)⟩,⟨Z953,Z4494,Z953,Z953⟩,⟨Z1754,Z5184,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z5622,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z6664,(R u65 Z226 65)⟩,⟨Z1182,(R Z4726 u127 127),Z1182,Z1182⟩,⟨Z1943,(R Z5284 u127 127),Z1943,Z1943⟩,⟨(R u120 Z2762 120),Z5777,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z382,Z4006,Z7011,Z382⟩,⟨Z1368,Z4824,Z1368,Z1368⟩,⟨(R u109 Z2116 109),(R (R Z5380 u20 20) u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2970,Z6024,Z2970,Z2970⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4278 u20 20) u84 84),(R (R Z7613 u44 44) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1503 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z5497,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6208 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z6546,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),(R (R (R Z5207 u20 20) u84 84) u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,Z5660,Z2575,Z2575⟩⟩,⟨⟨Z281,Z3800,Z6740,Z281⟩,⟨(R (R Z1227 u20 20) u56 56),Z4762,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1973,(R (R Z5314 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2785,Z5808,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z420 1),Z4043,(R (R Z7111 u44 44) u108 108),(R u1 Z420 1)⟩,⟨Z1406,Z4843,Z1406,Z1406⟩,⟨(R Z2184 u108 108),(R (R Z5410 u20 20) u84 84),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,Z6068,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z711 80),Z4322,(R (R Z7671 u44 44) u108 108),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),Z5099,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),(R Z5520 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3274 64),Z6354,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z6582,(R u1 Z101 1)⟩,⟨Z1120,Z4584,Z1120,Z1120⟩,⟨Z1845,Z5229,Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R Z5707 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z303,Z3861,Z6858,Z303⟩,⟨(R u93 Z1287 93),(R Z4783 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),(R (R Z5337 u20 20) u84 84),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2872 120),Z5860,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4147,Z7267,(R u76 Z498 76)⟩,⟨Z1446,Z4869,Z1446,Z1446⟩,⟨(R Z2236 u108 108),Z5440,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3041,Z6092,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4362,(R (R Z7776 u44 44) u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1582 93),Z5124,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5550 u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3352,Z6416,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z6462,(R u1 Z18 1)⟩,⟨Z900,(R Z4418 u127 127),(R (R Z7830 u44 44) u108 108),Z900⟩,⟨Z1712,Z5158,Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z5593,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3691,(R (R Z6632 u44 44) u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨Z1158,Z4698,Z1158,Z1158⟩,⟨(R u109 Z1906 109),Z5263,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z5740,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3983,Z6971,Z359⟩,⟨Z1347,Z4808,Z1347,Z1347⟩,⟨Z2067,(R (R Z5364 u20 20) u84 84),Z2067,Z2067⟩,⟨(R u113 Z2939 113),Z5996,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,(R Z4250 u127 127),(R (R Z7524 u44 44) u108 108),Z556⟩,⟨(R u93 Z1491 93),(R Z4903 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z5474,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3093,Z6156,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z6512,Z35⟩,⟨(R Z960 u20 20),Z4507,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1760,(R Z5191 u127 127),Z1760,Z1760⟩,⟨(R u49 Z2532 49),(R Z5637 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3758,Z6676,Z244⟩,⟨Z1196,(R Z4731 u127 127),Z1196,Z1196⟩,⟨Z1948,(R Z5297 u127 127),Z1948,Z1948⟩,⟨Z2769,(R Z5782 u127 127),Z2769,Z2769⟩⟩,⟨⟨Z386,Z4014,(R (R Z7017 u44 44) u108 108),Z386⟩,⟨Z1380,Z4828,Z1380,Z1380⟩,⟨Z2136,(R (R Z5387 u20 20) u84 84),Z2136,Z2136⟩,⟨Z2978,Z6038,Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4296 u20 20) u84 84),Z7641,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5078 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),(R Z5502 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3205 u128 128),Z6222,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z6554,(R u65 Z68 65)⟩,⟨Z1091,Z4546,Z1091,Z1091⟩,⟨Z1818,Z5213,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z5670,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3816,Z6819,Z289⟩,⟨(R u120 Z1237 120),(R Z4767 u127 127),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u103 Z2004 103),(R (R Z5320 u20 20) u84 84),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2809 u56 56),(R Z5815 u127 127),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z465,(R Z4048 u127 127),(R (R Z7145 u44 44) u108 108),Z465⟩,⟨Z1410,(R Z4848 u127 127),Z1410,Z1410⟩,⟨(R Z2188 u108 108),(R (R (R Z5417 u20 20) u84 84) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2998,(R (R Z6073 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z724,Z4332,(R (R Z7705 u44 44) u108 108),Z724⟩,⟨(R u29 Z1554 29),Z5103,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2381,Z5530,Z2381,Z2381⟩,⟨(R u64 Z3283 64),(R (R Z6374 u44 44) u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,Z6590,(R u65 Z115 65)⟩,⟨Z1131,Z4593,Z1131,Z1131⟩,⟨Z1854,(R Z5234 u127 127),Z1854,Z1854⟩,⟨Z2626,Z5712,Z2626,Z2626⟩⟩,⟨⟨Z314,Z3875,(R (R Z6865 u44 44) u108 108),Z314⟩,⟨Z1307,(R (R Z4787 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2030,(R (R Z5341 u20 20) u84 84),Z2030,Z2030⟩,⟨(R u120 Z2879 120),(R Z5867 u127 127),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z503,Z4171,(R (R Z7275 u44 44) u108 108),Z503⟩,⟨(R u76 Z1455 76),Z4874,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2240 u108 108),Z5449,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3048 u127 127),Z6118,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4367 u127 127),(R (R Z7780 u44 44) u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R Z1604 u127 127),Z5129,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u80 Z2476 80),Z5556,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3373,(R (R Z6424 u44 44) u108 108),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z6470,(R u65 Z22 65)⟩,⟨Z926,Z4428,Z926,Z926⟩,⟨Z1733,Z5163,Z1733,Z1733⟩,⟨(R u113 Z2518 113),Z5602,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3712,(R (R Z6640 u44 44) u108 108),(R u76 Z178 76)⟩,⟨Z1165,Z4703,Z1165,Z1165⟩,⟨Z1924,Z5270,Z1924,Z1924⟩,⟨Z2731,Z5745,Z2731,Z2731⟩⟩,⟨⟨Z366,(R (R Z3988 u20 20) u84 84),Z6977,Z366⟩,⟨Z1354,Z4813,Z1354,Z1354⟩,⟨(R u120 Z2073 120),(R (R Z5370 u20 20) u84 84),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2949,(R (R Z6004 u44 44) u108 108),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4256 u20 20) u84 84),(R (R Z7546 u44 44) u108 108),(R u76 Z593 76)⟩,⟨(R u93 Z1495 93),Z5060,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z5479,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3102 u108 108),Z6182,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,Z6536,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),Z4519,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1765,(R (R Z5195 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z5646 u127 127),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z3764,Z6704,Z256⟩,⟨Z1200,Z4753,Z1200,Z1200⟩,⟨Z1956,(R Z5302 u127 127),Z1956,Z1956⟩,⟨(R u120 Z2773 120),Z5796,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z392,Z4023,Z7056,Z392⟩,⟨Z1386,Z4833,Z1386,Z1386⟩,⟨(R Z2159 u44 44),(R (R Z5400 u20 20) u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2985,Z6054,Z2985,Z2985⟩⟩,⟨⟨Z671,(R (R Z4306 u20 20) u84 84),(R (R Z7653 u44 44) u108 108),Z671⟩,⟨(R u93 Z1527 93),(R (R Z5085 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z5509,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3209,Z6258,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z87,Z3582,Z6562,Z87⟩,⟨Z1107,(R Z4551 u127 127),Z1107,Z1107⟩,⟨Z1824,Z5219,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R Z5692 u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z294,Z3823,Z6823,Z294⟩,⟨(R Z1248 u84 84),Z4773,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2010 103),(R (R (R Z5326 u20 20) u84 84) u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z5845,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z479,Z4131,(R (R Z7156 u44 44) u108 108),Z479⟩,⟨Z1417,Z4853,Z1417,Z1417⟩,⟨(R Z2211 u44 44),Z5425,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3009,Z6078,Z3009,Z3009⟩⟩,⟨⟨(R Z748 u16 16),Z4342,Z7743,(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5109,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5535,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3320,Z6390,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R (R Z6602 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1135,Z4611,Z1135,Z1135⟩,⟨Z1863,Z5242,Z1863,Z1863⟩,⟨(R (R Z2650 u20 20) u56 56),Z5718,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z333 103),Z3879,Z6889,(R u103 Z333 103)⟩,⟨Z1316,(R (R Z4792 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2048,(R (R Z5347 u20 20) u84 84),Z2048,Z2048⟩,⟨(R (R u120 Z2888 120) u128 128),Z5939,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4187 u127 127),Z7335,(R Z536 u12 12)⟩,⟨(R u29 Z1470 29),Z4886,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5455,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3053 64),Z6132,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4378,(R (R Z7798 u44 44) u108 108),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1638 80),Z5138,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2494 49),Z5569,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3392,Z6432,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z6478,(R u65 Z26 65)⟩,⟨(R Z932 u84 84),Z4462,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,(R Z5177 u127 127),Z1749,Z1749⟩,⟨(R u49 Z2523 49),(R Z5607 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3719,(R (R Z6648 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1172,(R Z4708 u127 127),Z1172,Z1172⟩,⟨Z1934,(R Z5276 u127 127),Z1934,Z1934⟩,⟨Z2754,(R Z5752 u127 127),Z2754,Z2754⟩⟩,⟨⟨(R Z377 u16 16),Z3994,Z6993,(R Z377 u16 16)⟩,⟨Z1359,Z4819,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R Z5375 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2959,Z6014,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4266 u20 20) u84 84),Z7576,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1499 93),Z5068,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z5492,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6196,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,(R (R Z6541 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1042,Z4528,Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R (R Z5201 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z5653,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3793,Z6723,Z263⟩,⟨Z1209,Z4757,Z1209,Z1209⟩,⟨Z1967,Z5310,Z1967,Z1967⟩,⟨Z2777,(R Z5801 u127 127),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z397 80),Z4037,Z7095,(R u80 Z397 80)⟩,⟨Z1400,Z4838,Z1400,Z1400⟩,⟨Z2179,(R (R Z5405 u20 20) u84 84),Z2179,Z2179⟩,⟨Z2989,Z6060,Z2989,Z2989⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4312 u20 20) u84 84) u127 127),(R (R Z7667 u44 44) u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z5091,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z5515,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3267 64),Z6270,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R (R Z6574 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1116,Z4556,Z1116,Z1116⟩,⟨Z1831,Z5224,Z1831,Z1831⟩,⟨(R u113 Z2604 113),Z5700,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z3833,(R (R Z6841 u44 44) u108 108),Z298⟩,⟨(R u29 Z1261 29),Z4778,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2021 103),(R (R Z5331 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),(R Z5852 u127 127),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4138,Z7249,(R u76 Z489 76)⟩,⟨Z1440,(R Z4858 u127 127),Z1440,Z1440⟩,⟨Z2230,(R Z5430 u127 127),Z2230,Z2230⟩,⟨Z3029,Z6084,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4352,(R (R Z7751 u44 44) u108 108),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5114 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z5540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z6408,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z6610,(R u65 Z129 65)⟩,⟨Z1144,(R Z4619 u127 127),Z1144,Z1144⟩,⟨(R Z1868 u108 108),Z5249,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2654 u20 20) u56 56),Z5723,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z344 103),Z3883,Z6905,(R u103 Z344 103)⟩,⟨Z1323,(R (R (R Z4798 u20 20) u84 84) u127 127),Z1323,Z1323⟩,⟨(R u103 Z2058 103),(R (R Z5352 u20 20) u84 84),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u120 Z2892 120) u128 128),Z5964,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u76 Z543 76),Z4211,Z7362,(R u76 Z543 76)⟩,⟨(R u29 Z1483 29),Z4891,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),Z5461,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3059 64),Z6140,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4394,Z7803,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5143,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z5575,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,Z6440,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35546 ok35546)
