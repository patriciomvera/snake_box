import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s30590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577798329) (lf 6789194543922755797030) (lf 57349)) (node (lf 8117414155484147122316) (lf 918841536971112478) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 7822338308443889827870) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130531059885998102) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10268778631) (lf 3293449) (lf 8781713129760258621496) (lf 10268778631)) (node (lf 15637880999) (lf 963880284506996808) (lf 15637880999) (lf 15637880999)) (node (lf 118210990497927) (lf 116559910174766) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892547) (lf 1130534360702631992) (lf 1892547) (lf 1892547))) (node (node (lf 11879440525) (lf 3506497) (lf 11879440525) (lf 11879440525)) (node (lf 8781505959783715651750) (lf 7822203197156533583896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845455) (lf 117660629778496) (lf 16040845455) (lf 16040845455)) (node (lf 16040943819) (lf 6493929528659879837704) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615582834823) (lf 3359103) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 95667980976156) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 792718755963994124) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107185) (lf 9445795893325266255886) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1204363) (lf 1153055660596461752) (lf 9076870032243798425638) (lf 1204363)) (node (lf 6509797401) (lf 918828892922937388) (lf 6509797401) (lf 6509797401)) (node (lf 864795044384964764) (lf 8264925065921484406828) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 1130522264732368932) (lf 6510338135) (lf 6510338135))) (node (node (lf 13624254603) (lf 3359007) (lf 127557845188696) (lf 13624254603)) (node (lf 1044936280432230536) (lf 1008923977362178134) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532535098123534344) (lf 8265006135112823734324) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15638241445) (lf 16846274670) (lf 15638241445) (lf 15638241445))) (node (node (lf 82814444134824463330082835) (lf 3375445) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702701) (lf 7527136356769936703512) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 131955086458956) (lf 16174948557) (lf 16174948557)) (node (lf 1080994218402152620) (lf 8707655911099364409352) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1253401) (lf 810737553325326360) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7896071240443822080028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 698140415144149006) (lf 53332287332377) (lf 53332287332377)) (node (lf 8892402629997261095088) (lf 6494001593950499291158) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11074117765) (lf 9445881521099734106302) (lf 9076689893756261417008) (lf 11074117765)) (node (lf 12148121765) (lf 11677491246) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 9371810775139363586092) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297))) (node (node (lf 11610988677) (lf 3375405) (lf 9002983994349209714758) (lf 11610988677)) (node (lf 59926672416781) (lf 17046986878) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 105565330604086) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 1130538759688732742) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 3473761) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174817457) (lf 8265105198911463276568) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 138005219033115) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 7969885227341442498568) (lf 16175194287) (lf 16175194287))) (node (node (lf 48932092846101) (lf 13087473688) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 9371900838335818137628) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493337) (lf 1044920335231418382) (lf 123709622493337) (lf 123709622493337)) (node (lf 16443547861) (lf 8707691947592964833302) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 10134610055) (lf 17248821441) (lf 118759604551736) (lf 10134610055)) (node (lf 12282355879) (lf 12214362166) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 7896026214343152943150) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691536) (lf 936845489918836784) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1215997190170861574) (lf 3424567) (lf 8781713156148537688168) (lf 1215997190170861574)) (node (lf 26941189316623) (lf 9371648634557661675544) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 7896107289032050409536) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1621357445551800392) (lf 1130533264412213352) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7822230218758660702340) (lf 3375473) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864341) (lf 9371657643955939688476) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1130517864806744072) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 81373390077966) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1008913529384468508) (lf 1269787) (lf 1269787)) (node (lf 516123) (lf 7527082316872943042590) (lf 516123) (lf 516123)) (node (lf 1007691) (lf 1044920335634071572) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 6789194542823244169252) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 548871) (lf 17248985273) (lf 101166210285606) (lf 548871)) (node (lf 855771350710796430) (lf 1008913529518686238) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 8855392005370522796062) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 1130537656955863062) (lf 6510321693) (lf 6510321693))) (node (node (lf 1122437) (lf 3162383) (lf 118760544075846) (lf 1122437)) (node (lf 15637815461) (lf 1144024264971190339) (lf 15637815461) (lf 15637815461)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 13288824902) (lf 1925283) (lf 1925283))) (node (node (lf 14027202703) (lf 3227975) (lf 14027202703) (lf 14027202703)) (node (lf 8781505959233624260750) (lf 6715425574329711493144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 9372026958916594040896) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129722712109) (lf 7674521149379438624776) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7822230220953321111580) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 16845471756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363537) (lf 6789194534027151147028) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1597587) (lf 2056435) (lf 9002839867066505691184) (lf 1597587)) (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 8855247897879028072492) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 1071946881670430756) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3178789) (lf 135254426697816) (lf 1155085)) (node (lf 7181033515) (lf 1144031961552699459) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 109963242962996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1099008067021611172) (lf 16846340214) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 8855301930079440338968) (lf 12953460911) (lf 12953460911)) (node (lf 1712329) (lf 123159530176596) (lf 1712329) (lf 1712329)) (node (lf 1080994217999302828) (lf 7969822176946659196936) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 48929945346069) (lf 864780748853870616) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 9371810766343270563868) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509781) (lf 747682759824424974) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896947) (lf 96767089967126) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1543577607) (lf 2105473) (lf 8707800048277673082928) (lf 1543577607)) (node (lf 15369412773) (lf 1080971125033140276) (lf 15369412773) (lf 15369412773)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 106390194929471084095537232) (lf 1130533259983028262) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 13758734477) (lf 3522861) (lf 8781623070961850581072) (lf 13758734477)) (node (lf 90673421238059478307651596) (lf 6346382606463792283672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1044949473161969744) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657349) (lf 3195235) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 131951596797976) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 1130484879457419272) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 8560262102494514708488) (lf 17114718439) (lf 17114718439))) (node (node (lf 48932092846089) (lf 878296495806578716) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953526453) (lf 123155772080156) (lf 12953526453) (lf 12953526453)) (node (lf 15101272265) (lf 1107970730014720014) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 114359276273686) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 134152767569976) (lf 13355901063)) (node (lf 15503646887) (lf 963875879145463872) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620096901296) (lf 7379562416274619760686) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827427) (lf 1130531061630828592) (lf 827427) (lf 827427))) (node (node (lf 10671480967) (lf 3211577) (lf 10671480967) (lf 10671480967)) (node (lf 34637770711055) (lf 7379409281792660979736) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027415751) (lf 7822338327135587500096) (lf 14027415751) (lf 14027415751)) (node (lf 16175145189) (lf 1130537662727225452) (lf 16175145189) (lf 16175145189))) (node (node (lf 30238650343447) (lf 3195253) (lf 30238650343447) (lf 30238650343447)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 1071941932593037320) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722499121) (lf 7969822180245194080270) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286299) (lf 13087506460) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 7527091324072197799966) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 747682760361295894) (lf 1810635) (lf 1810635)) (node (lf 140204310421687) (lf 108862657576996) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138821) (lf 17248887001) (lf 118758396592166) (lf 1138821)) (node (lf 8191210140077751713934) (lf 13087522846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045))) (node (node (lf 1253513) (lf 3424531) (lf 135253218738246) (lf 1253513)) (node (lf 12416589961) (lf 13691543628) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745223) (lf 7896026217641687826484) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 14496784472) (lf 1876069) (lf 1876069))) (node (node (lf 14027202697) (lf 3375433) (lf 14027202697) (lf 14027202697)) (node (lf 62126769446959) (lf 8855247886883911794712) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 116561655005256) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148748914294828) (lf 90169080578056) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 118209782210711) (lf 702645109250031640) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 7527091322972686172188) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 108861583835156) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1409359877) (lf 115457138711704186634747966) (lf 114361021104176) (lf 1409359877)) (node (lf 1368227) (lf 819750800632234030) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 8855256905078282829868) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 792724804284579878) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217805837) (lf 3309861) (lf 140753058660456) (lf 42334217805837)) (node (lf 11745452171) (lf 15033720928) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874766045382) (lf 131953475846196) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7047274567) (lf 1130517868967493702) (lf 7047274567) (lf 7047274567))) (node (node (lf 29139004465171) (lf 3277145) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450157) (lf 7896107267041817853976) (lf 1450157) (lf 1450157)) (node (lf 14027432137) (lf 9371954913417183887446) (lf 14027432137) (lf 14027432137)) (node (lf 13503584177088541573222) (lf 114358336749576) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 31337759301641) (lf 900803493190197272) (lf 31337759301641) (lf 31337759301641)) (node (lf 1405158271937331224) (lf 9371846795140289593372) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 123709622509769) (lf 10403037198) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577880243) (lf 8707655918795945803798) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764852231) (lf 70926084087873) (lf 9076770958549554233392) (lf 4764852231)) (node (lf 125905692565637) (lf 864791194952532022) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575929) (lf 9371909854331165917228) (lf 4362575929) (lf 4362575929)) (node (lf 141302345474265) (lf 1130538757541249062) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112711552966797) (lf 3178801) (lf 9445795929609149972560) (lf 112711552966797)) (node (lf 130303739076749) (lf 7084252369413516525592) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285802504266) (lf 8265105215404137693238) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577781927) (lf 1044953871208480856) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 3260777) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308953267) (lf 6715326497336932417564) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1130494775062216712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 6789077436038792790028) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 119307280507017) (lf 864780749122306076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515701) (lf 7895981169550786134046) (lf 1515701) (lf 1515701)) (node (lf 8265118743802991411352) (lf 747682760227078164) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 13798732086116386390102) (lf 130851950936086) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 8560226100085774745656) (lf 9740205143286557491204)) (node (lf 11879637157) (lf 1080969474624847936) (lf 11879637157) (lf 11879637157)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 12349300792) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1302671) (lf 3440955) (lf 1302671) (lf 1302671)) (node (lf 91277957943850287122169870) (lf 86871619387416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040845521) (lf 9371864829330008408128) (lf 16040845521) (lf 16040845521)) (node (lf 16175145161) (lf 1153052356893474926) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447049751) (lf 3228023) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 8855211860285916020764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1130538755527983112) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 111225898279995991999184976) (lf 127552879132686) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1286173) (lf 783715955963707422) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 7379562407478526738462) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 10403102742) (lf 1827019) (lf 1827019)) (node (lf 17249001717) (lf 129753378816036) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1138823) (lf 1153056760913527000) (lf 7969885243834116915238) (lf 1138823)) (node (lf 4362330137) (lf 864785697394393132) (lf 4362330137) (lf 4362330137)) (node (lf 12953559197) (lf 131951999451166) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 16845668388) (lf 14832803997) (lf 14832803997))) (node (node (lf 1138699) (lf 3391773) (lf 129756331606096) (lf 1138699)) (node (lf 828759099600830600) (lf 963886881576763476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 7379562419573154644020) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693605) (lf 15838961772) (lf 7315693605) (lf 7315693605))) (node (node (lf 114361021612172) (lf 3440973) (lf 114361021612172) (lf 114361021612172)) (node (lf 1369155863667154990) (lf 8264961083723387158552) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12396716473473078755400) (lf 139651399532616) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057823917) (lf 8707610875103090622472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551489900690) (lf 774708756306296856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 9371765730346996776988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1071941932861472780) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419314385) (lf 129752305074196) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 9463472261) (lf 141304358953199) (lf 134152230699056) (lf 9463472261)) (node (lf 55528894341157) (lf 1008901984982138926) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 7896071249239915102252) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 16845684774) (lf 14967038111) (lf 14967038111))) (node (node (lf 11610988683) (lf 3227943) (lf 140753863966836) (lf 11610988683)) (node (lf 1417261) (lf 16107462768) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 7822284278442500816950) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1130531063107223622) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801155093) (lf 3490139) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 7822338305145354944536) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 139653010145376) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 134149546344456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3825410069) (lf 1008913529116033048) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 112160655638556) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 936833944174329870) (lf 119311441666201) (lf 119311441666201)) (node (lf 13724904574675183108148) (lf 101165136543766) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9597689991) (lf 141304358904001) (lf 8781713125362212110384) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 900827140072210486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8657575985) (lf 139649520484396) (lf 8657575985) (lf 8657575985)) (node (lf 1013431976714764496) (lf 11812429872) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 25840603750407) (lf 3195187) (lf 8781713147352444665944) (lf 25840603750407)) (node (lf 8707709976289488486540) (lf 7895909108658213191704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124504285802504204) (lf 131953610063926) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13282160193960349040712) (lf 1130534362850115672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136348821) (lf 3162479) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 7895918118056491204636) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 1130504670667014152) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 118756651761676) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 972861642219094152) (lf 918841536836894748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526425) (lf 8264925058224903012382) (lf 12953526425) (lf 12953526425)) (node (lf 1007711) (lf 10403086356) (lf 1007711) (lf 1007711)) (node (lf 16577880279) (lf 7969930271034297679894) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1188989885655097348) (lf 3178761) (lf 8781623057767711047736) (lf 1188989885655097348)) (node (lf 12416589991) (lf 13087801408) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504451858498) (lf 8855337970971087274030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876163) (lf 972878684984377400) (lf 1876163) (lf 1876163))) (node (node (lf 10671480967) (lf 3350935) (lf 10671480967) (lf 10671480967)) (node (lf 131404458762415) (lf 8855211858086892765208) (lf 131404458762415) (lf 131404458762415)) (node (lf 13624729743) (lf 116561118134336) (lf 13624729743) (lf 13624729743)) (node (lf 7449976939) (lf 5534689829625983565832) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 7527055294175667142684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 738675560435449868) (lf 122610110881991) (lf 122610110881991)) (node (lf 111225898279995991730552880) (lf 9002947934765865107470) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 846763051944411276) (lf 819741998096760862) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 8855301933377975222302) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 936833944711200790) (lf 2056403) (lf 2056403)) (node (lf 17249001705) (lf 8781623046772594769956) (lf 17249001705) (lf 17249001705)))))) (node (node (node (node (node (lf 90117) (lf 16577667257) (lf 96768163708966) (lf 90117)) (node (lf 1302559) (lf 963857187447791646) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 7896125284738862252062) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1130533258909286422) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370119) (lf 3326217) (lf 9445795916415010439224) (lf 110511187370119)) (node (lf 15637733513) (lf 1008916278633300040) (lf 15637733513) (lf 15637733513)) (node (lf 15503909063) (lf 9371900848231422787630) (lf 15503909063) (lf 15503909063)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515))) (node (node (lf 14026924173) (lf 3522881) (lf 14026924173) (lf 14026924173)) (node (lf 8781442908838841073806) (lf 8264925054926368129048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065159878) (lf 9371909865326282195008) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040943787) (lf 6789077433839769534472) (lf 16040943787) (lf 16040943787))) (node (node (lf 118207768879239) (lf 3383707) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 9371729701549977747484) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1130500272888872972) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419363561) (lf 6493929535256949604372) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1335435) (lf 2056315) (lf 101166881374256) (lf 1335435)) (node (lf 6510092317) (lf 918841537910636588) (lf 6510092317) (lf 6510092317)) (node (lf 1564735) (lf 95669054717996) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1044925283906158628) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3408159) (lf 129756868477016) (lf 11476787339)) (node (lf 1044936280432214152) (lf 14362632278) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 119311039013063) (lf 8855301945472603127860) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443613413) (lf 16375832692) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3391829) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 7822284261949826400280) (lf 12953460911) (lf 12953460911)) (node (lf 1712333) (lf 139651667968076) (lf 1712333) (lf 1712333)) (node (lf 8855504637150434525356) (lf 101164197019656) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910037) (lf 810731500307120152) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 8265006121918684200988) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 1130485979371716622) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445818464106941382832) (lf 91269531746326) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 9445624775231123537968) (lf 11074183301)) (node (lf 11611185285) (lf 819754099167117364) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 972868789379727398) (lf 6510288977) (lf 6510288977))) (node (node (lf 13758472325) (lf 3391789) (lf 9076770970644182138950) (lf 13758472325)) (node (lf 59926403915789) (lf 17046683715) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 8265042165009354391606) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 1153059506604736582) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 3490145) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 8855401009271242670104) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 698134917183275016) (lf 5704933395) (lf 5704933395)) (node (lf 17114718443) (lf 8560181037701221892104) (lf 17114718443) (lf 17114718443))) (node (node (lf 3825410057) (lf 734173611149213724) (lf 3825410057) (lf 3825410057)) (node (lf 12416639129) (lf 8855401011470265925660) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1071941932995690510) (lf 14564368585) (lf 14564368585)) (node (lf 16443547829) (lf 8781478923887937257494) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11208351879) (lf 141303419248833) (lf 127555697705016) (lf 11208351879)) (node (lf 11745419399) (lf 13087719478) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151800) (lf 8264961095818015064110) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1130517867491098672) (lf 843877) (lf 843877))) (node (node (lf 10671480971) (lf 3473719) (lf 9445804952201567518828) (lf 10671480971)) (node (lf 61026184060967) (lf 6346391613663047041048) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 8855337980866691924032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621357445551784008) (lf 1071984265065775208) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7822230220957683957892) (lf 3408241) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1130522262853320712) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695761) (lf 7674593210272011567118) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 237595) (lf 1080971123422527516) (lf 237595) (lf 237595)) (node (lf 417835) (lf 8855247890182446678046) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 1071941933398343700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781975) (lf 96768029491236) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 155659) (lf 16443580633) (lf 7969822193439333613606) (lf 155659)) (node (lf 999886538786652302) (lf 1080971123556745246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490004101) (lf 3211535) (lf 127556637229126) (lf 13490004101)) (node (lf 12416491657) (lf 1144024269602144328) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852103) (lf 139649654702126) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 16845946950) (lf 1990851) (lf 1990851))) (node (node (lf 11879424137) (lf 3260743) (lf 11879424137) (lf 11879424137)) (node (lf 1450033) (lf 7084360455804573614104) (lf 1450033) (lf 1450033)) (node (lf 1071978771065127054) (lf 139650862661696) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722466349) (lf 7969669054559328321544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145171) (lf 3506559) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 8264952078723155656732) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 891797947766325260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419363505) (lf 96766955749396) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 7158066364012550996100) (lf 2056427) (lf 9076626843361478115376) (lf 7158066364012550996100)) (node (lf 319523) (lf 11544059948) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1130534359360454692) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957888523) (lf 3195173) (lf 140751984918616) (lf 24740957888523)) (node (lf 11745468587) (lf 1080987066810892384) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 112162266251316) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 17181139072) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 105563317338136) (lf 132504104607919) (lf 132504104607919)) (node (lf 16175079633) (lf 131955623329876) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 8707691939896383438856) (lf 1957999) (lf 1957999))) (node (node (lf 1677910025) (lf 864774695835664408) (lf 1677910025) (lf 1677910025)) (node (lf 35737953542169) (lf 7896107269240841109532) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764553) (lf 1130494775464869902) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577896691) (lf 7305703369191469744150) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617319431) (lf 70927023743073) (lf 8781587024572645507120) (lf 2617319431)) (node (lf 15369281669) (lf 12080930868) (lf 15369281669) (lf 15369281669)) (node (lf 17114325151) (lf 116559775957036) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490649) (lf 1071947981182058534) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049477) (lf 3359023) (lf 8707908152260916215888) (lf 95118293049477)) (node (lf 130304007577765) (lf 6420169582758764707864) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 112162400469046) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 1130531063778312272) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339658901) (lf 3178857) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170899) (lf 9372026936926361485336) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130485978969063432) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 9003074032256896827400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122774184073) (lf 783715955829489692) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 131951865233436) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622395033) (lf 1130538755930636302) (lf 123709622395033) (lf 123709622395033)) (node (lf 69826975260727) (lf 118757322850326) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 140749837434936) (lf 13356032135)) (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1130533260654116912) (lf 942183) (lf 942183))) (node (node (lf 11745222791) (lf 3277113) (lf 11745222791) (lf 11745222791)) (node (lf 61026049777679) (lf 7895918115857467949080) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988999) (lf 7896125303430559924288) (lf 14966988999) (lf 14966988999)) (node (lf 16175145189) (lf 1153051255569743899) (lf 16175145189) (lf 16175145189))) (node (node (lf 47830836387863) (lf 3277173) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 7822194192156302082076) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 1130534357481406472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084153393) (lf 108861181181966) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1302683) (lf 1144000075715338268) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 8264961087021922041886) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1130494776001740822) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 114360215797796) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1204357) (lf 17248886969) (lf 127554489745446) (lf 1204357)) (node (lf 2080612377) (lf 1144021518340046878) (lf 2080612377) (lf 2080612377)) (node (lf 4094009373) (lf 9371909846634584522782) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1130500274499485732) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3162391) (lf 140750776959046) (lf 13490135177)) (node (lf 15637881009) (lf 13690830915) (lf 15637881009) (lf 15637881009)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 16846094424) (lf 7315726437) (lf 7315726437))) (node (node (lf 96766553849992) (lf 3457353) (lf 96766553849992) (lf 96766553849992)) (node (lf 62126769446957) (lf 98966247473176) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 117661166649416) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 8707601867903835865096) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145159) (lf 878287699444989976) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418967) (lf 7822239228152575868956) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419347153) (lf 114359142055956) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2483101701) (lf 115457138711704186634616894) (lf 118759067680816) (lf 2483101701)) (node (lf 1400995) (lf 864786796906020910) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1130500274633703462) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887652997285959254020) (lf 3326245) (lf 135255768875116) (lf 9887652997285959254020)) (node (lf 15772016811) (lf 15033172035) (lf 15772016811) (lf 15772016811)) (node (lf 972891882211819656) (lf 139650057355316) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7047274535) (lf 972886381565771846) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801122323) (lf 3359067) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686381) (lf 8265042148516679974936) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 131955757547606) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503521126143666995246) (lf 118756383326216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346057) (lf 918841536568459288) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405158271937314840) (lf 7822338307344378200092) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101272279) (lf 16845488142) (lf 15101272279) (lf 15101272279)) (node (lf 9224480056519836713138) (lf 9002803823975835500566) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 2617434119) (lf 17249067249) (lf 9445705840024416354352) (lf 2617434119)) (node (lf 125906229436549) (lf 864791188510081078) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543153) (lf 123156845821996) (lf 4362543153) (lf 4362543153)) (node (lf 141302345474257) (lf 828759092217905179) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046286980775231620) (lf 3211569) (lf 8707908156658962727000) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 7379400274593406222360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493458444) (lf 8855401025763917086774) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15503777959) (lf 1130531064315183192) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 3309929) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308920467) (lf 7084261378811794538524) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 792718755695558664) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 96766418878476) (lf 1974385) (lf 1974385))) (node (node (lf 119307280490633) (lf 864776894858919964) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 8264916051025648255006) (lf 12416622745) (lf 12416622745)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 13798732086116386390070) (lf 135249997512726) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1188989884648439812) (lf 3482023) (lf 8707800052675719594040) (lf 1188989884648439812)) (node (lf 12416508069) (lf 1080971125838446656) (lf 12416508069) (lf 12416508069)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 16845832248) (lf 1892581) (lf 1892581))) (node (node (lf 1433743) (lf 3473723) (lf 1433743) (lf 1433743)) (node (lf 97318524510375) (lf 6420241640352802766872) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988943) (lf 7896161332227578953792) (lf 14966988943) (lf 14966988943)) (node (lf 1974505) (lf 1153059509289091182) (lf 1974505) (lf 1974505))) (node (node (lf 84023517546404981246148614) (lf 3252619) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 94568469331996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1153006725885853704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111225898279995991999184944) (lf 129751902421006) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1946329101) (lf 878297595452440606) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 16845553686) (lf 2056415) (lf 2056415)) (node (lf 16577896681) (lf 140748495257636) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1204359) (lf 1153056760913526968) (lf 8707836071577133973542) (lf 1204359)) (node (lf 6509813785) (lf 878307491996762156) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 139648580960286) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 891802896575283236) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3440925) (lf 134154378182736) (lf 1006739467)) (node (lf 1044936280432230564) (lf 1008922877850550356) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57729796874249) (lf 7527136372163099492404) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 15838699628) (lf 7852564517) (lf 7852564517))) (node (node (lf 114361021612168) (lf 3490125) (lf 114361021612168) (lf 114361021612168)) (node (lf 1369155863667154988) (lf 8855256894083166552088) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1513271052884082760) (lf 116561923440716) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507057627309) (lf 6789194527430081380360) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026202252887867526) (lf 878296495538143256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7379562406379015110684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 1098963530625744908) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419314353) (lf 8707836061681529323540) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 10000343173) (lf 141304358887647) (lf 135251742343216) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 1008913530592428078) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 891803996086911014) (lf 2089183) (lf 2089183))) (node (node (lf 13758472331) (lf 3260711) (lf 7969930297422576746566) (lf 13758472331)) (node (lf 59926403964965) (lf 16107044931) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874766045320) (lf 7896071254737473241142) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7986798663) (lf 1071965573368102982) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581233) (lf 112160387203096) (lf 1581233) (lf 1581233)) (node (lf 15101206729) (lf 139654083887216) (lf 15101206729) (lf 15101206729)) (node (lf 16175194343) (lf 135249057988616) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 1080971123154092056) (lf 5972893717) (lf 5972893717)) (node (lf 12416639157) (lf 9371864809538799108124) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 1130517865209397262) (lf 14564384921) (lf 14564384921)) (node (lf 16443662549) (lf 7305739397988488773654) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10134560903) (lf 141304358772929) (lf 9445795912016963928112) (lf 10134560903)) (node (lf 10847144912193109418018) (lf 963877534855512118) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 96718788228421268288241712) (lf 98967723868206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1153045214564942040) (lf 16845766704) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9961448981879698046982) (lf 3391797) (lf 9003074076237361938520) (lf 9961448981879698046982)) (node (lf 8707709974640019669132) (lf 8264843990133075312664) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 139650191573046) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621357445551800420) (lf 1130537661385048152) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 6641530511650192507012) (lf 3244399) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 8264852999531353325596) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716114) (lf 10402988040) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084202601) (lf 127552744914956) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 972878684850667668) (lf 963856087936163868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1515673) (lf 95668115193886) (lf 1515673) (lf 1515673)) (node (lf 778267) (lf 16845537300) (lf 778267) (lf 778267)) (node (lf 16577880247) (lf 8707836062781040951318) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10268778631) (lf 3211529) (lf 9445705844422462865464) (lf 10268778631)) (node (lf 11879637129) (lf 1144019866924638272) (lf 11879637129) (lf 11879637129)) (node (lf 12027736542807803314182) (lf 109962840309806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876131) (lf 1130522266074546232) (lf 1876131) (lf 1876131))) (node (node (lf 11745222791) (lf 3375425) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 94568200896536) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 9371900858127027437632) (lf 16040681615) (lf 16040681615)) (node (lf 16040960235) (lf 6789068426640514777096) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301511) (lf 3187075) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 7822203199355556839452) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1130493675819008012) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192107241) (lf 9076734911060837531662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990878240020267148) (lf 864780749256523806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 105563719991326) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1130517865746268182) (lf 1728667) (lf 1728667)) (node (lf 17249001689) (lf 9002983975657512042532) (lf 17249001689) (lf 17249001689)))))) (node (node (node (node (node (lf 155653) (lf 17248985321) (lf 8707655927592038826022) (lf 155653)) (node (lf 2080563215) (lf 963877533244899358) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 112160789856286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1071941933532561430) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004103) (lf 3195149) (lf 9076870042139403075640) (lf 13490004103)) (node (lf 12416589989) (lf 13422362691) (lf 12416589989) (lf 12416589989)) (node (lf 14430036103) (lf 117659421818926) (lf 14430036103) (lf 14430036103)) (node (lf 1990891) (lf 1130538758749208632) (lf 1990891) (lf 1990891))) (node (node (lf 11879440521) (lf 3547567) (lf 11879440521) (lf 11879440521)) (node (lf 8781505959783715651726) (lf 95667712540696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 999913480043151502) (lf 123158187999296) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9224444023324234301610) (lf 82472499068936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258023) (lf 6715425576528734748700) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571270) (lf 828747552983023628) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192074449) (lf 7969669061156398088212) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597579) (lf 1040507) (lf 7969822198936891752496) (lf 1597579)) (node (lf 6510092313) (lf 1008913530458210348) (lf 6510092313) (lf 6510092313)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3490079) (lf 130856380121176) (lf 13624270987)) (node (lf 1400875) (lf 14362001475) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 105565196386356) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 16846323828) (lf 15906676901) (lf 15906676901))) (node (node (lf 12013707411) (lf 3424597) (lf 12013707411) (lf 12013707411)) (node (lf 1450159) (lf 7896071238244798824472) (lf 1450159) (lf 1450159)) (node (lf 15101206729) (lf 8265105231896812109908) (lf 15101206729) (lf 15101206729)) (node (lf 1080994218401956012) (lf 7305739390291907379208) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13745439023113) (lf 819744752580083736) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 8855301932278463594524) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 738675560569667598) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445818463007429755056) (lf 7305658333195195957270) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1105927) (lf 9445881521099197104318) (lf 7969930285327948841008) (lf 1105927)) (node (lf 15369347237) (lf 864790095440904244) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 8855337969871575646252) (lf 17114325175) (lf 17114325175)) (node (lf 8657838169) (lf 1130522264866586662) (lf 8657838169) (lf 8657838169))) (node (node (lf 11611119757) (lf 3457325) (lf 8560262142076933308496) (lf 11611119757)) (node (lf 90671650296583557193433100) (lf 17047249022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1925323) (lf 8855337975369133785142) (lf 1925323) (lf 1925323)) (node (lf 15638257863) (lf 972891879123910736) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 3514795) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 117657945423896) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 1130480481410842632) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 7969930263337716285448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5972893705) (lf 711654507528044572) (lf 5972893705) (lf 5972893705)) (node (lf 1515703) (lf 117658213859356) (lf 1515703) (lf 1515703)) (node (lf 119311307448473) (lf 1130534357884059662) (lf 119311307448473) (lf 119311307448473)) (node (lf 16443416757) (lf 9445561710542689075222) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13355835527) (lf 1157564758318907584) (lf 129754720993336) (lf 13355835527)) (node (lf 15503581351) (lf 900827140743299136) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151792) (lf 8855256906177794457646) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 1130522265537675312) (lf 876645) (lf 876645))) (node (node (lf 11745222795) (lf 3506487) (lf 11745222795) (lf 11745222795)) (node (lf 61026184060943) (lf 6420178589958019465240) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464460) (lf 109964048269376) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 1130534363923857512) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230220957885309060) (lf 3457393) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93089501971846011145191444) (lf 6641602571436743295004) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 1130531058946473992) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695729) (lf 101164599672846) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 253979) (lf 10940022812) (lf 253979) (lf 253979)) (node (lf 94905178124558540946620442) (lf 98966650126366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1130537656821645332) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 101166076067876) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580601) (lf 108862791794726) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 10940039198) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 8265105202209998159902) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1153059503383511062) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778629) (lf 3244303) (lf 129755660517446) (lf 10268778629)) (node (lf 15637880997) (lf 954875276826345539) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 13959913552) (lf 1990819) (lf 1990819))) (node (node (lf 14026907785) (lf 3293511) (lf 14026907785) (lf 14026907785)) (node (lf 35737416622125) (lf 7379508360984463310872) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770662473870) (lf 8855355999663247949896) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13429734148749317144620) (lf 8707538817509052563464) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 100615985488007) (lf 3539327) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1130512367516958732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507191877809) (lf 7969786154746709934100) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1089541) (lf 2089087) (lf 9445561724836340236336) (lf 1089541)) (node (lf 417827) (lf 11543273516) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130537657895387172) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217674763) (lf 3227941) (lf 129757942218856) (lf 42334217674763)) (node (lf 11611234443) (lf 1080987068958376032) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 117659824472116) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 17181925504) (lf 7449944167) (lf 7449944167))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686383) (lf 9371810764144247308312) (lf 16174686383) (lf 16174686383)) (node (lf 1843409) (lf 139652204838996) (lf 1843409) (lf 1843409)) (node (lf 69826572574767) (lf 8781478916191355863048) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410071) (lf 878307490654584856) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937331252) (lf 8855337961075482624028) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14564384981) (lf 828747553117241358) (lf 14564384981) (lf 14564384981)) (node (lf 16443662547) (lf 7969786155846221561878) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764803079) (lf 70927023743041) (lf 9445669811227397324848) (lf 4764803079)) (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371810785588483047582) (lf 8265105209906579554348) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345490641) (lf 1130534359494672422) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 3408175) (lf 8781695128555888640080) (lf 112710479093893)) (node (lf 130304812916909) (lf 6641530511643681980440) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 8265096208204882935862) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 1071971070926241872) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 3211625) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308936883) (lf 139648178307096) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 9445795890026731372552) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462613) (lf 878297595318222876) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526453) (lf 9372026939125384740892) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 698140415546802196) (lf 15101272217) (lf 15101272217)) (node (lf 69826975162423) (lf 127553416003606) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1122313) (lf 3219847) (lf 7969885253729721565240) (lf 1122313)) (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 843843) (lf 1130537658700693552) (lf 843843) (lf 843843))) (node (node (lf 1171591) (lf 3359035) (lf 1171591) (lf 1171591)) (node (lf 91276186993368266130636814) (lf 8264852997332330070040) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040730823) (lf 8855355995265201438784) (lf 16040730823) (lf 16040730823)) (node (lf 15638241481) (lf 1153051255569866860) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832447000599) (lf 3342709) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 7895981168451274506268) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1098963530357309448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129454063665) (lf 114358739402766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 1144021518205829148) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 8855256897381701435422) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130500273559961622) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 118758262374436) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1335429) (lf 17248755897) (lf 129753513033766) (lf 1335429)) (node (lf 4362330141) (lf 783720904101576748) (lf 4362330141) (lf 4362330141)) (node (lf 12953559221) (lf 123155906297886) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 1130504672546062372) (lf 15101304989) (lf 15101304989))) (node (node (lf 1646729) (lf 3277079) (lf 118761215164496) (lf 1646729)) (node (lf 15637815433) (lf 13691805772) (lf 15637815433) (lf 15637815433)) (node (lf 57729259986953) (lf 8855256909476329340980) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 15570526312) (lf 7852597349) (lf 7852597349))) (node (node (lf 114358739894408) (lf 3375437) (lf 114358739894408) (lf 114358739894408)) (node (lf 1369129474381430828) (lf 7084369463003828371480) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 62128917192781) (lf 123158724870216) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6715326495144419672198) (lf 734173610880778264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 8264961085922410414108) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 1062934733606715404) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419347121) (lf 118757188632596) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 2483134469) (lf 115457138711704186097745982) (lf 127555160834096) (lf 2483134469)) (node (lf 1466531) (lf 878307492130979886) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 7379562415175108132908) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 1130504672680280102) (lf 1827031) (lf 1827031))) (node (node (lf 9887797121270128132100) (lf 3162407) (lf 140753327095916) (lf 9887797121270128132100)) (node (lf 15771984011) (lf 15033983072) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747592) (lf 7379562420672666271798) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986864231) (lf 1130522267014070342) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460909) (lf 8855337958876459368472) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 139652339056726) (lf 15101206733) (lf 15101206733)) (node (lf 140203907735787) (lf 127552476479496) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48932092846103) (lf 963853888912908312) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 7896125283639350624284) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 891797947900542990) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 9076590800270807924758) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4764917767) (lf 17249067233) (lf 8707908134668730171440) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 878307492667850806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862534705) (lf 131952938975276) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345441489) (lf 828759096714264624) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1171471) (lf 3244337) (lf 8781695132953935151192) (lf 1171471)) (node (lf 8707709976289488486564) (lf 7526974227183351070744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386380) (lf 117659958689846) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9076870068535266164902) (lf 1130533263338471512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626117) (lf 3342697) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 7379409283991684235292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262711230546) (lf 1130500272620437512) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856946281) (lf 101164465455116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007061) (lf 878307490923020316) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526425) (lf 94568603549726) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 1130500273425743892) (lf 761931) (lf 761931)) (node (lf 13798700558169410289718) (lf 140747555733526) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 8781587028970692018232) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 12886237248) (lf 11208532105) (lf 11208532105)) (node (lf 1728707) (lf 105564793733166) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 891813891691561016) (lf 1925349) (lf 1925349))) (node (node (lf 10671480971) (lf 3506491) (lf 10671480971) (lf 10671480971)) (node (lf 97318524477583) (lf 7084324427007554584600) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 8265096213702441074752) (lf 16040730767) (lf 16040730767)) (node (lf 16175145161) (lf 1130538762775740532) (lf 16175145161) (lf 16175145161))) (node (node (lf 87421443301523) (lf 3277175) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 9371720694350722990108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 698136016963354636) (lf 119311441748167) (lf 119311441748167)) (node (lf 111225344864161882050265136) (lf 140747018862606) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 85837127663780156267462668) (lf 810734798842003486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 7896071241543333707806) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 891797948437413910) (lf 1826971) (lf 1826971)) (node (lf 16577896665) (lf 9076689887159191650340) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1335431) (lf 1108019664322756792) (lf 9445705834526858215462) (lf 1335431)) (node (lf 6510092319) (lf 900814494413422636) (lf 6510092319) (lf 6510092319)) (node (lf 12685058205) (lf 7379481350381815316524) (lf 12685058205) (lf 12685058205)) (node (lf 1008927826794610844) (lf 1130512369127571492) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9597722763) (lf 3473693) (lf 135253889826896) (lf 9597722763)) (node (lf 1044931881714614408) (lf 14227767363) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57730333745161) (lf 7822284277342989189172) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 16846258284) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021595784) (lf 3539277) (lf 114361021595784) (lf 114361021595784)) (node (lf 11879702701) (lf 100065759117336) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 117661435084876) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 96766150443016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7896026205551489900678) (lf 783715955561054232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 7527136358968959959068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 1107970729880502284) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303419117745) (lf 7969732112650693017622) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 140749300564016) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 1080959579020197934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1130512369261789222) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049483) (lf 3309863) (lf 8560226107782356140102) (lf 95118293049483)) (node (lf 26941055082509) (lf 16107724912) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321931657363) (lf 3375457) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817457) (lf 8855392002071987912728) (lf 16174817457) (lf 16174817457)) (node (lf 16174948553) (lf 96767426125872) (lf 16174948553) (lf 16174948553)) (node (lf 17114734831) (lf 140746616209416) (lf 17114734831) (lf 17114734831))) (node (node (lf 31337759285257) (lf 10939990040) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526455) (lf 7896161312436369653788) (lf 12953526455) (lf 12953526455)) (node (lf 123709622493385) (lf 972862741193359374) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662517) (lf 7674674279463350894614) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11208302727) (lf 17248952545) (lf 108863999754296) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 1080971125167358006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695665) (lf 7084369475098456277038) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 891809493645049904) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1215988393071165446) (lf 3359031) (lf 9445795934007196483672) (lf 1215988393071165446)) (node (lf 8707709976289488437388) (lf 8855139800492854706200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298815690) (lf 7527172407557188288576) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13282160193960349040712) (lf 1130538760896692312) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638464533) (lf 8855148809891132719132) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573217428) (lf 16845438984) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684850667656) (lf 963877533110681628) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 6715425577628246376478) (lf 499763) (lf 499763)) (node (lf 680011) (lf 1130512368053829652) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 9445705825730765193238) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1122439) (lf 3227913) (lf 8707908139066776682552) (lf 1122439)) (node (lf 15637815463) (lf 1144021520621748288) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821732469624815622) (lf 112161863598126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1062950675384467512) (lf 1925351) (lf 1925351))) (node (node (lf 11745353871) (lf 3408193) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 6715398552731947221016) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966907023) (lf 8265105220901695832128) (lf 14966907023) (lf 14966907023)) (node (lf 15906726091) (lf 7969660047360073564168) (lf 15906726091) (lf 15906726091))) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 7895990175650529263644) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 747682759690207244) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363565) (lf 8560262105793049591822) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282651873428) (lf 878307491057238046) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 9371810767442782191646) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1130522263792844822) (lf 2056395) (lf 2056395)) (node (lf 17249001657) (lf 9076770951952484466724) (lf 17249001657) (lf 17249001657)))))) (node (node (node (node (node (lf 90119) (lf 17248985305) (lf 9076590809066900946982) (lf 90119)) (node (lf 86441664369572064459407374) (lf 1008895937332641822) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778629) (lf 3244301) (lf 114362497499206) (lf 10268778629)) (node (lf 11879620745) (lf 13423370312) (lf 11879620745) (lf 11879620745)) (node (lf 8486466154191170060422) (lf 123156980039726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 1153022670079524920) (lf 1925315) (lf 1925315))) (node (node (lf 14026924169) (lf 3162439) (lf 14026924169) (lf 14026924169)) (node (lf 8781505959783715618958) (lf 9371729699350954491928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074081079438) (lf 131954281152576) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1941613) (lf 7305586267904576503816) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 3441023) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 7084360458003596869660) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 10403020812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192074417) (lf 91269397528596) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1335443) (lf 2089211) (lf 8707691961886615994416) (lf 1335443)) (node (lf 1297089471254331416) (lf 1080958479508570156) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 1130533259848810532) (lf 8523604055) (lf 8523604055))) (node (node (lf 7453250302387237781643) (lf 3244321) (lf 134154915053656) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 14362894422) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 9371810779537410097204) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 16510050422) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161191059) (lf 3473749) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 8265006119719660945432) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 117661971955796) (lf 16174948553) (lf 16174948553)) (node (lf 1067481769849749676) (lf 7674674271766769500168) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 31337759301653) (lf 819738699561877528) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772813337) (lf 105563585773596) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438467608) (lf 1130493675953225742) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986913395) (lf 6789194535126662774806) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1006706695) (lf 9408965512754617893054) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 12148056197) (lf 878307492533633076) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 109962706092076) (lf 12819226783) (lf 12819226783)) (node (lf 8657838161) (lf 1044926383417786406) (lf 8657838161) (lf 8657838161))) (node (node (lf 13758603405) (lf 3506477) (lf 8707836094666878156880) (lf 13758603405)) (node (lf 90673421238059478307651620) (lf 5829873772398985314328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 109963377180726) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 1130522267685158992) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 3539297) (lf 117110136283283) (lf 117110136283283)) (node (lf 92487031301390908245950482) (lf 123155503644696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309199059) (lf 1130481580922486792) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 8560226073697495678984) (lf 16040943791) (lf 16040943791))) (node (node (lf 5973155865) (lf 878288799225069596) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 9371909845535072895004) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1098963530759962638) (lf 14564368537) (lf 14564368537)) (node (lf 1103514964915290292) (lf 108861718052886) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 130854232637496) (lf 11208417415)) (node (lf 12282290311) (lf 954870336271843392) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 100067235512366) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942181) (lf 1044931880975925296) (lf 942181) (lf 942181))) (node (node (lf 1171595) (lf 3178809) (lf 1171595) (lf 1171595)) (node (lf 25841409253391) (lf 7084261376612771282968) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472298815628) (lf 9371846814931498893376) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1908967) (lf 1130538761970434152) (lf 1908967) (lf 1908967))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 6715389547731715719196) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 1130533257969762312) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084186161) (lf 7674674275065304383502) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 221203) (lf 10469531676) (lf 221203) (lf 221203)) (node (lf 1564861) (lf 7084369466302363254814) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 1130493676490096662) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 7969822192339821985828) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 16443449529) (lf 114360350015526) (lf 1106053)) (node (lf 999903581552459918) (lf 10603749406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 8855401012569777553438) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 747687708499165220) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3293455) (lf 134153707094086) (lf 110511187370117)) (node (lf 15637717129) (lf 1080976073842098252) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453641) (lf 7379517383576880857140) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 16846028880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14027202701) (lf 3342663) (lf 14027202701) (lf 14027202701)) (node (lf 62125695688749) (lf 8264952076524132401176) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 112163608428616) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 8781325793804024987656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118208171532423) (lf 734172511369134104) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730988573316399126) (lf 7084369465202851627036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 936833944040112140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419347177) (lf 101165002326036) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 872488965) (lf 70927023792239) (lf 108863462883376) (lf 872488965)) (node (lf 1351843) (lf 13087637548) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 1130538757407031332) (lf 1843423) (lf 1843423))) (node (node (lf 42334217674757) (lf 3260709) (lf 130857453863016) (lf 42334217674757)) (node (lf 15772000427) (lf 15033172003) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 123157382692916) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986815079) (lf 936857584546742342) (lf 7986815079) (lf 7986815079))) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 7822320290746845429784) (lf 12953460909) (lf 12953460909)) (node (lf 1974481) (lf 123159664394326) (lf 1974481) (lf 1974481)) (node (lf 69826438324271) (lf 108860778528776) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972893719) (lf 900809545872900120) (lf 5972893719) (lf 5972893719)) (node (lf 1405154423445291032) (lf 109961632350236) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 119311441764505) (lf 1130504671069667342) (lf 119311441764505) (lf 119311441764505)) (node (lf 16577880275) (lf 8560081966206000955414) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617368583) (lf 70927023611969) (lf 8707836077074692112432) (lf 2617368583)) (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1130537658029604902) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112711552835717) (lf 3457327) (lf 8781713142954398154832) (lf 112711552835717)) (node (lf 130304007577741) (lf 6715317487938654404632) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 1130534362313244752) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 3228009) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 6346391615862070296604) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130493675550572552) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 6493929530858903093260) (lf 17114718383) (lf 17114718383))) (node (node (lf 119307280507029) (lf 878301993364799516) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 139648446742556) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 1130493676355878932) (lf 14564270233) (lf 14564270233)) (node (lf 69826975031351) (lf 129752439291926) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 7969930289725995352120) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1130538758212337712) (lf 942187) (lf 942187))) (node (node (lf 11745353871) (lf 3391803) (lf 11745353871) (lf 11745353871)) (node (lf 91277957943850287122169894) (lf 8855148807692109463576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027382927) (lf 112163071557696) (lf 14027382927) (lf 14027382927)) (node (lf 1908965) (lf 1130538762373087342) (lf 1908965) (lf 1908965))) (node (node (lf 30238650327059) (lf 3162487) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 8264916049926136627228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130537656016338952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926083956785) (lf 118756785979406) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1269899) (lf 878296495940796446) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 100066161770526) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1130504671606538262) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 127554355527716) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1597573) (lf 15638143161) (lf 140748629475366) (lf 1597573)) (node (lf 6509813789) (lf 878297596391964716) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 9371954882630858309662) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 11007123492) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490135177) (lf 3375389) (lf 127557308317776) (lf 13490135177)) (node (lf 15637880969) (lf 1144026463994478659) (lf 15637880969) (lf 15637880969)) (node (lf 57730333810761) (lf 9371765743541136310324) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 16846225512) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489046913160) (lf 3391821) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1369155862660497452) (lf 7379517368183718068248) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 7305658325498614562824) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7895918115861830975622) (lf 878288798956634136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 100066027552796) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 1130533258238197772) (lf 48934106603545) (lf 48934106603545)) (node (lf 132507057660081) (lf 127553281785876) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2483200005) (lf 115457101795695841518534718) (lf 129754184122416) (lf 2483200005)) (node (lf 1351717) (lf 918841538044854318) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 7822284272944942678060) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 11141341222) (lf 17114587351) (lf 17114587351))) (node (node (lf 10537246859) (lf 3211559) (lf 140753461313646) (lf 10537246859)) (node (lf 8633859947400709554314) (lf 1144037463741677664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258696) (lf 7527136373262611120182) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3440987) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607917) (lf 109961363914776) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 131956428636256) (lf 16174948557) (lf 16174948557)) (node (lf 16175194347) (lf 129751499767816) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893641) (lf 1008895936929988632) (lf 1677893641) (lf 1677893641)) (node (lf 12416639157) (lf 8855355975473992138780) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1130512367651176462) (lf 14564384969) (lf 14564384969)) (node (lf 13724904574675183108148) (lf 9445525681745670045718) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4765048839) (lf 17249067201) (lf 8781695110963702595632) (lf 4765048839)) (node (lf 1368103) (lf 900819985864613942) (lf 1368103) (lf 1368103)) (node (lf 8657575993) (lf 9372026947921477763116) (lf 8657575993) (lf 8657575993)) (node (lf 9445746397716005191888) (lf 1130504673351368752) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 25840603750411) (lf 3309873) (lf 9445777919608686968920) (lf 25840603750411)) (node (lf 8707655931444491223180) (lf 7822122132363240767512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 123157516910646) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1071975468972752984) (lf 1908841) (lf 1908841))) (node (node (lf 117108525670533) (lf 3244397) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731860) (lf 828747552714588168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856946257) (lf 108861046964236) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 828746454143238280) (lf 900805692213452828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581241) (lf 7895990176750040891422) (lf 1581241) (lf 1581241)) (node (lf 778315) (lf 1130504671472320532) (lf 778315) (lf 778315)) (node (lf 17114783987) (lf 7969885235038023893014) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1188989885655097350) (lf 3547567) (lf 8707836081472738623544) (lf 1188989885655097350)) (node (lf 15637733541) (lf 12885450816) (lf 15637733541) (lf 15637733541)) (node (lf 1630279) (lf 9371810776238875213870) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130512370469748792) (lf 1990885) (lf 1990885))) (node (node (lf 11745222795) (lf 3522875) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 8264916047727113371672) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681671) (lf 8855392024062220468288) (lf 16040681671) (lf 16040681671)) (node (lf 1908937) (lf 78074452492296) (lf 1908937) (lf 1908937))) (node (node (lf 100615582834835) (lf 3342711) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 6715398554930970476572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 698140415009931276) (lf 119311441748119) (lf 119311441748119)) (node (lf 111225898279995991998988336) (lf 7969930266636251168782) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 121506572181645) (lf 819744752982736926) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 8265006123018195828766) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1130512368188047382) (lf 1728715) (lf 1728715)) (node (lf 16577896633) (lf 8707836070477622345764) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1597575) (lf 1153056760108089528) (lf 9445795906519405789222) (lf 1597575)) (node (lf 4362313753) (lf 900827139401121836) (lf 4362313753) (lf 4362313753)) (node (lf 12684992669) (lf 7822203208151649861676) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 972867689868099620) (lf 1826911) (lf 1826911))) (node (node (lf 11476770955) (lf 3490077) (lf 140751448047696) (lf 11476770955)) (node (lf 1044936279761125512) (lf 14228676692) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101460473106039095304) (lf 7896071253637961613364) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443580645) (lf 15973179502) (lf 16443580645) (lf 16443580645))) (node (node (lf 1543675923) (lf 3244369) (lf 1543675923) (lf 1543675923)) (node (lf 106114751783085) (lf 7379562404179991855128) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 123158993305676) (lf 15101206733) (lf 15101206733)) (node (lf 1080994218402152652) (lf 7969786148149640167432) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7896026205551422750854) (lf 878297595049787416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7822284264148849655836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1130538755796418572) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107210014928) (lf 9076536757075279380502) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 10000375941) (lf 9445881521099734106334) (lf 7969885249331675054128) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 11678277678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 105564659515436) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 936839992360697894) (lf 17114587295) (lf 17114587295))) (node (node (lf 10537246853) (lf 3326247) (lf 8560262136579375169606) (lf 10537246853)) (node (lf 59926672416805) (lf 1144046259834699888) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679563) (lf 8855301946572114755638) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190675) (lf 3408225) (lf 99516071190675) (lf 99516071190675)) (node (lf 1974449) (lf 116558433779736) (lf 1974449) (lf 1974449)) (node (lf 16175079633) (lf 138004682096667) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735727) (lf 7674737322161552801800) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945329673) (lf 10201096216) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 116558702215196) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 1130522263255973902) (lf 15101272277) (lf 15101272277)) (node (lf 134706483601589) (lf 7969822184643240591382) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355786375) (lf 17248952513) (lf 114361557975096) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 12215148598) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 7822239238048180518958) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564909264) (lf 1130512369932877872) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1215997189164187654) (lf 3408183) (lf 9076870059731589120088) (lf 1215997189164187654)) (node (lf 1433647) (lf 85772107743256) (lf 1433647) (lf 1433647)) (node (lf 990906280989769868) (lf 7822320312737077985344) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1621353597059760200) (lf 1153040262265569368) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7822230220957885309074) (lf 3342703) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406036) (lf 1130512367248523272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 8560262104693537964044) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972878684850651272) (lf 1008895937198424092) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 7084360459103108497438) (lf 516147) (lf 516147)) (node (lf 679963) (lf 1130522263658627092) (lf 679963) (lf 679963)) (node (lf 17114783959) (lf 9445795897723312766998) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13490004103) (lf 3260681) (lf 8781695115361749106744) (lf 13490004103)) (node (lf 12416508041) (lf 954873085252239432) (lf 12416508041) (lf 12416508041)) (node (lf 14430052551) (lf 7896161322331974303790) (lf 14430052551) (lf 14430052551)) (node (lf 1990887) (lf 1071957876786708536) (lf 1990887) (lf 1990887))) (node (node (lf 9597722761) (lf 3473729) (lf 9597722761) (lf 9597722761)) (node (lf 7010555477762724118670) (lf 7084333434206809341976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040648847) (lf 8855401031261475225664) (lf 16040648847) (lf 16040648847)) (node (lf 15906726059) (lf 6124994647185017716744) (lf 15906726059) (lf 15906726059))) (node (node (lf 118208171548823) (lf 3416479) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 8855220867485170778140) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1130494775330652172) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107217) (lf 9076770939857856561166) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282651873420) (lf 900806791725080606) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 109961766567966) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1044920335768289302) (lf 1663131) (lf 1663131)) (node (lf 16577798361) (lf 9445705833427346587684) (lf 16577798361) (lf 16577798361)))))))
set_option maxRecDepth 524288 in
private def p30590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487612e83192323464445a521b87d60bfa90cc43907320fa422f489392f6224a334c6690cc6485e1bf825ea42b12fc28451a9845646a2398c82f0e6147763628471094e47728fbc6810d0600aa486c46b070e47ac90291f71219457623886c3094e4572909c6b708f548463eb868ea41f01348ff49778c76211a4a4c8f912ed19c64be89490ce125be4bd896e800b00140b9520d8456012c8d4c6bd235101e637d872280ef01dc0008078a417114c1d852098d7e463a903c2b30809481611586bf04bd467e11581b106fe467c03b520385c20972900c8f9121e468a8ffc46b0d76158c23e51fd889647ee31f820ca3f31e9c3ea495592aa22fa2c6c58d117d47de49d88bca3e324348f886d8a3eb1a143a851f38d261b7a8f8c93b12a547be171825c8b1b23e4487847a8b17162c2f7858ca3db01240b9800500e9475e1c391d692ab23e44aa86daa3d71aec2b4847ca3d3471c026895300ea220649d888087431b3c02f8486873f0e7c1f883a0a2ff08a48bf51d78456475a8f3c0f103314796115838104be464c37051e384560b8412e80db23c322e4446c9731119477e345867f23bb15f424351db8026003c0ca51d9845609748ce8074a3af1acc029825e912b257444a43798a5a46021bac37907d20dd28eac63508fe16128e9c61123a318b432c51cf82fe18e42c451cd8a56472e317865ca39318ec39e883ea273112489c419d8812102c6154199833a006c0cc51618fc24582482c4bf0a091ca6091815a8e4b172483945398a72172442e865e8b7b18442de86588ceb1ca433a8724918b259c46248c9920a23228e3c6b10dbd471615382f0841f0fb41f38633041d470e07a802a84df110c223826ea38311041cc51bf8246065a83ac6730cea1d42839c8610cbd41c683890750eaa41ca87fc2f1104a43fa8dec8f912a9230e8de88c290d321a44a5423d845200d4161823ca097048c0b050498c6a1802823d04920961d5482351bd92fe26128d7c145235d46ee368826ea373184c8c044d9887613628dac5e5236946de3178659236b17a4281466187ae119a32fc6610bca197a47bc98d07ca241447b51b3871a46c64c388e192f223828d7c61921d544ee223913a83ff07a40ff51ad8c6619622a3c5470f6525a64be8968a35708cc156802aa31f01348c751a98702097a8d3c87910d321a4483847aa34b007434751a38d7e11ee235847a85f30be441e875092d711ac02b847c8f731ee4457895d12d5468611886cd0d1d467e12f919da20221e22bbc12b0aee15428cdc62f0a09466623b8504a32f01cc455c8ab12fa21ea46ac97311a9465636e825d232744044a5519192f623428c7c46b08f601cc8c6c90712f621e26f2ce8306ba3792492c97912491ebe34788290f5e18028c5c42708b511e62358478a31325ec48351878bda17fc26f4b55845208f2569cb9b16aa08645694dcd836e06ac6e647ad90521eb28c2c8871159460e25f84dea30318bc32c47ad8f5a18028bfc35d0d2e00dc11f517d8456014c1bf825d22f70ebc8bcc8b512f6239a8bbc12302b945d631f844b108944162219104a2e7185c26f5171904e18dc3f68842a2df10fc41387d710ae210a106c1eb041921b6318886c89b30aac18f830489ab13542ea84d8a2db18142cf864890db209c42d843f108911a66828d37109a34e20b2c4c5105618ec3a1884507e61c120afc15f00260592233c46907ce119a435c00d10da21aa8b5c8270fae210c2f787b2a2d343d449e5121863e44828b3c449108d45963af86ad0dc1458e34b823ca29b11c48a65161888a21028afc39d0b120d242a28162a2bb15ec243475b8d5a1d6c370515b8f8a20728acc471094a1b14243515786920e6a8aad14f11d1454e4bd894a908f209c42348eb92ba23aa4acc94b09d725ec4ac44e989d213ac2c086009b8b37146e18600a2a325348a7c97d115545362be84a3090d452e09284049167048c021836d02c121be43788b2814f07bc053493192ba24c28a4c613097e147c26f514789de13b41825145904e09bc36686d1108d450e118826ea283048c0ca50ed8c2a43b289fc14102a200aa0fec61903f944f630b855ca27718f40f580fd041d44be0f4912ea273209c31d874f108944de11886d304dd44d620c8464910f25cc44351338b9e43a2896c1e92259255e4b989569253260c4945131913224fa497c97f118524b64a2892e90e321c4496512f8c3644b620c81fea2571bdc25d40d18c360342894c17f03b921064138840a24f1bec39051258646447a891c9650eed2606155830092cb26044c1896090e721cc4b25121882e117a88fc3d508bd44761e590f0a23708cc11a8404a2330aac16c510b884a442a44cc97f1131445e120841b05a544562058c4691b723f44bf88daa22711cc23a8600a22315042b7510f883a052c875510d83fe07ec20e8160a2170d141c6510987860772883c15303bd44160f5817d0419440e454910192f622d2481c98d08b621de43b8902a1ff43fc41a4081878602040c081dca1ff2624467c967119d232e4c188caa1fb048c01550fb83d6083a87cc247053d22864c188a0a1ef262c452c945114943d64c18980a1e70f24878c41508bd43be20d82d481a307a406890ed883e07fa43ac875113d07f60f4814d03f943ae0f481fca1d3025c0ef50e789821372872c4c50a05) (ReplayFast.packedGroup 6 0x15e297fc02f231d4bf638182b6a5f71d4c37052f98d2e1ab43af86d925d14bde017804700e515e68de80728aeb15e42ba8600a5eb186c26e52ad8d5a4ab227ec69b25d113e627c84fca3df1ae48f752f38d7224ea978c35f0d3608fa977c4c10e0946361a4839ca2ab45541d74071808e484c8c68070a5db123493f451b91e6146a975c04f25c94ba601a82bd16a94b9e029837f24a14b9604d929ea5c724942f152e188aa0eb296fc45307654b768a886e0a5b70d24220839ca5b317942c452d782f204b236cd14f0db14b564a986e0a093151482452d38bde1962968c35d22fe45541d9521d809e0b84359921ca59f105c22f92cd87e60b62965c6350b094b2631e820ca58f052c962c41d09cf186c87544e189c217a427352c3a30612fc7cfc5e50a050bf617e86cd22853e767ce85651f3d492e02a924aa5830efc22f409f8dfe027a484c05124260b9448452bf85661a3a36cc94d0db147c68f8847aa57b17d42ff8504a5771a7492152b98cfa1c7a04fc09f056d4ade21e8464a56b1f142ad52b38ab605828ffc4450809242e8ff85631215485e0299216a56318bc2de52af8c221572956c47b0eba47c2955d18923454aa631f90faa54f184c26e52a5828e04b2951c6950dbd4a862f8865ca53f0b84922529d9022119a94dc41921d53e7e2b48ffc9f3b3e742b18f9e9217242c49885a6a533110c104529786fe480294ac34b02594a4e118802a9feb17c432c46e38aca159c7fa46e18dc6198c37052918c66082a947c05f22c54a3626180a6a517386c70e8600a51318f4105528786fe0e047cf5247809e491a942c6b304b94a0e3658486a3c3252c36d40e184ba4784070528190421eac40f527f80a248fa45fc8bf234549f634a86e2a4f7048c8f252798dde1ffc40587b30d1d49de2f785f70a0949d6220839aa4e702dc015527190c2119a937c63321f5497630a841d03fd496642a865ea49318540fd524581be478412e523fa3461afc17088bf921e22fc12e5235a30218bc9335195a32a3fb2915c85f08cd47ae3178904a3d318f422590fa95b72c9c576821515b547960cb819b088618f487d51e3900a119a8ecc6d3090d46562458fe8a2c71b1424348f5a30218bc47a5145809e478a886c6b323c9442e02591d8930712548f4497f83d244324bec6b3232925ee349923e92f31acc92449758d6649724b9c1eb24b1259e025923492bb08c48a24949892249124a2c047248d250e1c089488a17012c285493b8096480a334c0530cd1243602b890c927311ac8f5493780ae48aa17cc78b05f124d61149162847708a411d423f845208fa0fac1e303e924ce1d2910a840f079410342598456096223ec46b08f90976115825c84b708ac12d4831904a20c241bc825106d20ce4128832906b209441a48ef928a23ba48dc945128523e64a2891a910723e4441488f9276223a489c967122504864bc812091b325fc46c486792fe219a48bc97f122d23c64c188f091bb260c46e491f92ba25d2479c973123d229e4b988a6868f25f41a3488592fa2212006c97b0019178e49b85e291e324cc2f148ef9272178a46cc9350bc50f9647883e4912323cc1f2486791de0f921a3c8d9068d04864488120801b219c006526d8d0a1c8290fc1e9243d484e0289212a4d718548d651d38b52474a8efc06923bd481602b9204a41f124c907426f846209ba2a3c8290a8d08f634c823c8aef11d42bb51c9904e47228d1c0572345448621d9120a29b01a48a650ed83d243b2096c1ed02591ece41487b2856f08cc15b483f904e20fa421c82710852116413884483f307a40fc41fb83d207ea100c1e90401095611782548e0b20ac382448788e2121a1aac23506a9154623a8550841707ac105421183d60842104c1eb0411459e31d9166a4771b3c91d5171888a45c28bac82722e944de0359136a4d30fe41f9839aa4b705d401542dd878a066212fc6b30456496c12f42d785ae0fac16e52678bd21422932c7410f41199633286daa4c71d7c36d51538fce16221d0c4a908e215ec1d049078bca23d62f48504916b1ac445a9153238d227e44f83e5128a23d245fc8f9117d22d6115846b116a241c12f847d06f615840cd519584560b8c3af9194a327464c36e52618df643922c6c6b10b19497e3588868a4bb46a492dd1930dbd4966118826f0411248e4bf8922a4af08c414f524b88d6492a92ac06b08e21b4c25d8486a4a708ac175825ca4a308ac12f521784561acc90b51bb80ce08c41cb91baa49f1ac423d524d806206fc03a524b8aca11f2924c76b0dc147be11591eea48f1acc90140a181421802922c695238d490e37d871ea37b220c8de86dca48346f444151678e9e459a91fc7650db948f68ce806ea3bb01a48ee44fd89fa180291dc47100d2160c24352398c2e157a91bc97512ba22ec8d4494980962522285c1bd06c248d2283c5070be2142a91ac38122f646a2444c97b1111256e4b9895aa467464418b52318d7e015c11582e324614876115921ca41722d44bd88e7241548c637c825d12bf1ccc45f88f912bd48be31d911291db260c47683e4a45b1bbc34752038456480a915c37f2409480602b9201240948a68f080de92931af48d487a70faa252445f52278fce0e7a900d201117d489620b82d2a4471fe423352218fce162a484c0df111a242290fc61903f5)) (q (ReplayFast.packedGroup 6 0x514623a84710b0d513e31c87e703221622380c82b0e021802a26c23304620bfaa25c619014a027430083ef03fd51260c4818f0055511e311882503c6182446c542386da508aa22c2b10609510e23984dca883110c31c8191041950fe31086231a0550f6221817d041150ee31c817f041550e631c817f041950de221818d041150362d7940ca86b148490a40798efe01e29cac0ed090a141a569d39517fe2b4c10c8b36a86710740548f1695a72b4c6725431864a046aa17c5b306f14e9631685b30cb143de21b90f6a72b2b4c5ff93a527294ef6048833f27794e569ca8ce4a85b1f84222942b8c76210a164c40b061a0b229c1c3eb07ce098c9c1542981220cfc08e54278a46460aa12c6a30e421a143e354238d4e0952a10c6f3103d507e2ee8556a83b18d4242850ca8371124183c7df0c6e210a181c30707e60c0aa0cc14d243d4fae20e93eaa82f214c3ef91c8a82b1f7c8b342c9854e0b22a09c1f5282302a408a54058e7e5012a07c16701aa081aa06c14d0ab9502e4249374a813060c0ee54078d420952a02c4491089500e30a910ea803261c41953a595a62ffc9d2861527714ffe06381faa7f70c940818304a74b4e9467253f38b9a4dca9edc43f10b64fca569d3db15a64fea9fec43b060148ae1ea922aa7f70f549158d16a7f31534096522b867a48aa892c43b22494fde2428904a7eb0f649e553df8c5610dc3e793dea7e710541e58462a7e30c3c153870b01620b229f3d23b23b20e6a9bfc72d1a1f10dc315883498f718c432d4ad3a7b62ffc56993e71a1e4dfc1ec841927da31ea9f7c4c7014d4fb621d832908bd343e9b888571a1d4fae0a581f89a1f4dfc8978d19086618ac6878c46a7d314545744d0f9a2a343c425870b0a2a4d929f3d3db0b9a21849bb511d887644728fac67f23e94f9621c845ea7c718541bc53e1854e4c4a9b2c30f26c946c68d88836a7bf05c441b90f7a1ee081a9edcbff26e221849ed53dd91da230416353db966e086c68a53d98c2a4dd29ebc3cd08c54dc61eb9334912310bc0f283e5112223844679370a7ab217c9aa53d38a564f462e6865e8baf135c2eb8648a79f03cc18253cd87d60f9c1f48261060220e41cd53cb8832118a9e4c33d08cd44be063912ea78f10ec1958464a23b0ca488e53c5854e0c3c16453c38c62215432d53b58c2a4ed29e0c4bf09b94efe297811aa77b0f6c37982a2a77702441e781dea77317341bc53ad8c2a215431893aca733131c9cc53b7885620ca9dac85d239946e629a91b8a58310e496053b381e60bfa9aec85f26b92b4e5698bfea7634cc42b753af877a117a9d6c52d0cb94eae29a86130cb14e76060939ca7530aac19080f30e9e112418253a790924dda9d2c215175d4e8e0799234a74309041b7539f8e5a20d29cec0b900554e6e42a9376a733039c05353978662090414c5395843a34529c9c26707312b4e569821d1a2a2b4c10a9361175d2b4e5698ce4a72346c4419537390ba4dca9c7c0c902394e36308837882a7054c2af538b8c2a43aa9b0c41f26c14e262a4812ca70703ac17f53738a7e197a9b0c615265d2b4e20b8ad3066a4d8421f911ea6e30e2410282eca6c33464569937326e24e0c19a912118f6119c424862b086e1cb441a8989131621cc48d8d15042e4d845d793890e0e03149675389882e07f42338d1508be10e41f9884922421d4c6878d11018a145430392cf05a61dc432486a50dae16442c9871f1a26024433e81dd0542060c8a15361842e4d829c3c14b06e54e161208370a7070f645695347882e0c7c9a353818a8a161a9b8cad326e2217c68b537f9a2a085c5d7537d89061a3a9bdc85f26f30f6423353778a5a197a9bac52d23954dce569886126e30f649b7c33508cd4db62da9180a6d7054c1b953698c2217041bc536780c600aa9b2c72d15d12b4e5698b36a6c7217c232535f92361922569c1a10426086c569935ea6c303445d7535f9a2a4d7c9978baea6bf18545d7535d879a119a9adc43f2247215c2324bf180d24502574d12310692b4e20b841f15a62fc410f821515d12fc658f821317e14d663199104a6af233c177535588720f04231533b888e4cea9a9c3f905a94d461f982d4a69f10fc42d8464a69b0564875534ba66220da9a4c329268f10ec232534588760c129a1c61525354d063e78832a673218499c533f881e182c058933d827607d299cc5bf26714cee077926ea673184432d533787aa4cd619d8466a66703bc1825331925a262a997c0c503fd4cb6169932b855e1c7a878c439076a43c2994c437040e20cc0b387c907394c9e13082fe9f4b18548964f178c2a07fa77fcfa51e2e015c02a8efe9e2f3e9478b80531e0d3e96024804b009a3e92947c1cb237d12ae255928ea2ab4bc41af9154a64b011c0375323807e058c0f481f70c0143f603090fca6431afc12e5197a32e4ba2092c12506a94c7e03182fca63b00cc8cb9308a6371acc025928524a20d1421682f1119e224298cc6b30d2e1db436e531792a61b7298ac93706fe45ea174c6b30dbd0b9e34b80330d66011c43d8879229e440449a823f128a4a149288345081e0b9c174931391da230416453118d360d8c03788ab047d4c3e22a83b2a61b21fc47583aea61724ac2b553098d2e4ba2983d2d500e54c1621c911ca5ab220496a53038d62125401993018d2e) (ReplayFast.packedGroup 6 0x17d42f685fb2516128c75d4949872239646a18d691a9a128e3af86ad0d2e516c9844391823e356c72c83ff07ea12546c38e9f1d121ab427783051b62026c023929f1c6e09cc4f742fd90f601ba08fcd5b1b0e00bca2f8bad1ab639644a492d505fa361c0f781ed045e0e44238802b00860ffc1fa84ef228e343443c910111263a442518c791b86011c4a28e4b0da647648a68561023d31e63af8c7905ca36c208fcdc31bc638144a2811f034a392c0b9837b22853436017807725ee01cc0d08dbd00923b7c6d04bada5aa287c6ad88b1a4f2361a17ed2d51cb2356c17e875f116235e46cc803309da51746c542fda5aa0e4472c8d5b12923644a3282fd175a3b5c70f4bad87da0ffc16981e909462eb462280b10a4634326c8cd911af21a5c01992931b161ac402691f0a52713b46cc86ad0dba490494952d59b0e1b5c0f592d525f312d456952d58bfe17b445884df022e1a941c8924312923a4472c8d5b28ae22c672c8d5b129249e417e8e1711623b5a1c8cd5b1b0e4b54a3042fd8dae17fc2fa85ed0bf64a2c98e92f90096011c0248ebb1c7636d46fa82fd07220a8aa33ce8928cb483c70b5461805e517ea2e8e88a5ab252496a8e909daf4c7497c80471dae13fc6de52d59cb2356c6c388b11c2e39646ad8d8725aa515e23881ed03de08bc01580431d3e37648b2802f12a6220403b84eb03424c0e76f8df0a5ab1d4c96a802f00ee4bdc03981a100923b7c98148b1a6124c7497c88b1008e0124440807703423b7c702930389fe3682949c07700e606840248edf1aed49e6017945ca41f013498149c98bfe17d4281497d80ae25f2484c09b121125266ad8e591b0e49e437091650eda1dac74f8e8d1d56272443c9189143e483c4a48ea70fe23a8a93cc02f129a254c8a78881261201dc0398e170392012c73882731c6d47de37d91a0a37b08bc118829aa32307a40f58993132e08544d64ef18a52047276fc1ed03d615f40cb4ec58d5e1b7a759c04d1cf3072403a4e75940e08545364e2583da07bc8fb4dad8ef6490a61ec67d0e4d27260e280768eab005400b83fb0bf61bec93c4117822e3962387c7550db5045e08b8e988af307ac56944eb8092069403741179392045c0448d5a822f361c27589c9005a045c3878a1f187a15e427a8dc08af301343b28693092a1ac42bc4c3d9d2a1d9434984950d6246f497b4a1f89da3a224abc49b09fe3ada387c06d0239045e27589c9005a1c3c34c8a1f022e01348cb8711891e3a3208bc69925d222b44ab82c100da045c27f8eaf0ed2133c3884a1f8e1e1a6497488b1110213ac4e4802d09da287c8cb92f7009a13d46da4a1f87da287c16083ff05b23a242498e911d461e14712881707da08dc1fd8371187a0d7c6154c3d90223a1a50fc69925d222c444088ad110e0b0401683ed07fe0b641fa8c3d016a001c04d919700de3acc3c28805101a202c2308a1f0926072473a84ff1b59287e73c8a1f1dbd3ace036811709fe202c7628eaf09323aca762c48f09263b1261ec3ed07fe0b6461e4e258ece315261ec2c107da0fd4a2f8785100a20342308eab1ce2287e3b3845518791c3e16089c9005a0fb41ff82d90e1e385c0218247051a287c7388e371bb206f4025806f10f244048d487f31d4d287e7388ea31bb20d84615470f84ee385a386c7bd06e513ae38689c9005a287c71282bf0d322d5445488ad09d6255c74f8e250d320afc16f83ff07ea1be43ac87330e1e1adca2f91471d113b368a788d29c4b356c01e8e16943f0ffc1fa870d060a0b7c4e4802d143e389470b869916aa22b446a83170eca1d643b387691dc636647788ecd09de3aec02691970926204476b4a1f87fe0fd43868301060a272402182df005a07ac50f8e9f0eb2361c160831711ae22040378dd9034206940de8df11ce236561c891da943f01340038d871d3e1d64160831711a6221405a8e8909de517a386ca1f1c2e361c50f8e9f0df238943ac8699047a22b44ab870c94430b9418b4a1f9d3e27243ac8043007a361c1608d5b1bb2287c71b82e30d72012c18b919104b9287e13982771ce23a540de86ad13de25ec920807693df0fd41fd8489092a126c24e8e891d1a3a4489b91d90da645342bd839c939339644e48e990582361a4e4c3ed07fe0b6450f81ef03da08bc015867904aa07a41fa81eb13de272487982151435287e50f83ed07fe0b640f683f503de3964a308e2514420c041188a2f005528867128a211b2a3a64a2c8a210bfe07b42fa81ef099e515c766850305c611c49498e3ea8af07b40f7852f28ca00aca2b8a26a8cb28a4a2bc7591d3d3656a2c81ed03de36546cc875905c635f4118802b145214bca2f4e259c4a515c6ca54618bfe17b42724e25857a0b047124dc59b8a0b941708e4a9b8b17fc2fa85ed0bf636a41718dc4943f39641f683ff05b20fd450f8e9928c20bfc6c382c128b2518e71b82e11b61518674c83ed07fe0b642ff85ed09ea138c27a8d870582517c5104a23812a1bd425a4a2183da07bc5108a230055517e74684cf1b0d287e0f681ef046200ac50f8e98a8bb1ac48c74a1f8bda17fc2728a1f057e28baa2dd14f129a1b6a50fc4711b0e0b0451184cf1d1a385c744827504ee356c74a84950eca287c29e8a28a8b307b40f78a17142a00aaa2bc2bf1af1515613083c30541514e38987170d1d))) (q (q (ReplayFast.packedGroup 6 0x36d415c82d1008e386c03988ab12691fde28787f68e473a6437d804101821c8c744890d1c2e1db49074723808200fc391887b00e6013474447239d32453c6ec94671c2e1d4c34b823f0e460d8c3518ea29213003472c890928bd243626d8e8c92133a640f481ef000200b40188e9f0ebe3a24a338dd905a2508c0698ea309b61a549568e8c91630b4406947f780da07ac97c400d80f224240318e3700f2242403188b1001a36844ab8061008a1acc52a802f1b02362c6bb890d1b3225f48cf86951b0a1fdc6cd4a558d6601e4022807310f244049428a5505c6463c72e4a558d66463c75d495780f201147338d931c8e3b8c0178dc29163242427a80791212018c006895711623adc6c98e47005e4822458c00d1212255c458800d00f2011472e8eaf0eda29524abc9571d921254757490d9b2635dc6be8d9d092a243252aceb71b163abc017849b260d24260068e8900f2011448484950d62295403392ff0d6212546ba91a725ed295624a8079008a29540178d811aea48fc6be4a558d6212548c749099d32399c6e08d931b1e24247718a550d4a00342ff85f51b4a1dfc2824da58df617fc2fa871f0a46141252ac00d00f2011452a8da100e621ec8a78da51b5136e613182fe9b533adc72e923d126a386a6d2ca55001a3684a2e8e949b433a246c7c4951d2907566d292131c51003603c806d00d60a7403c806500d601a403682a1001a13b472c81d51b624bdc43c91011c6e25149798ee283ab36446d88e95230a38dc6f881d5128a376445e888109d50036036807900d60a840328069008a39646c7800d1b82126c6dc400d80da128c6c98dff1c8e387c764802f013612640068ed110f207542758de09b1f0194034806b008a363c6c98dff1b82391c70f94649b1f0114035806900ca363c2ff85f51b4214226c7cdb91bf2363c71f92f7005e026c17094629b43007474c86fb0d4a007c365868f00ca01a403580450eda51cc6d48da11aea1acc017807310f22204880895323ae1b746e486950f56371aa39c06900d64bdc43c9101248e38da97bc07725ee51caa3ace3f05c236e2718c71f0a3a14126decdbd1c6151ce0d58d76a8e306140ed42f585ea14324f0d471042a08744f0547193aa085c5374a0993fa271c1118a08a8df03fc0828078a8db137c33a437782ba0dda08bc1ed03de045aa35c1ed03de1a1c344802aa8d312240395465805e4bdc04d9463801a21e2a30c2e103620dfc992919d04b151660f681ef046201ac0155457836201da972c5c30971491602580728cdb00f416d40db85d61ae4922400d84562224880825d04b2036c336816f00194b5624d86b32601255e2478956a51706ac6a15185893a3a42766c9a9042627ea47fc8c511fd31862ff85f50a110c5e9848ecd062d28de3c8850294370b8c91991ee933b0e1c63040ab8fbe161203cc0790a4602aa08fc9cd042e27ca03cc11f011201e236cce891d2a1244748407983da07bc03c81178cf219ec0154079822e047c05583ff03da0fb40f7928b00561a1c03c8791051e461203ccd8703de07b4945802b0d0e045c08f80ab1cb20fb41fa86d900f21c8c3c98a3704fe09d4230899d1435299622a8a64943735e450d4a3787fe07a41fa8301020e37144e69459016228da36ccd8703de07b4945802b08e2047c0558e590bfe0ffc1f685f505a609d496a8e891c6e1ac402b86d91c6e13d49728db0a5ab11c47238eb70d7e015c96a84f525ca370296ac4710bfe17d436c52938d664baa945c117023e02ac72c83ff07da0fd4117823105a601e418081071b8a2674a2c46d9820e1432055ce8d023e02ac1188e5903da07bc6c3828304ea1b6423894568db33a543b691f11d12385c35893090d2e1b628f8c48d1d11388e2388502933b4a4c6c340ab823e0ffc1fa91f101560c044e4847103da07a40f781eb011200ac4f889cb0122084c4ce40ab81564b54711523d8bfe17d42f685fb1b160af494551f181564b5472c8e231c6e0b8c74f4e2389fe3a22055ce5928c602aa70fcdc105c2391a055ce591b0e0fd41ff82ff07da48f416981170bfe07a42fa91f10cf61a2450a89cb057a02ac7078da5009e142406f888f117a387c70792471c4547c696a811f03da07bc8f89457811200aa96ac4771d1a047c4e492d5263a123474a531d812a15e296ac1170df60fb41ff923d05a61a7470f529f8d121c9a949c2bd1c2d48f608f923d1cb149e64dc89e10426282291ec1ef03da08bc01e802b05160fb40f483f503d6117c738845313fa27540488213232147c62388e88a30b0b4c3914ed788ee2722743c69d0df6387e3bd87209c0b3a4424c8e8c901b1a741fd85fb0df61a3c40688010f65370e039919d23dd047e08f811c9a87012c91e91ee823f047c6a18e9483ab07b40f4804306d207540ad4dbd9afa392c71d89091b51350e0f781ed07da0ffc6a182d3045e045c3c8869d0a46090c01586870e3d36460178d869af3114c22c8e869ad317fc2fa850c9a87148c08b87910ce9343635b918e98f3013c94f40b5a30a02d25d6ce8909263a4252ac033005e35e24a4c04328450e461c0845514a9047e08f8391129228866ad8495143d2526251811e8723047c1c884a39ab6126c7464391823e39641c88949092a361c2518e9f09de1d7c70b8db1057a4c247668a2093df14bc5bf44a38bfe) (ReplayFast.packedGroup 6 0x1be00688111cb206941ff83f5060201e40f683ed03de356c6e2803908ca0a5c6bc8a33146a00aa022ce990ef617fc2fa8a36801b3a642ff85f5001a011406d81bf146e3a64037804501b6003403881bf0d3a17fc2fa817300c614320b9c07928d605ca0dfc69d0df61dec098807902e71c7c26d81e080e33a64006804501b62eb4036817302623a1c038807882e7036c4e48e9900de036c72c85791ad2069403081d481b711c4037945901b6012c71b40db808a11c40379459001a01b40f681ef01b613bc0328e05005608bc0b940db808a3a64238806f28b2003436283ff0bea0fd417f80db0df61dec27681bf0ea23814408915d1085036e238806f28b2011474c800d0d3a036c252806923ba51ac70285230f221c7a06dc0031c6e36c406d8e9e894b11c403794591cb2075671b8e9f251637c2022c00d03d601140ea84a515a5011602281d583aa3a22022c06f001a01b40f681e90bea17b40f781eb08e25164022802b045e3a3456984a71d2219640e28643136e277c5038299042a0f5453640458bf6003474c847100de516472c83ff07ea011403282ff0a3606fe00e86c508e21a740df451b9d3e3a340f481ef0ec21c8c15c80d3099238dc8f7851b11711c8e50d8e368bf717ec72c81d500f2461c0228e99001a1a746c5802f00e621e488092bd00c638ec8f78dad1d7517ee0378e5900f2011400f800d0d8a516403480651b221c8c71b8e710bf637c2391c079003a007c74c880d18c117eea308db0837f1bec3bd8751037e1a3a0eac1d51b2207540198e171d32003403781d50af200c402684771cb21a7403681ed07ea07bc0f5822f05a2095413b828d1bb238dc73886bf24fe467c6d88df100c243cc0158ad3038612cc0e791908af300cc0f481ef1b22385c26d88b083ab01340ea85790bf6040c0398879231236c49098e9e8bf73b5c2bcc1d51d32003434e86fb0ef61c7c1b4c0c90e410b9e00f91a483ab3a6400684770af20754173869d0df61dec38f84f5230d0b9e34e86fb0ef617fc2fa8e3083ab013403988792312440472c800d05ce0da48c786630d6e36648cb827703a90b9e03c806305cd0da623b8dbd1b8a4c82173d209231e1adc7254131803a007c34e83ff07ea1bec3bd86c10d1e06fc3a8813109ea36e20dfc5f507ea0fec2fd87d7108620143d941318bfe17d43a880fb0a0901c640b82d1053101be72c802d001a3a6403782e7037e0da409882811d121c8c3aa81bd1d3e01c46d84755801e01e401f802d1a1a378a391cd0d1cfd04c6007807900de06fc09847118446087456344eb842e2b421b4c00f00f207843c884db018219d20dfce99037e0032173c2e71c6d06fe00781bf00f10b9e007807900de0b9c5d68e9906d20032173c25705ce00321b4c1bf06d1128e35f88be86d300b4025807310f244048c491ef23463aea173c00f00f20104036817283c31c4474441a580f204c608189c880df003c03c803f005a00340368e990d8a01bc12b81a5026247743aa8e9f1b9a350a098c6c5008200fc0168015001e005c74c869d026106fe34e86fb0ef61c7c0678720826338140258e991bb2385c7488131249a350c98888791d3e3a8c88086fb0d1e1eac75386bd127613fc6d8406f801a01bc71b81e105ce0a0474881bf00ee21ec43f914f11d639c40078079008200b470b835d25e23a8c402930f1d550b9e0078079007e37620f0c4a70af106960078079008207b42fa85fb03d6456414c83db10020f1440b81950b1105ce40b829880df003c03c803f1bb238dc0378131837e0694748406f801e01e40208e17007e3764006802d07fe0fd40378e05050213bc8a38e711b6244dc1ae932506f64c32037d1dd1be20124988880b1d4500360368e9907fe07a41fa800d03c2122472c8e95092a126c2519185121a3a24173800f005a00fc0208a211bb2385c74f84ef060a1a5c3af8db1008e0b944f781a500de350c43d88791c6e453c44986d323b244dc11f914d0ac20dec09881731be106960d081a526050b9e2388e9903d207bca2c80d31c6e040c15c82d10d6636c470b893b0066440c49a41e19d2a00340368e990e4611c41b481e10e460b9c23b8a1f1d190b9e006872308e20b9ca2c803f0082396474f875f09d50b9e00681e11c6e0b9c02580731cb2371443c9101250a38da173c1031d190786391800d0fee251401f804103c239643b682e709fe13ae0f58e171bb21a5c74f86ad0dba25344a9914f110245fc03b84eb1ce206846ca8df085cf1db4020803f08e23a6470b8dd91b621a5c023807310f622048a78953047e1b741b186af0d5a3a8c7538e9f0df61eac35191a083c300344a2803f001e1fdc39181e100e601dc0258049034237446f48edf037e390a0f0c00d128a01043fb80a91c2e38dc025869710f6453c11f8935081e22044a988792202078498c92d5250a34f43ae82a705ce4c6a4a2c7f70e4611c40f681ef28b2255c4be807310f2440472c8e171c6e08bc4a2802b00ca36c24bec1ed03de0114025802b045e383a4abc72308e25164036823705392426168829c8fef1c8c238800d00da3a641b4c02d006600c4a2c8e171bb21a94168825506d20a82391c00d00da07ac4848e590e4600b401987f70a1e4be23fbce9903d207bc48680d305a2385a391c7f70e46517474c81e903de3abc26d810301a6)) (q (ReplayFast.packedGroup 6 0x173c25d488ba29e222a94cc16d02d23032947c6a30e41094e0aa825306e94a2e15893eea50b08cc1188300a4b71a943904e598b9e3962926c7cf106d48fe1a487c30f7a09b2903c82b240d1d363a3874d0d1d48f687a8d0e831b06340c3802a9b4b20a46d240a381464bf2909c54d0c01390e20e81551c8548462848507098a4df20c8c443032148261b786a706e5480e034819a9d47110c7514d938692364a8f8c29b054601748a144d791f2135a8ecc8490f5536664248d98a24f1a9489351c384921bbc14f48ed886a232c47651c180c206528c9c43f2325469e21a872d05e1469621e90faa33f1f0c3de8d8a927734bc49d8cd6a32f1bcc3d24c17886610d460b519390b237828c8c17b2511463e2a6858ea30f0b9c8a15185a6a211828b8c4f521f545ae3668750a2c303e4944515d8a961f648acc7bd155944462dd858a9dc70d241cc4edf8836055406581f89daf43d44f84ed18bca17a428646e58dca1a3a764c47f1d8b18d42814845930a27c2256c63b0bfe12b44224ebb86ce101275bc3490fc20e6a759c5bb03b93abe02d819a849f093c3914eab89121b7a753c03b06e93a8e0c693929d3f1f843ee4e918c4e35a2746c597222106463f3819107393a260b4838c8a4f1cf429341598c32056273fc73d1be939e64298de092bb18fc225895c9ce30d2c091836e9ccf1fb44234e61881a102c5b74e5d8c6a295272cc6f10971392e3e1824906e9391e2e381de894b45d439a84a485670acc3824e43848e0dba6f0c73d1bc138fe31d94349c7709841cd4e3788fe141a718c7bd1aa538a62f385f709c9389611a8db0842305fc1084e238c06443a70fc82b055e101270dc41b049e1f0c1b848ed91da0bba70bc3f107ce0dca707c17b24b5381642487e1285537fe15382c69bf3112c06a92a89beb214c8b04df18b2a44426f4c175271103e607c91c29bc71bcc19982410535378631d8844918b1cac4bb46ed8dda1f0c40e489d918a22726ecc63f2209374630e86009b9b050c0aa802a9b9311141a486f110a636d48b087e10fd6207c8b887350e721f741cd839d0b9e0b9c8d08029032d371e20d83f906ce0b4a6e2d1bb03b925764ae8063255135f62db8d7c96830fe41f583ff1b592bb65a0817115d9370e1fc83eb06e1370633d867907f20fac158837306e2010c6dec13f005536e658c8cd102d62faa556c34d0f652aae5558aad0d1d36d61a687bd22d51c1626287049b630d2c01547eb8f86206a3f4c7eb0fd136b688d92bf080936a6213842518c536961a684049b4311c42584d9d88e6388a6cdc0210335080631f844b108d05660ac82008e971d2c34747e98fd21a3a6ccc7e1239136563f091669b27110c2024939883a24e26c8c249054509b63478d8f04da0e6a6c7c7db0fca1a3a6c5c7370e761a3a6c3c41d21d5149e29387a29b0b09041514d818c6a14226bec47f0b1535e621a93648fef21343fb4d77809651826bac1e9289517562ea941e9ae7012c73c4d6d89263aca6b4c435273d22c621e88b090f3188443c4d5b8d2a3b12038c69b00e1355e2a2940c9aa710749c3434788364e120f3c04f240504860f38120845b08b41a34a218c5628824f8c43113e1260e31789828bff18ec2ff45f58c2617d26a6c0572641350e0348ede9a7b0c949c14d0d80b64a3a630c41f265d24e630c934c80ab015449c4733887a49ba35bc7590d6e0b9437c8732975b10640fe42118c7a0842251c6a509452ba6238945894ab01ac8ec4a37887a50e251ac6330b82196a510c4371065287e13091c093e3189c9a049ef8fb61f94a2949c98c6211144214983897e147c2844211888e03f4108497d818a4faa4abc0c7283125163f0839c9277064494c48eda1ea20d441885db070b0e14476490d883a07f245fc0f1022922c619a846490ff18f443dc0f121f521e62c99110901b110499347f788561cb41888ae88fbb18fc225884282a71f140a947ab8e7a45d23aad0fb15a50c161808305013a4d9a391c41b26a64e122ffc7490fba20fa2fdc3f307ce0ccc38d82d88beb12fc28f84e28af31f7c41f451b8c3607fa256c7430d1d129e3ee9210894b112c31f917510861ce490844a380820b4412a43fb84de08320f7c0330d2e260a0f0c04b2509075630b84bf209105ce02d81230396066a038c363047d01be8c9825c80b31474482404586fe097a006c00d1ab6011402c946e808b011498e807d02e60ffc0f685f507ea17b40f78079021a1964038847128b200ac17f806f1cb23a446d88e370c860b8451c406f87ea0ffc17f81e903d601bc51c89f1042e272a038ce891d22122c746404580e2011402f84a908e205cca2c81ef03da00ac71284870afa01e41ff83f503d603fc17f8e591b6238dc6f882e1040a27c20d2c39d226d021602082a2808b00346ad8045010a07ac0d28ad323e23a320d2c045021a01e40f08e5900b601740ea8e3b1b1637d435981a483c301646d841d580b601743588d871c6e06946f841bf8d7e069604d8205228901160228e9482e7003c01c80788263015c2514085801a356c2568131010a01e2098c5ff0bea03fc282406fa8ea3982022c00d07da0fd41fd804504ee202c141828110220dc46a98d6d1a9a35cc6ab846106be11546524045808a3a6434e806f0df604c4743807901b7032438f406f80de01f4038c00d1ab5) (ReplayFast.packedGroup 6 0x1e3c92b82a10546091c8dd84710da6389401588070ff6153ca529453217546ee32084c5277e349c42f878f1b2203c429791bb096a174431a90e50a0612fc39351bb927213aa693c52f10221e825a8c225132927be10e948e898b0f4c5a884c50f061e2c3a082a113de0a8a689c18524412d46262878b0e6e1e0c3be852f16a203c407383cf054236146c882a3263e091c1a49305100e1fec6a9811d01a64f042f387b323422ff632094d696c30f9c1ce4b51898a1e2c9df44c5867e13122f7c413187d13161e9852f098a12fc3799257283e4ef469380f101e617bc4f7c3d303be07741b691bb103917be29786f30f421c1c68984bf10be214c42486410b9e16ec52a91b50a064b0c88785ef01522d44a4394d713dd2d465a98b51130a24bc5ea8bfb05922f6a5a8cbfd04462d645a889f116c12ff65fa8be713e22ff2693c5071b024d9c92a4d138a5e032438d84e09a23526ca4e4a7f94fe344c2c98d1094ff16642cf8d26898b0f4ca5e84c48deb2a64540859314fd09360a7824d06dd13161e9852f0de6495ca0f8d91277a1e8439382470f7e1a1c26292a500d6536492a80e7005630f437a8a54a4ab360492a54d98b9e16ec24352a58a5e1e846c887270d0e495c28390e501e603b407385ef254a00ac712813f02ee04b254cc5990b3e2a6261ec13f1879535e4f089fd0446271a609c6230c4a188460954d58be617f428451598c6a161a4f7d45313de4562a69c069090d5346369868ea99f32042c98c84a99b3044a65c593181525664ac86daa4cb52e479945f78bee17a42ad455f8bee17a42af51878f42499439d8737230d53261f883e706e1531e0a581dea98b049c0ae54bb845e52eaa61d31f054153062e784b8a97f17cc2fe8502a96308c4a5852a58542018ca574159883a05622a4c5492549151e1a685469b2707ac6c954bd8de63612a5cd4b9214152ee11982d4a973125484454b78c0e181467454b5a4762072a59c6f30f4152c623886d314aa457434754af85421e843df9142a95b1c1c0064c3d8a9a30f29c8c69f0d420dc21c7c43127220e3aa55d4ab1646166c67954ab8b42164c59254a9a9522cfc2cd8d26a95316842c98b44a94f182430386051765529620e8e2506e60dc41178dcca9470cfc08d54a1a376161292bc22f24ad525e1179496a93f4b5406940c3818600aa952c34b25494b5e30b9182a53f19ec94f4c3d86964b5a3dfc6731879151e3df8546840318ec100844b24760832a4ec9fb042e2742a4dc21d0446270aa4cc6090c0a2efa6dec03f1b79525e1188298a177034c08e4b53843a2b9e10b8ba68e2342ec86284951e8913ae38884eb0e222b9c1108b528e23089438844eb843613aaa4ac40d08162dca8ffc827069247faa49c607180952463038cee9b6310740f4911b1b62101228dc0c70a35523e10d89a8a0f3089410e8ae3061a2b9237ac6f509750e2e212838aa017409480582e320f1523630386051a35522e29780c50239366e310856a803300646cd54898c323182a43c3c701221b9c134548581e250eaa41c01b001e058aa40c0f128794bce3148171040d1eee3dd92f291874f144618d68a8630244a18547f884e18ac4268825062610241538d69130a2634497943510ee1d2c1ac845aa8fb110c43f547b81e247a2a3cc3e7108544fe2e3913f03bd51de5e9821315ed21ee31e843d10f54cbe1a294349b731064997426984d20a82576caed1b71355e30c8d56a8eb18640ff54738d1e005c12a546f878a0984934880ca8d7019c8a141298252101294cc419087e50aa576d29915d9519e33c871e9c970f4472554658196518e0a481f88727112c74f8307033504a61c98128a8c30d5420247b184aa010c0ef412982521ec2a2fc3cf048e023414c47b18f620d5207dc0fb06054cf6208933ca8bb0f6c0ee533d8c1a4cf2066c61b0292033217dc17705f5240e48189f0a6d71f149b5545982e24bfa926c4312499513602182d2819b03340fd544ba27630529c2d385195d1f663ec854b0b09464607c919100551ebe36787aea86b0a9c2078866a56f106495b4661867a1982744c345074e3a221adc6730d4a47c2163c92f10ce0d6c163542b87ae118aa11cd1f18a61c2c69b46eb878a0e6a372c6eb0dc9507e1ed86f305411fa6222863b0fd21d0c4234e05888a3812a06c91f0fa54f961d3838ca75f105c197935a8fd318ec34787e90e92211a1a8c3510735499e2f292668a9f153c3d951b3886249343e7816d236546c621891b1071d4e7e22380fd28994e4e414835308094e2621c93aea49b189c9265387878a105c19793e4a70b0e9466b538384860234151537d8b761f9c40f53678b9e2952983c3ab1a090d0e1f18343260d033e12180cf05ad4d963398750a23f10f488f535382da4bfa9a6c34f073934c63148d309ccf1114733534188724cbe1de84609bf31b1434742f19bf20bc2993c33d10921982990c6f705414c46988880ca63b0cf498cc85f0cc14c461fc8a1ea61f11143f0885728550bee1a78a1e81470bec051530d877a119a983c39b04ae0bba981c3e306b20b1297fc4310f9e46cc4f852fd86a24be63dd854685e70bcc93447c18f82208297bc545239d0cae195843b08c14bce3e0868e8be317c426f52d5808200fc1b7474b88160b1a3a2c7450e954afe37e850ca55b0dcc0218370a553)))) (q (q (q (ReplayFast.packedGroup 6 0x396c75083810ebe0b8c632447d88020fdc18083fd07360fbc9b18ea91c7239cc72d8ea107020b8c23e45a7850e09d414581311dd2169c02d83f707fa1f9465a81d10afe24c41cd914107de0fdc22f83fd07363aa471c8e731cb6376c1c08b148b4f0fdc1fe85a707361f940e88199126232d6747848d1d1524c62f983f7020e43ea2d3c5a70fcb3a2c2488e928b4f3a2c8cf8829104e169c3f78e5b1c720dec3fd87f5240a3ab485b91010ed647822d3c7e50d9219cc01e83ef07fa05cc3fd87f506e6095415c90b71cb6467c2d386db129e235418d84531c6a3a049008a1a8b4f1dac3af8ef288fb114c62e4131851e3a5c85c918922020a2c1438e5b02623384359924708fa37cc02992e723de36bc7408e7b249613fc73b447da48e1acc23e8def1b46169c7058381240a096c6fb82e309fe381a2d3c3a1234637da23ec6b325ce475c74283a1234639da098c1310d663382098c275050e0a2c85c8e5b0262254449891011052209c65a8ce1248e49441bd8dcb08fa1b3c2c187ee88fb462488091ef24a20dec77792471052209c23e87ef0d92468c75e447d8ac215fc23e8eb51b6e3af40e384f50b4e190c7584eef9052209c74086c90fde15842c1847d1ced372e85c910123de0a2c6e58daf1d0213fc9558e769b9742e488091ef231246a46e58eef09fe339e8d18ec0996b32d467380952475339e67080571d15338613a8e38996b09d4143828b2172396c098895111d646248f3920107fa0fdc1cd83ef0be6209c2fc845f08a649f471e8e51196a48a46708097165a1f3c59285b70b0933865698ce7163e1f3c0bf8ce0a45306e46e981730ac211e265accb50762071c0dc8e452452374a93ec0571d820e0465a83b1038e06e475a8ddd245316dc0b952019cee015c71a51e784ea0a1c85c8e5b2202479c71c92471b65479e1fe83f704ea0a2c1cd916508e20a3c4158829045e2074353868f090602448f351658afa07448f350b9850e42e472d4b1588a606e458a50b984ea0a2c4a581311dd30a3c74b4131826211c44158829045e3ba434786cb21713ba635286a712f61acc7248e4f0eca49f24bdc97b25463ba2098d0b922ca0b7c71c81311d1545968b28e72a33f1ac43598e3ca2cb20ac41391650d924bec3a851659c723aa41c092011d1542e68b28ea0a16f1a54752501780ae01ba7f9cf5709223d627bac04f05c201ba6bbc84f276d353620c81f88d831b04366829c80df1acc0374465882e0cdc23249698122528a335c20d15a50016319843d0419000e3fc8003000a0a0c80b400590021ffc3fc8005233e42aa002c7f90ffe4d9c9a98003254a1fcc0024259a6a6424a002d0b9202e3cf4849827709de3fcc7ba8033264a22ac97840038ff21ffc3f98801254a122485590b900060a541449353233e3cf47f99093006648ec4b491548007001484f8489207a4a2c7ba804f05c219ac9a98f3d212648ec7ea837f1aee096400192288cd7071c85c828f1fe60d7c335909324763f54276917d0d7242da335cd4d0cd622ea945c4ef2126041c9a9496986fe3f52002c4890a1e4d9c994828f050612ac91d8561202e42ac85c8ff325163f54473837f00a606d4449800522a919ae47592de8cd30dfc1d788e70cd64404334466b91d2239c4b491010cd545ee8bd9204a6534ca484953679e7a42ac24c909ea6a742ac2498f3ca65342ac245909ea5e7031c27052c3806601ca4b5c6bf12d54a9640087f920d54a2e83590b91fe63f5480b81b506fe0d7c1d7466b8f6e19ac973528586be429a92ac84f1a753ce679c835f1e4547e620c9474a3771054a648460a30b105c8c2519f9e7a07248354f9d9ffa3e748fc40118022003c047913ea30f173483950bb868a4d4a83cc52523010cbe197841725813ade189845a9bd30e9422d48418892210247bc825054e23dc6b44de3886e081a6e4d035092a40ba6d8c3bb1d6d363e1dd8dc89adb0f446f14d27806635b22f7c40d0bdd28d621792f285f70f0c17d48b1828237a2038c611146900de01b80708a9f105c45840f781ee4a2a1a9c3530a9d0ace3a382b287ff0ffc006870707da0b6245ac05711691cde3159328860b4a14182471780d24f9a37ac6f519be168458f46f58b4a167c591469f88623172042c3d1010913160f69392872b03c408d4085810a0ce4a5e424f849e271c1108996849f085c10d899283ef1a7c1274085810a1e2c3c184c50a5e047408d80f101da039c27f85010e6e02fc49c92570542364498f8717096a11d456981f70dea49920fbc0850f1614bc08d80f10f0604742628737017e03b4073850110be364492b82a1263e1c5c23a841d03d21d041ca81f72226396c83c8a788e6f13ac87894c28deb1bd43f385848e2f0d2439b919f1b1e362c2a7802a8e2710d44f943958f161e0c3be88070ff60dcc5568349230d027e2be94d2810b0cfc297811b01ce03b4079811d237611c46938085083a02fc06394a51c4a1f0c40287a10976027c3df929f21761c9c243802b1056153409682a1295e0e546d840858a5e046c073811d2376349ca59878f010a034c3898717097652c41505221843627f28ddc52f023a141c07380ed01e2217c26291bb0f1e488406384eaa44346d494f92211b0e373433c86870e4d488604280d2a37714bca5950bba53e3734a4f4d278a5e4efc07680e71a4e) (ReplayFast.packedGroup 6 0x1a9c23040f58d8600b4139827104ee04c4117828d08f615642018691049603d474b87630dba254c4408e7328ae37ca07ac4030d2201ac28780f51ce6396c3b4857f11024c5c74b457f80ee06f46ed40f588e2048c01580f5097652d207ac5f307ee15f40e791bf01ea43ea2acc47b0e0e0a343618031005a09cc13882771cee3ae472f897b12a622040e1807688f711ec3528e9c88f700c4016822f08c33a2c201c82b105211c4a68428d805a09dc138827300621b0c230828d006200b4138882b0bfa100c2f985eb045e11ec3b686af1cbe39bc73584710d4a1eba23dc031005a09c413b88291cd23ae4770876108e21a948fb8ee488c30a343b487631cd10a367398e971d161abc75486e112a62204a2b8df30b060a32018c131006235721cbc57f051900c601682771d2e00b41398e7300623a941cb81a1039206f40d88e931bb637cc2ac88b2872f1254358804d08f6243c4418076851b20a441386d1072e1fba018c4950d620134018402d9c7200b436142859ac2125c6b1402d851a1184016849500961632016c4612202252c146802d050a1c3c3c090b705d21e5e24e8e928f03202472d8e931d5a12744bc470f805a203c230910112960a3414290b70e1e1e0424d8e8e8f031acc36e8e5b0eda3a3a387c02d101e1184880894b051a1acc14290b71cb63a2c27692631d411186025828d005a0a14230849b092a396c92391ef0e1e3a2c2768ea08e1f3b3c75884ff1b751186146802d050a396c23088090e1e25e47564461851a1184387c04b005a0a141468e5b129647bc9238ea11b6613fc9558e8a88c342dc17443918dba4904922428d805a0a3474b40558246252440e857d039e480a016c02d1d2e1b9c11786a100920a247398131105620a402a868e8597288431590f680ab01547548e5b07de0fdc3fc87ff0dee11847568c6514c9015671c83f707fa1f241c0839b14c50126415882908e237e2016c1311aba04c436b82a1005a1254358804900aa1b82024c495009a497a016c1310dae0a84739802d045e38e4745804b0d660124906910112960e4424d8e8f09da3a843878e9d0f2e0b2a1c8c6b3221a01568f9875305963a72024ce8b1052209c75480490b061b3c91d86910fde12241bd825e809320ac2fe84030be617ac7548e8b08e21eba018c869254500b6739839105123a5c1c8802d006238e402482cb0d5e1b0c906910112961c3c74e40498d5e1b0c3a980490dc21b6c24d86671c720e0490688bb123e1f4c4178e8f0f3a3ab2024c94b2202483471c4031805a1abc1c886c30f920a241fe83f7073201544498333112a37ac726804903621e343c587811c82392424d86930dba206c4a989491102374c0188074912b224c02a86af009648348869101093612544a586db0d2222541ab89670362381c3c68dfa912b20ac414822f1d1651cc3658ea09127015416588930d26380c44a8e4891271abc36d894b2202224c24d920d14b23932449c6af0db6224c02589749127254c440894b112637ac1c181b1198a47b458d85670b9e391202ac6af0ea60b2c45e8e491bd63934349876314b21b7c4a5918900aa24da52cc495126f2c5471e48bd8ea60b2c357804b235244044a588951c0e380c8f98763092a2c546fb42cb90560b2a44ac04b235222f444081b100ee126c24a8e8b162a3a82165c2cb24b500b61c8828907fa0fdc1cc8131005a357471c88950d9e3aa244ac471105620a4117868f0d22225474b804b008a37ca44ace971052209c24e8ea91d261aae2bd87ee805b0e4414483fd07ee0e64098802d0d563a5c361875b892a3a2a355cd5d1be638e41bf81b10d5624dc90b8eb88d5720a441388bb117a225444091ed0ac21fbc754402d9c7204c41c88289005a1b247738d711c163b0424a9217036222f44408076805b1aac0988eff07220a241fe83f707321b54016837f1a9638046fb849524be1d6a361c1311ab900b635592512202252c45d88eb0ce60a24098882b1d161d6c36182df063a0c9c390802d14b635946b58d670e1f1a4c387402d8d5604c40168d6523e6359a016c6730d5606c4885802d075d1b0e35592512202252c45e8881117623ac339828902621d6c3618753066629646ae8a5b892a3a5a52cc1310dc235940d883af00ea00b61ab802d04a91d6e6a58e011c0e12543ad92a31c1a1fc470446c38d86122494b46c398ce1b0c6b58ee5092a331a361c82719b61cb466c439182620a84373822f07fa0fdc1cc813105421a84361882b10520fbc2f985f90d1e11c42c78a59101620442308e391d52296c73b8e5f07223b0a52dca5b1be639cc75285691285296e6ac8d4b070215a452d4a8187020e1c6f74a5988e2319437b85f30bf211c42c783fd07ee0e644138a5915022a2c3e78e851ca233861bf8e0a98cb3a4c6ae84931d151b0e41588290be6209c36187ef0d1e1ffca28493192623a4a5fbce7b092239da5d1c65515b7117c4324931892e3a3a098c1311dd20a2c14382751be638e47398e5b242e0dfc0d6920a8b4f13ac56d847d88fa08641098ba288fb2fdc10f8b5a826304c4244828b04ea0fdc1fe805b0b4e48ec1cd847d03a215f48b29283033224c4a6a4b1589da3a3a23ec1310912169c91d84711dd20a2c1438275051e20ac414822f103a1a9c34786cb08fa10041fb830107fa0e6c7548e391ce6)) (q (ReplayFast.packedGroup 6 0x1a4c8f24131a1420c643a982e501be142c05586b11ede428c098837b202209fc13d90612066163446a895b0d6e42943c490ab08aa0c6a349c1a10761163628583190d62037c85186930ea6253c36d437b8ea60dec81982e12466079a1bdc78d06660c9c85282eb142d04c628580ab06320b947b780df214604c47f682bf06f504c634986b10ea60a1c13a90330262404218cc0df0a1602ac086811106f6428428580ab08e23fcc851858d05821d9416b8a2885cb041c05540df81560434291850b015611c408388bd0ea61e443bf879306f60c647f9858d214a3dbc7f6805101360b94984888b01bd0c667af90d521ae3df422c805101360b9406f8319111e235a35dc24f24f10ece1d981e68d4f0e048aa43b3a2064c221bdc259022240ca149c471232a3faa12cd095091a4282055c47105260cac37987b908e20a4c195880113c2096440287f9076620b4353827701564a143dc8fec815711c4149832b1002278412c88050ff20ecc41686a704fa1aec42b827701560dec4598453148e531ca64887f08c11aee3dc90328d4f1ee414984710d76430c86090190f4e48341c086bd0d4d1aee85490a720221aec3d3920d07021a9ea0688ba86f720b44f087b9052600a400f86a72152429c7f686bb0f4e00cc97888a912de1f443e9856906f6066c7e546a78f72142e23890888767096440086a708e20a4c19587f9100a27843dc8029003e005c23a90892152429c1d98fed04ee40444a1850b0ac215a47ca8fcb0336065c2219157112a05821d9c7b908e20a4c1958805214e2784459803325e20d7c45788eb10ca113c0e183b28d4f09644598865034211c4149832b04b2201440089e10f72113c353837b076223a4473914f220211c484490a7240a404413b8fed00664bc2353c80103ba21ec2388293065609643fc8029003e24dc0cf425991a611c412c88d1285a298c05589790d4e00a400f837b140a067c5118aa702e22842502c43f22ea18fc8b8497988e20964469897910a229e24bcc47104b220044f0845714e52006469847105260cac40983d704b220044bc8a73109e2afa4bcc85112f1200623882930656204c1e283db100200a400f80ab0fba066c5048a2314c605a40b68a0494471ee47e549e18f724182469c8b315691ee62388293065622cc24988d320ba278412c8003100a42448478ab50f4e124c23885990b3e250c80682771fd200cc34d92f106be1ee2469c47105260cac51188b310260f5c1ed8259144a2ad4428859911a5289634386810cf21a2c55585a51375288e23882930de60caea5c8493093a422a149c6a705260cac3cc8f3308e2286e79784911e690cae459832b156922562ad861902b50cae23882930d0219e400f80171e6616642cf85a50de628244108f23153e2a9c4e087c51a26293c53183a514f20cf4a0f82a32286095420b832a8d4f1a9c44a4a0987b627024f0c8b30c8a2ad24bdc32501e651ba4bcc84b14f923464688abc92ab2af455a88d190962b12149c29311a20cec78e48d19e6611c479784911e6a23443f98f3b0ac62a9c49bc47108ea4b2a468c30b1e6611c479784911e6a0a4c1eb88b311a216542cf8aa10c6a11c423a92230b0923461858f3308e23cbc2488f3505260f5c23a84670ff23cec468855b0bca16142b18aa691a33ccc459847108ea2a6c9658a9885273ccc2388f2f09223cd4459893700063cec2b189550b4a234479982931e3a11c449b82591e5e124479a881308a63c8a4aac47108ea4b2c550493785263c7433c868111661a1c3458937155629bc426831306222adc51293a9147524de1498f1d1e6616642d288d310a211544dd890f87b63c8a469ca7314d6212c53e80ab8c6e02aa149cf3308e23cbc2488f3505123c4413e8f1505263c8c45981c711a2115c12c8003100a3cec79c838122f5234623a8a6f135a16642cf864514d6299c00191cf1aae2ff2459c8b30a5a1a9a45ec68728cd22ce29688959e6611c484a848f2111025e23886f10b9e025a449c44721f5220e309944290d318bc6ce46538c5e1802326c47308ea193432986008d4f1a9c2388f2f09163cc23d7c33104820b5a055c47108ea02aa3c0c09309651d6e238870f8dee025e04b84b68dc311c451146dd8ca2192c88946cf88e211cc31e80f10a091b0e39e85028d57209c31891128d4f11c424c8493210d1a4682885691f59198e10d821715b901ce229921c808f011c24d80728b1b09d41439011206616347ac80ff021a3dbc97690948b1b0a1c819827520221ac42c6848d212a041c9758f6e8b1b09d480882872066025493f8f6f01e22b4a2bfc6970db906f67ca81bd20c1156620c93c684b7372478e41f3857a00d446988d1110a453c88092e90cc6097412d800700a60dec0598fcd03e645047cb4489a262192223dc6110cb111864f08a0887231bec9b2871e851b196443242738d661db41c842718de23682026c04d249d092e415882705ee45aa0d2c75b1ab904c64aa924681eb1d7c0278a1a806320a441386cf0d5500b6098802d04ee09c413980f50062122452a86d308020fdc1fe8d5d1d2e126c24e8e8f1d26451c04f857b034900c60188e8a81eb03d43618031005a09cc1388277045e3a2c7478e731d2e396c36984030d4a3a743b286e112a6220403b9457039237cc8a68e9281eb00c4016822f01ea) (ReplayFast.packedGroup 6 0x22543458865102a10ec1948ad3111e173c12744f192aa2ad41f684f10b5e427c43283ed0d0e1a043a890970d0e19e438f9099064640c43b28abc8b5f0fb43458811213d13c628b8511151d06960d28e9687db1a1c34087510a5a2ad489d87d10d161a1c340875109e20fb446944f18d021a1c3a8872b0d1613c489d85230a5a143c55a878d0b22234446983ef0832444c459861d0c92093c2d78c1291a74d2440a93ec917b188c3128a12916724f487a8a111a1e2b1244ac47108e618f407e85048d171a1c340868b0ea22254055913b02b62ad42388529096612c404982b708324fb44099348912b1a1c340868b0ea244ec44a805715a5225634086870d161d4423885290966024c89d815b0d75223e20c845e8d17056c231c0251569118607791e8804b51ec2308025056f27041129220804b11840148857087e4c3c41386870d16009489c824f03d2106489a8463066a0f3415b946088c31b84055947b08c213943e8ca11043a29e2272c43f0fa11186272947b0b8e209c3208461087e215c1ec846307da1874917488b9416085c4f144e58d8651ec32084e508c221a642b93368f731ee484b8801892a3cc23e8c85727e91ee623890868f23112c18346c38a5e1b0a3c6c60715291b0e23884730c761b0a326c64d20c51dae0148017083e1daa3c0c4730c3614dc06384de8ed703143b3d48902c207e23adc34126b91396343867908e6186c06384e518c21c82370c5cf0eb51b66291811c8d7f469435d44fd882a13f235bc44b28711a9e04984b48d27186c9ff4691869211144a2464d9e46125482e458d8a7a1b82285c529096513f61a483b506e511d60f989fd043e265a1d9c43d27ad0ec6343867908e6137426f82cf0e410dee2228db0862b024ca6342e58c4635da149d1690c910976238853d0f0107ce0f989ad042627520f9c219042a264a0add37302b5079e4f689c713ba4f7c4e7415b8c5e1a1c340847108e614b4282886901e649643a840df83d2185435540ab80ae2a1a03cc691207d015e00f80ab01be056c02b81e709220974172837b0222041c086873300f20ec474b90351ee23d6c149828b04fe3fbc80982bd05c207cc18a43b180ae0b94055811104ba0ec4938437b812202aa172c0df156a16641728aa686370f649e442e588e211d48ac80ab04ba24dc3f38029003e21ec048819483cf015c0f383b108e241740558295205e056c06f8107021a3dac7ab81c7051e0a0c0488fe9201a26b415e82e1133644844cf41e780ae056c06f80ab08e21b640f342938c9a119a12ec15b14f1079e238810d1eae041c7b5809b022240bc8458e8b0d02007c04881e71fd24c2415e8035115222b4880888711aa491c059831b062a40340f8876b05be0dec8a1864d28fa1aea0f3c4711ed640bc845827525264032098c32f2285015e06f813101560244238805701560a5c82e908702b6037c32181c7137241cc4d6405781be015c24580ab052e417c238932901be02ac048865f0c8a071c4dc405781be122c055881320be056c402828f05061fe484d8293201e42741af805704b9056e17280df0766122c0ad81310156204c82f829508a640c20adc0df0766124417280ab022204340ad81e7100a114c0e387f920723d4c81d828f05063f8c80180350d4d079e229903482b7007c0558111021a01e408380df07661244172809102b60ec413f8e97206a3dc47ad90130c9a026c35f9145043208744dc415b821a041c088815b1eaa3d94811828f050620147f2900920d21afc0f3910309f90ece238850b21161634055869320ba0a44145827f205e3fa480686b3020e04347b583b31ead1a4e2c680ab08e20444229902e8a1702ac23882950762142c817458d88e202ac17280df02620a5481788130a17114c82e43b1852e02aa1d6c45704b10b9606f80ab05ca0a4414b837b08e20eb42488459205d0eb622c903485cb037c05582e520d6114c81e829506f70dec24890b086f711c484943198c2a196a172c0df0156115c0ad829504b31164811415b82b61244831415b88e24172098c4710262422c24b908682631244245909681bf142c06f82590de6142c05580df04b20a0c8088057212a0a5c830828f05260a54819847102620b94994876f14e60c643f990a9235245e40ad4319a14e46ec1af8a4882b729cc014801707024b841d88a5d06ae0d740d084391f2a36e40ad42e5900a1fe485390a906be09768d4838122f20eb2098c0ab0a16037c12c829720c20a54229903281bf02ac098829720c20b9412e80ab02620a5c147829501be142c18c837b1fee3ffc3b384550b1a1e149188ff88b1b119c539437b84ba42ac172825d015604c414b828f052a037c22a837b057e1d9c3798a73230a28a21bdc0df21450c66172825d015604c414180df203640743b38455052e0a5423386f314e50b9612e80ab02620a5c14a902520a6119c22b8a7884bb02ac0988295206604c43fc880501560a5c141828f052a037c28590110d7e0b9402b90a304ba22dc8a783191fd909768f7825d06f646a480584f51ed10dee86f84f51efd0b9606f90a30a1602ac0988283052e201480886bf03ce22dc8a782e506331a6415f823b250a4182172c50b015604c41478283052e20143fc90110d7e079c45d891f11d60354014801f1fce3fec7fe83811f3a1e9c3ea856108a6))) (q (q (ReplayFast.packedGroup 6 0xfdc413868b1aba1a6465a83170d961df427f875104fe0bfa18bc27f1d4200b470c8e3905c603d418b8db301fe362234cc30b08020fdc622877d04fe3a8471c830105c63072345c02d1c32126c0198c45126a1df48a78ea1129a1ab42bf44dd8d023ab401684dd10121aa226ece970d0e005c74b802d1c323a7415f86991d1e1db42f585fd09ba100418583ef05aa20ac4148c43188a287426787a10d1e1b046c491a101fe38e47ba8db28d0f2054498468190263ab233cc2c11af518fe72281c51aa1143627787548a1717cc1fb866a89b300b414d4475929a0ba2239c3e721d511c62a285a90ab50e4e1fc83eb06dd0c5e15e83168187005c05d80c286d3005c05f927282b752ac0ad4337802e1a948fb431fa1463d64267909482b733d467e8597164d00a60148b4f04422b8a014c21704362b2200bc15b156a00a400b87d083e70aac08f41e7924a2462014c63d0051047e2239332805300a4238847301e2143202bc517052635a2012c6390725007e2f585f30cb9005e0ad8ab5004a005c0ad8ab500ae21ec45e4017802e056c01484d9063e03bc00f86790d75015e00b833506d2015c424937880af11d41b4887b03ce056c55a8681066e222c08f8057127a43d43458d69042e27b20f3c15b156a1a0419b888b002e105c19a92c1005211cc287851715a6024c764811d03ce032410b81f280af056c55a836910f618fc23880570c92024c2c8850a86d3056c1b48ab48cf3005c19b86870cf20314897876b0e3e1eba23ac0d50c7e0cdc0ad8ab5005211c408f86a70406085c3558681111611d44f68d690a0e262c28785291236015a340c337002e1a1c33c86808d57005c0ad802908e21aec7688c608d4f21ec508411f823e21ec4f9411f866e005c0ad8ab50d0e19e4101821b023e267c340c0c5225e1c7c340468b942635a44f94681802e0cd41ea92ce8c7f005c0ad8ab50c06182463089e888c710e423143b5876a455a098c6231ad1007e00b8417224a005c340801f02610c7e21d831f1301119621e8464866f005c19b93188ab3031416944f18a5e141a23ac9e3109600944f64463876a46321f6c323111d005e0ad8ab5002e0da643d8a1104362702055c43511ed005e19d8029002e10ec89283eb279d005e99b80170dc22044055401787aa024419d86810cf2007c00b82a3054209549829142860703cc18141e793da273439681e6863703cc28342b78de61e8a138c419258109763858d7883e7280428a8a0a82b700a4238847302b607cc32586550a05093e20084f083e700a40ad847108e64dd43278f9e81bf123424d8f2e812f217432e4029812e2ad4014885d0c5e025c55a80df0c2a0fb432e40df812e2ad406f8613005214cc441877d2399037e1f68029012e2ad406f88630d02007c12e8337268e119421c914303e609c407f824f12121e92127c0df012e2ad4014824f02b509c60148097156a218c232833707e6119c20b82d30516047212ec02901be1a1c33c8727067a00a404b8ab510c6056c3d2824f8f0e205c93841f388e211cc8cd40df81be025c55a847502b5037e04b8ab5005214fc36740978052025c2c68462812f025c0f983ed0d9e0ada04bc0df0f1a025c1b4862307da00a4395824f0d9e18fc4c5891b0c9209c402b424f849e00a442f8558849f07cc1f6824e83e700a406f86c30f1a09740f98849063509761f686cf00521d0404b83690c461cac31f898b1236192402b859104b918fe68787131069015e3248ad30b22015a04bc3ed0d9e284410d89c10c7e14445698097005118fe06f8a948b1b21249b8452187964f22231c6c303e50fb629780288763095415140df80521b0c06f932703e5037e06f802908e60fb41d892f50efa427a1f6c0290a6e00a406f89e907da510c27085e508c61e0c29087b90442088c32080ff01221afc4d6452180521634543446381be427a1f6c0290efa1dfc84f43b18a4200a2127c6cf049d0e4e077889284e31644138436980521b0c56240df81be00a43c089e883e72b144278a7881bf037c28786ce81bf085c508402988c60da4413868b0052007c1f6863101be07ac225820d0dba0e4a06fc50f0762220c06f85cd03e618fc35586a713b11aae06f81f30a1e220c35586a714011aae06f81f30a1e220c10989b30d4f144c468463f93c6282c10989ba895f215432e43b18d0e19e4383871f0c260ec400686aa88c70da43458895095e118c06f8474895f0da4225863f095e1a2c014801f041a0e4c23144af91a612bc1b4868b10761a9c32884628d4f209c8898e990d4e11cc26e865508c5234e25788d2912b0da444a846291a71a1c33c8720912b2254257868b0d0e19e439093750c26193c353909891a31c9456943938b9a0e4a44ac85706d11a9e55e8a2f0e162a522d7c33b07aa223a257c369095e037c23144af86d2118c1b4868b0a5a1b3c25784758b9a07ce0f98475138d12be19a8417269d0fb655a802506d312bc34086870ea20fb433c847108e603cc48384df06d21372257c6810d0e1d441f6847108e612bc31780f30a0913c601682d4895f0fb434086870ea21a2c27885af156a22540798ad3095e046c19485cf056d16be2788ab50d021a1c3a883ed112a03cc2d786a708760ca489a8ad3049e22ce049811a8d4f2ad42388ad30d4e0ada2d7c3ed0d0e1a043a884f1156a) (ReplayFast.packedGroup 6 0x8a212fce7306be3a9211fc017292e1b92114c829001220ac00b9497039903d674b80091d5a00b41f783fd01ea20141b840f59d5a002474b88110ff2201407a82291cb608f62298e72845317e42f5855b07ee0fbc22f8c9d07ee0fbc22f8c99148a209c65385f307fa17e41148585193e165476e87cf191a0a0c37542298dde012207ac81106ae20140f7803b0bd617e43fc80f50396048c95940f5900a0fdc1f7845f0be617ac41385f90b1212ac11488650cb20a0c2fc85f30b120ff41fb839d047a0fbc22f802d01ea08fc7108de71c221b8c2299287197503d62fc85f30b120ff41fb839d1bde041c07a423f8bf217cc2c4835f1db638247278ef508a60dfc2b38cba847b00b472b8e1306be39b2114c5f90be6162425585fd0f061e6428141ef805a07bc70a8e2d06c2373a0f7cde506be0d8c6eb41e1805a13747098d83058639aa0e6c6e7245903d620083f705fe3a146d78e7b1cae38d42b382e1133901d601682a280df02743aa40378222041419f833b21f621949d2865903321fec1cd40098d023a5c03a803700121a0475680f500dd03f6014947716dd03d6276802d10121ff485b8273021a073407a8d9f1ca219e471740f589da073485b802d0d5e1b6c4a680fd229e03d470841cd8ebe3a8207ed0b7129a252c8a79101248e00b46c492e909de369a037cead00de00dc03a80090d023ab440487fd102a42dc35d894b231203f46738e5081fb09cc01686bb129a252c8a780fd1c3a4c240868d8c81fb462407e92ab1c8903f6016856312d6384408680f5a61235fa03ac03706160024756802d0ffa09fc0e680f51a9e35c46af86970d5e01d440a91c71ac6252c2b1918908f103d67568009006e0c2c0e680f501f9073620083f7228e0c5a07ec3f710fe2b4a03ac0751abd03d624e8495102a3ad203ac4910d1501be40a87e4808f17cc1fb8754806f396c756800900de011c40a880900ea00dc3cb82911ab900de35985f307ee1b7c4a68953229e220407a87550cd601841488d6f006e352409181cd116a13bc6af40f580964b0a03acead00122054037807501ea09e472240f5893a09e41488d5080eb17cc1fb875504f20a446a8863f03de13bc71e406f805a209c709845d102a1e7471088650ffa190403a827900de384203ac02d093a0a446a7406f805a38bc2f983f70eaa0a446a781c50096242c2778e1c80133ab435f8009008f202485b400980de3ab407a86ab0d0203f414286bf047a002402583a3005a208c02382e9129a252c4a9914f220222040f0842d0ffa38bc6a08033047e24d403a8345286a237c1c681b3102a3b72023c6bf1d5a03d4355868101fa0a14037800908ea097c11486bf1d5a03d4355868101fa0a1403780090d6608ac8a780470ce1097e1428a8484530a1411e88270f963462023cead01ea1aac34080fd050a1afc0378009104e3464359802d10461b7c4a58953220222040f0872f05523b3c7158d3f006608fc49a8047081e4c6a004c02d104e38447208e4d1c6608a434b80330eba1b04356845d0afe00244a6894f229e23cc3fe89351ca20ae412f86710df239243ca867510ca1324320851884bf1e9c4048e4e847b01bc35f82851d5a1a0407a86ab01fa00b411e8e2b1c9a1a5c025825e847b01bc35f82851d5a00b411e804b0d0e190c3fe8e2e847b1afc356806f050a1aac07a8ead005a17f42f58e111c8238cc019875d0afe25344a9914f110224d402382b90d9e35fc11e86c31c911b3e3558dab01ea040471946c1805a384401986ad0eba4c02343c6ad005a012c92891011296356c32188091c59190e34b825e80df1b0435f82851d5a1a0407a86ab01fa00b46aa8d611aa235ac6a7875d0d2e01bc6a38017005a353c359857f129a453c367809d129644046b085f30bd61ff46b891d71a96202440a8d6f0cb2358c01b86431a922a0c34346cf805a353c2fe85eb1a8a00d411e89351ace0ae4361c79528d91b0607a86c080df0bac027806e8d830a4472d46bf81ea1a0473486bf0d023ab414288151da63b2c2f985eb0cb2190c0e283db16650a16756868101ea0a1473488151d963b4c24c86bf85223592146ce8f09363572142cead01ea0a3440a829105091a9ea1a88fc851b1a9c73140fd851a39a473180fd0d4f125c35340fd851a39a40168e130d2e38cc35985f307ee20243fe86df1cda39bc4a6894b229e440401b91d71baa37b409181cd01fa016c1e288b5032a397c27f90fa851b17cc2f5882708ba1e2c14646bb85d21b7c3578e50850b0a1424d849d1d8d1aae07a82791cb51a9e40a8e648d3332d474b428d902a0a3233cd3090d66516a26ec02d09ba19e471344dd857e0af46cb431780d61b4c18b40f58d023a5c74784dd01ea3ab2345c8151ac51a1e01f90fc862f0f148a14273861603f6016829c81eb1db40168e190d2e03d415e8d8901fa38e418b8d5d093600cc13943179c7200b470c86970d0e3dd407f8db281fb03f413f8d5c81fb00b470c876d0be60fdc24d920f1d1629545698755288203f489b40f5805a38643b680f51aba126c01992dd126903d6200830b07de00b418b82d30eda1a2c750827f1c7203fc07a8db28d17100418583ef005a0b4c3be869904fe1a2a34cc82701920e42345ce39005a386434b830b08020fdc16f82ff09fe3a2c65a9016862f1db4185882b0802)) (q (ReplayFast.packedGroup 6 0xaa167c71f0e420b3c8c142cd859a446a1d7d27723a90e663f381852221027604e803f002d0e5e87d836387ce07fa03ac67d07760d2433f867300e90d7e3f089c886bb1bec3658032864f10ac313934b0ae50c5e42e82b6860b1504310856c85ef184c17ac5350cb9005e00b90fc8023005c00842e9802e5292173c0171c490b5600b913e8587005c6de42bf802e3732154c0170f75063600b818c851b005c8c84285802e383a13cc0170fd109ce00b916084db005c91f4265802e1d3212fc0170e89092e00b9210847b005c6c54229802e12b207cc01701f107be00b8dac83c3005c5a041d3802e12920d2c017060903d600b84a680eb005c136406f802e5122023c01728a5011600b939c806f005c8d54033802e1a3a015c017005500c631b857880133ab40048033008a011c03788070062195436b802d104e0a6c3ce8865089e00dc0d28e72806f1b5c016829f05361fec4138ea907fa0fdc1cd83ef06e217cc2f5803703a6083407a807504be08a20d2cddb005a06e49688e1881eb2a041398e3480631b5c01685fd0be60fdc1fe8cb5006248ec04f839b0d9614248b2829e8063201c65a83f707fa0e6401886d7034a38d47288e411bd6126c1c180f51aa1069665a83f707fa0e6401886d7051a03d45408ce11d0903d6048802d07fa0fbc1b885f307ee08341cc85eb00ea07bc14d810b067607fc2d385bf02bd01d65848bdd0536086419d8c8c80df011c01986d7001200b42f983f70eaa0a7c082829a809b04040ff4047809a00cc36b8009005a0a8c0268075047a3ab4004804500de00b441584010bfa0fbc2f98827008e45ac3be878905aa141407f81e1188d011e03780470bfa17cc0838502809b09ec00481a500ea3ab4019804500de201c2858397005a013473b8e1d1d7e3b046ee80f51ab5013685b802d238e25344a5914f231201346a78d5922fe35220d2cead0012011401683ef07fa09ec0d2880706e106960228075034a3ab4004804500ea201c0168e1904be2c3473981c31ab906962f983f7039e19aa03acead001200cc022806f0dae01d413d81a480eb3ab40048033008a01bc36b80750caa1a6203ac3ef00120fdc22f83ef00120114756880700ea00cc03786d70be60fdc2f5824b03de074c34c810d020e07fc87d85a6849701d475680090066011412586d700de1a62125cead104e21940228807005a0ff41f7800906e21e4c016840107de0b542f5810d03fe07846128b650446309a03ac00900ea00ca11ecead0012011403785fd0be608f417b82f4847b005c756800900660114414882b04620994347823d04963ab4004804500de52fa125c6d7005a201c1f783f7104e195422f88650f261aa211ec00904c20114756806f263e00240228ead0bfa0fbc2f983f7104e1d045d1850480df0fbc1fb882707fa1b4c52a809f0af60e7489b806f0e820bdc2d98ada80df0ff452a857b07ee1b4c04f839d226e10041fb88270b664f3c029c323064e2192022ce93002e014c0228231006600242f983f7047a08a434b8e731d161ac48e3894d1296254c8a79189110245fc9258d271bb637cc6ae803b00ce048c13d802b1cb64c240378d88847b00b470c804500a600cc2f983f7047a09e43a9824b1d421d742868e8e84f3345c0358a550da60c9c8a185f9289e2b4a03ac6d700e908f601980450462100c02986d700120a14016840107de0fdc7528e5b0d4609e415f876505aa31149b1823d18690a162f983f70f6a207491d866a80a70114019800900a63ab213cc6a31d3903d68a8917e80a71e5c6ae893107de09ec1fb88270a5e014a022c0330dae0024016829f008a0cfc01986d700121362022c0330dae002401680450535014e22f852d10c9011601980091d5a03d471c8e7307fa0fdc2f588270be6011401b822900a6376c8bf81c106ba22bc47583af07021fc4754405387fa209c2f583f70be600dc73d8e451bbe45fc454910100a60e043f88edc80a739143599251009e04146df40459c7208a47398df30d2e014c0228111126103d60168e1907fa002401986d71d5a17cc1fb85eb104e03d401b81ef103a48ec13c4037839600da13cc033001200b41fe83ef06e21f9465440f5801200cc07a83f70be619ac49884ed04f239cc71c8df30d6606d41bf92e7117623ac12f83ae84f30fdc1fe8399005a0fbc1b888271cf639146fe82851db21acc0d6837f22fa325c3968c9481eb002401985f307ee19ac2f985f90b0e0fdc1fe8399005a0fbc1b88bf701ea09e47228eb51bfa06b498a42798922071c75f8e3d1bee19a41bf8595192103d6142849104f100ce74b80f5052a00ca142ce7b06be3b6a13ccebf06be39da139c3831bd507366558c2b0e1632c2019ce971d5a03d4004803304fa07344028d6e839b35440168d4f1ab220ac41483ef07ee0ff43da835f06e207343fc8d70839b005c3e483810736290c0e640339d2e3ab44088033045300b470c40339d2e03d4756800904fa00cc11482730ff20a141548edd1d0a09e472842a980661fe414283fd07ee0e6c01683ef06e20aa473d8e4506be0e0464742a99ce6072471c835f12cd0a167418edb1c9e3bd46b9919d241909e697888ab1ae509ce74b88051d5908a66328e9701ea3ab400486c5100a09f441588290ff21bbc17391630ac239cc7528ea9128638e207ace9701ea) (ReplayFast.packedGroup 6 0x1ee634486830c7a1f743a892148caf283410e8ab0804f15fc00e80270a0e195c34c857d23c91ede53a88511571190e3218ab08f5f17ac2f6911a8f4b1cf471f479d8b9241e2347c68f10c914ce2e59078812f18cc29980968c87190c53a40fb84c603ea3ccc5b123a11e5e1a793f88f271bbc3e04363841608242f283628337004c007819a8f1b0cc49c743ff83da01141ff4789909e2caa3a2c12f03e909b61dd826c802b005436f43058b260c121f6c43b07d90ece20a83b28d230e9c85d45a98c2216a2098c84b02610cf619e87448cd70f1c335450d8c721432285c0130a150ed621c83b488e3184423843ef87761a421efc62b1bc507861f981e086bf21541af424f87de093a163c40f058d0d0e1ef83428f072094476478183ca51fa136c44104d9092e31a824a86b71a741ad477f87ba4c0a0a9c5c702a507de34e81f68efb0f4c9b5442f885e3a22200c3c726f9078620081e083a7214c0e9476b8a8a16ac26c4755887e215c1834519a3f614648f446e5939628cc111837d14711b861f3887e8d83105c3a280da8ab3107c2ac467d8cfa29d206dc6890cf608cc11782d301b652ea34dc3d10dbd02d601a80b516a9195e341801d01e21a64a42852d0b96121c28343778cae0ddc4e18219131d195e76689d085770aec37089a8880b101402943af88fe0eba31fc5b120f118c61be8ab1044627921bec9e5043e26f44f28215141a113c34783d306fa16d4316822f287205fca1d94c903ba18c43f8858b0b12179c27791ac8c63041c32f4377843e08544ca401590aa18c42e6801528f20dda00ac015004e08bc2e685bf02ba195a1bbc63f002a009c11a822f0b7e203c1bb465790061fd41ba437d86fa279410a947b14190df6227837d0d8226f21c3c23104660c2c1c3437d8cae0df44f2469981e21036296923486fb0df410a8a0c86fb2b0455186270d061a349ac87ef14be1f3c9ac8a5f158210340f186890d0608c49f9933b0d0e2ae451f8751066221343968a2b01560df48104657889e1a3c4f286890d061a3432b83d3042a2a8c5608a0d26b24cec9f987ef14be28fc3a88ab90f9e1cb4842465793ca087c4de43858c66083211dc0f123c9008e343802300a608ec34782ba85ef201440491bc85771b844c78223136d08ee01183d1237a1bcc37b86990d1219ec31f8721080e0f9c1ab8231002a009c11782f7100a1fe41ba915702ba195c2a986e52052409c22d8e531fc2400472a902b0d3623ec3d387b712da21bc11d8a5f05760e1217bc63f07ce014c118801d004e40b43728ee322ae1f9c00187ff032e26bc3b582f70dc11b9652f83a913791a6631f83e700a608c41198387a7660e1a011c053002a007401380230eaa0f4420e91bd05d2146c379880510161fcc3b583870d324e7c0ca929f08a6420c83d8fc50dca06bc4cc476ba53e414c816905b038e1b944cc4657884a109c32b939f14611d56029868f137a089455843fd83d60ff232bc429084a27da2d4c62d0b52195a3a6c62310691cbe41282a70e5a23b2321c84f15810ff6413844b22350f263218a4314a20eac4d24387870e2854519831314790e1e1c38a190622289a1c3c30d061e29c2029c235045e014c1f3872f079a0dc48f183c886ff1d341bf83fd1f4d0dfe1c3837f20011d36815837f1f691d161eb86788e5f014c21e8a0d00a610fc5608053087628fc397882503ca014c21c8423149628ac9978a5e8e5f261431586df0e5e26f410d8ab08e5f4de49bd88491ad22ae2393c89f267d1c9631580aa87930f248de47138dca28aa029c3d71456014c22f46e595721c2c5484053880e105420c8467149646f437989e51572078c4248231046a218442b87f915622b04375862314be0d140558a3f00a6085c50642ff81de0bfa202c233046a105ca5d94ad08091b8e6888e7513bd1b86370822504422742370c9df043e29b217ac61305e91b7e356868e837b06f40dd81c5038e3bea0dec1bd1e5206e477e46db8db61b7c0d581b71f091b7e36d8efd03463c2a36ec62f26711b6e0dd81c5035e3be2367c1c303563efa361c53b0e491ab643093708d1f1a3c00a80270d5a1b0c30a8a7504324f8c2df816121d60f9c43f8a0c8d871ab4360ca75043e279235fc61520f11aee404880524ad19f633e8ac08d5b1a3c4de46ab8d1219ec068841f0e3e52ea34cc231046a49d2347c5cd002a009c1bc86110c2a058c345c3db08e91a1e1ed8091292d1a0631693aa8cfb213455c45fd8f9e17f233cc6f3237919ae0c292268cd318bc29286568c87190c1d383a51351190e4d083a9148918fe00a8027046a08bc1b8836f0f8a0572029c053273d17f61a293e48bf3023412182988b0f0184034890680b318d423f805885ef18cc17b44ad90aa18c43ef85b3094a4f0c32f85e7095915fe07892888af7111c23c44af8c6212ba2bcc30d23150c8e21d832321e5156e28791ca85eb18bc17a451981c6005a26ec4190c2a3c5c26e90ea87db0f5c1f6450d8a9a06242c4450b8042006c17444dd800a027439944d988fe456219bc2ab05fe446419b82d2895b13b42c244a78c62216c21f8842894b18dc41f44798c6649bc00b820c88eb02440ef445d8c2a31ea201c7490e8600ca1c1d2f10f4e22a44b787d486ff0e0c1bf900687fb3ed41c08fa0859f17ac167408f8c7645ba041c08f0106))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c42e9d193157502f605e86150ba6143c318857b0bc6189c315887b1405178e41286310cf615ec237846d0bc624942ab868702ce001434489db138a461c0b589908d1319ec237846d104a178c49285550f6a155c0978631026e04ec344843d0f9e461c4d184fd134d1a26318857b230e26d2343c6310cf615ec28689db230e04dc4da468388de11b4412862711e119f617a8a96887b11bc235843c8cf718c436e8a9c8cf314d48d6450d904a189c28641e78c16134c0f385568af716cc2bd465b9242155a2bdc62d0af6185432d866990c218c605e8a768af702f453b857b1586216c9bb457ba37215ec05e85d314ee18c4321c87b141d18c6412862b06fa261445184370c5618b429683790cbe179c42488331a1e1f243958589281e48d22e9c1e303ca274c43d89c48af7279c3078a928a1b11bc235857a840347a427f8200817b02f49dc86130a1902f605e863087fb16fc23d40bd87fa02f416d8a928a1b02f4549432787ce3c5a05ec32726e602f455d443d86fa4c2a1fec9bf0432283a193c5cd017a18c421e93d8859f4b8c2ab40bd817a0ff405e861504324ee44df429da78a0a363c188c0817b0c9c4f38a0f017a190c2e983c5150a144c146936114590a3689d8a410e161fdca3d8ac2817b283c19389e70c2a18cc48a891d21ea232405e8a2d0e16102c1678a2d01524f1489d8a40817b185420f90ed017a43ac065829d051a2904211844b158621343968e9110622a943e485b300de14341184643878a2a14289846d09a2134c38580a921da28b2193ca0f28f62b0c89d821f28fa15fc0b38a41137e1cb40bf8327154917cea3d8a0e87fb08544f343c587fa283c2f98643078a15fca3e81670b921a643958ac3064f11bc23583270f9e29822f9caa50b6214ec07885f28caf024c0bf91cf0ffa0772321c53b095d18c64f3821f137d17ce23f88f483230d240c8457b86fa24ac2b6454f8c66185432e451988de11ac3e7857289bb1f7c8ea44af8b9249621fec62f07fa0f1223cc12f03bd10f642e8aba880b024c08a44038b921afa1ffc5c910aa1f7c8ea85e70cd10ff62e4821513ce185429d865887930864491846f153a29dc2ab8213025e4d0c4f343c58d8629da184c63927010bce13083c5088251bc1798308870f42c424a909286fb11b423788d886ef147c8f543698ef22594687435d80ca458a19ed4c91dc50c7609e827885ef0c7440641f78dce090487781f70e460abc3de803285ab102c75b42cd883e07fa161c6fb257d005600a83fe857f005428c409d802a0272041c01501050aee00a835c85530054201429d802a15ea146c01508f101d600a8074850b005426e4279802a0da2061c0150185005e00a8016802300540084049802a0122139c01505a909b600a82c284cb005415f425f802a0aa20c6c0150319092e00a828c847b00541424233802a09e2118c01504e508be00a826c8453005413241fb802a097a0e9c015049506a600a823c8223005411440f9802a03e207ac01503a5036e00a80f480df00540374047802a011a022c015008900ce00a803280570054015405383f207ec1f385e50419008e0d481c11f4d005600a823301b608bc2ac82310222014ca3d8641002a190c0114235886a43fa118c11101b62ac430a8053002a08c411a822f0dbe1a6c20e837105360a6433c83fd05ee202c15d91ac8223044429680db053a044430a84ae82230b3406d805302210be639e87a2859b005434342bb821a0b32088c2bb02210b3633d8689002a1aac390867d0a6a3c5c38983e7070e416a14ec0db053a005435580530cfa008e0118a74853b036c02980150cf20f6c53a8a0d043226f2127c61526d9014e00a8053067a1aaa06dc01501b6093c3438376849f0054360805281b70054118822f05f2014c166843d080a105c2a785f3049e036c8d2878f01fe0a7217cc63114e90b3600a8233045e489402942bb859a281c08889ef043226da070c41d0a35007615391a6802b0cfc00e82bb0676212433e80e10cbe4f6400a42bb803a14b419d80e18f6e2ac205ac09b0169007600e80e106760cfc344867b06620c94390802705ea148c341868d05761b8ca42948101e251ec3f787b885b7031c30d863d059f03c41cb40e1867629d419f801d059e03849ec865681c31a24341867b046208cc117820301e244eca3d887f0ea20f9c38f80e10e26031416d40e1a03e3e04871804f0d720bac07042cf8676007419f86890d0619ec11882cf01e251ec43f84470ea20cc439087130dca407c7c082eb21c50b3e19d82ce804f148c979401d867629d419f80270cae0cfc00e82f910aa08d4117868f083a0f4435d8370804f1a2434180f1227651ec4328751004d0be619f82cf01e229d41be91e910c90b3e53a837d0dc50b364f78b50822327ec4f78a6c804f14b4013401d867e1a2433d801d0e3e0cec1e4801d02160414088833f0d121a0c33d82cf2306499c39082f905990076085811109c20cec00e83c983d607a43e0401d86620cec19f87130f5e0f9c43f87c107ce04140888683003a1074347863b012a0f2428388470fbe121a1e4c231046a20e4148809107360f2483247af8216041408886890d061eec0ff926705f21eba3ddc33b020a044419f86890d061eec88d82f90f8247a401388648f8302441bb47bb87ee002443f809306ed) (ReplayFast.packedGroup 6 0x214492a47139a16212c68345458a8a16b495a46e5a3b645da052c0a50c01100637984008dc7214c3c844b18de212c22bac4f70ae91b860f692128dbf0abc16c46dd85b20b5c02180368da301848a0458fa4ee163a361c193031600aa360d09f102a417a0c8c3bb03211afe2f392d88d771c7438a80328d6f201c40a8372805b00b475d46aba12e2004843469f885610d434f40a7831e01bc01b80a684a3094416b469b89061f8c2c54387870e3cf2347c5e9014d152e2a587b28d1b152c8ea467d830619f2344c6050c0e3002343cad30a2e45b20a9c5450c2e054a341c51122d919f60bc802a8cf7306c338c84b183119a60bc813d03b5020e2dc802b01065022321c2d305ae1a749954631969a18a64258b488bef188c098851722d245b22f9d1690261058600d800f02c1178e89d8c6e8ba70d3c01545c187764b6a2bdc6d10fdd15ae37983db2705156e33b926c86d31cb41b4447b8b8211ea2a9c41f28c914ae3968234819705240658d4c8a3314ac18b4005800a19c2286c00510d513f63de87c30351137e42f92b689a710fc42b93d6894f02c4164449f8832448a240c85726f111be21c83bd111d044631d88430fae0442236c86105e911ae378916288c709e4a31445da2ba392c154431b84824ef2100c31b0065001600282010442088c237846d08ba118c23589ab14f6188ca23892b0afe03c4a1e948502ce29a428c8a5288d721ec231c0050402085c507445d800a080410b85f2811f023c22e425f84be206c37492fd006511763c98110887b18f4078852324290f8607c90fa86fb0c94a2a431b8a962ab20a2c47f097e14747624005800a051455942098a8a016425f913d013a45ca0a2c9e707c205141048591153a18142d0859f0b2626fc5428aa500a6024c507847f06362aec378853d09710c6e412862303ca0df44c2843710964dfc41a8a410e5614a418d43e1828a08245618a9d0b262a94231843c828b051410443c58a6217dc26f4145828a283c1e2821b137d0f160a28a0f175a0f820a2c145154a166c18489be828b16440a28a850b4a26fc0fe83e728710c2637081fc82af052c61e93eb04f2060c03d81d8828b151430c855d0c7215140a28157014235d4037802b09020c22050c6390a8a18640f4820b21f60e5c03783f701410b3e1538234846318e407c820b08ba0e5a104c231041208044df821b0c8508c6104820114ee08944df420984020f14104884b08d629dc9158aba841311ac1e2820113ce0824552849f029204f41678a0f02fe08c2167c49f029a04bc311882503ca0b3c54e449f8c462094237846d14ee28dc94d8a0f0bd2180c30d81e5086e2a4c46c8985127e20d4324872b0a1e14447648a8488d708044f38209043a2a94507805382fe50e4a1d83f107ce11ac02990eb017e179c09680f888d7052409e80f888c708741128a0f0d6e26fa22ec0b700dd01b621f885900d90f161048ac3078a10f6552875514ed0f160028ab3043a17ca15fc54d0312050c94a42858e7200c2104c9e7050a0afc5d681fd28320fa41f380bf016e08240028ab307c2283a1dfc3b30122075a1d9c177030209e2104c8b101f208f410442bf850a0afc1df80050766523455943b3800a11bc23583c5025e052409e8a0f15662a7407c83b30aae47a45308921158624a43e78d9a86c703e41b143c5941e10f405f80b7078910f637081f8878b08f42bf43bf850a0afc237846b08da07943148201087a0f1454e8a9308ba353405483bf0ada14344958ac3122e134c28a85d2877f35340b3817114c209c41df810b03ad117609782cf104a1394561443d8c0a181c54643c587c2080215fc285000a186c4ab912f018e07fc34980cd07d20f9c55983e1057d0ecea1e83c901c600aa15fc621025e11bc2358a0f153a29dc15f86050aae2b0c1d98921104a0f1449487c90f9e15b45308167078e0e721f0c21d14ed0b3e237846d0c0a0b3a142c285137d0f260749436878b1884237846b1b3610f443883e128010ece4278ac2850b080410d8225141e21ec53b4201800a2aca0f3c05f250502f642f83b280db0d0489a4005840201b40028669017a18c433d828513d618547d2929b015204bc33e846f08da079a142c6690c62129c21f8285078a200c9e543c580da279a142c06d0cd211744f3420180da0014334867b078a16441008595151211744eb420180da0014334857b155211744ed406d8af62a94002806d04022b0c314867b0c1a18c42a9846f08d6129c3e4856b1256248c1e489bf0aae4f6c09d8a4c8403080c33d83c50b2a2b4a036ca0f000a2b0c3188733078a21b410084f5017a11ac84340058c6219ec23788250ab6189c14281e30c1a1a0c490806d08c61654286843d0aae15540b387cf025e04ec3da800513f213f44fa44638c4e20941be892b0c6219ec1e289ff000a059c28685190b2e295c9ac89b080db0f141018ad3050a156c31388250cf618340f182130d06248448881f1017a18c4237846b0b2a127c286843d0aae01b40b381710f9204bc23183d903ad0a1633482f50bc6156c05e863108da2a4c4f38fa5050a02a450784d303ca1a0c48a45e38cd2180c9ba455b8af62a9205ec63110c202f4301855a817b18c443083c5150a143c8e5850f0cbe164405e85e288c718c433d8991134e04ec23189a28bc7184c54985131586)) (q (ReplayFast.packedGroup 6 0x24f23c3c55f28fa1bd22d0c21b17e915c610d8bf88abf08bc0b0821b0abe21ec3118607014215c428a85a10b36192449e90f50f0d168605085710b420fb45eb45a18a2a188c30381310e5a26244c5887312360d8c3248bd10b425224603457199b2303c4f887cf0d2205b44c387b510e224e443c8c088abf086c1178161014221ec2b884190c46181c60c85150f8a166c324893d21ea04c42af8bda8f8b145420c862317a21c2c6bc855f17ad1e1e4f88bee88df0cec23745718832223a117c8b1045e21ec685422f8ae2166c31088b102c2181c43d8221174a1454324893d21ea27c4117469fa27631722b8c0a1117a08845d0455f86524e220b0d31d02c2342a158c72b24cd05862af80a1263a0ac4680859b287e181c078852f28fa44ec43f857f0d3e0f9c0b3857121d6048c0b9927b2406046c283872b0f0e20d44c3898b10e2246c66086490f9e1a442888e8d02c224e467c416182c24b9464c4571a4ce241c3958477106a261c4388cc10f9e15c22e0c20b02e6044a2afd31d0de90ac6050931d287e08845d482211742166c27586070c7a03c4297947d0afe2e3c0b389f10f9e1a444c3898b170e21c448d857110f2192423b8b9f0a2214143e288630de2170c97281730abd09aea3e8cc084a703b4484422fa8fa2e3a03ac7e7088207a420e83bb00ea0d248ae85c104d6481c019818b045e4824129802b06e20ac4016490b8a2e337247bc84b1a411e46424879108d1239e47b8c58916b1c2c68340a1814244ec45a42b7865a0ada45ac8b511ce2bc245ac21d11ce2cac05088e707da22d2484c07f023523de4278c3e856f1d0415b48f3843623a2473c22511cd23b620f80c50642446438f841f0556031436f48e78436239a475c0e501d600aa2e9c0e501d6174a474cbfb109e306a3ecc6350fb208a2473cbfb01420fb445848d7883247e48d7827891ab086c33d48d1979e212c5e5462987d238ea050c0a10eaa18a2445c70b107314542eb88c7278918a6050887b107218a459d48398c52086c6024629814221ec3148b050c5219c610d8bda8c5319c45a68671111618a433888d50a2a04c4396898910e60d8c57d88d50a2a19c4468888b0142522441c8529066a031404a811c91ab222c5a48671814221ec33888d28baf181c48d88f90bad234e10d8c1a8ce3086c44586710c46086c468860711a61454098872d1312262c439891b06c619242d08bd52912302a469c21b11163062468c0a1119322f443d88ba917b21ec45844df8682137a45dcaf1116b085c56f48b1843622be1108b5e9157322c4258c8891471c2c5e5489f88324f5244ac2570769224e21a8825265d223e19a938891174c7405047a189461e82441c33b271121be39582b690db019c0ca486b80fa046a351c6a30ef1216e3858afa8eb31c2c5ea4731867643ca30bc0ed22850286050885b044a2cea2d5c8511a410ebe2db83ae841316ac10443c58c2e0f12231c01308c507de1e881f68143132405042bba3ea0aea2fec7690eb100b61b5802c8ad70f6c8994333866615aa00ec30f003913762db84dc812f184c04b44b1886212c2234c71308d114ce30a8532850b214c14244d3882a134a17bc2ab05ed01d62208074896305b42fe42318d6a1cc2050c85b014214441128b370142143c288885b0446089428a821d09622cd456e823115dd216e67780a110b61444672485b8e02028428784b110b60884436851510d521b61188ba490d72e74118c63901e215fc3db8397031202fc118458f8c6a163a431cb1f04422e6a258c47f0b6e12c242dcb210a2a2ca242cd39904c9210e304860716f120ee2948e36904706240c782788fdf0c3457c4727854e1c9a09bc13719390d8e38587ee81430d8c112821d15e20d8c1128b0510460d8c112947b01e221fc2bf80a107ce0fcc0c4818f04f24fbc0fc806f00760454294852f0c622d3441cc623167e2cdc5a485f322d9208e1b1822504462b7a3f1c06f041915e6205857886c70d8c380cb2b0deb086c5fd4363965651ec32080f110fe15fc1f383f3084606240c783630e02028413c9491273207fc0fc806f00760454294852f0dea219468586230c9224f487a88350e563b442be90aa8e031c8459543638afe063c0c4887f07e60f9c078872104f21c4c9cc83628c3314a41d7c7010fc60eba050c6190c72028405f839686c701bc0fc803b067e044a15fc639057e0d8c05f80b701f201bc10543638c720afc400836300de03e4347480f808a0b62393c41303c60d143934801883a05540fc47ef861e1dda3f4c21b17e51a3e87d83f30d1e0e5a3f2d15d0f8600ca3e8c81510220a6a15dd07505751f2e89b9159226e5282380c47f257a1c0236ac7e30da91c0623f86351c6e1edc93b870085a700dc16947c187aa0a823ddc1b11fb11ee631b8e668abb00ec2ae468d8c6a399c3f6868d05511ede23f89068f2f062c3cb47b59622086c5f146a38d461e0a3d7c67325711e4e01f944c8ecb411c3ac90cb0ebe433a3acc7590eca43323c7c1ed22951e0e99682d68dfb1bf46c047798482370c88b47518c0e2cea0d3cf8d204a069c7d647338afa241a380c7010ea11c8e2f386bf17e2161236fc2d90d4a0b4a35dd1f50ea21aec36f426b84d6064c913458ba26e20443fc86c728d6162a390c221174d1c7624e8f308e2b167c68c47138e26) (ReplayFast.packedGroup 6 0x2f2465793eb07660fba06cc06f1bb2305403788490fc20f1c2868c8700de21243f090b3088a3a6c46283c718a60c4421481e508120a9c1ac88cd12c6471417783430eee1dcc06c93dd0a261a5c4ba4359881224bc43383590e95143673e8c870852079420484450622462c47d88fd1196314ca1a88c5068513562048311231623f4629932f19ad03ae07580e5097b17e401542538a52094a202c091064a044a1eec51309a90bf628682fc827f04fc0a7802a872314a420242ad855a4e621c3c8610cb501be03786ad168d0a764838587250501be0378b2a814f0e1c569406f968e029c29f806f0bbe18cc117c85d0a724dcc2d9865d031f15fc078858724ce4a0c483406f968e029c29f818f0c6601bc42e93730cba15fc078947d24ce241c39d857d013e0064435406f8a7e153c30a863310fe15fc078947d07ce0e5c87580bf016e048c03792031d5e141c3c58394841f08147b6418f90ba1f8a053cb3b16562d1c14e888f26c208bc56e860f014d0626937820f25220fcc0c78189101d029e9b08add03c618cca3d857f01e214b4a3e80a71696059c1fe8b1b0bc62d0c4128b3d0c4e1f3c4f88541130a261c46c8871097a46642b9422f853a2d1c447947b045e2d1c99d8b04845f4d8444786330a5a51f41fe8b1d014e178c43f83e707e251f42bf8b4d045e2d12053c87f07e60f9c29680f10afe4cec9d2818f031217a49338045014e0e443368114845f059c2b08e910f9e066c4c3898d22ee238443b8933045e0f7422892fe845f0c448c5822f1625223e59585dfa6c2177a42dcae5042a2b2a2efcaf1042a2b7a14ecb470bbe2d2459d8b2b26762bec582885b08160c4c153947b169a1cb4a3e887f163a0f9c44785e30539223e05480b11e2e2b7a401c803278921ae254819b01a604522efcb3b168e177c4358b49165619d45788b0510b6085456f86150a5a0de49ba93a50ff642cc4bd873890d7177c5a48b2b0cea2bc45a68b05042a2b7c30a940b10b62bc442a835f2836066458e8b4502e23f7a3f4c10f20b5177e59d87e916922cac57d8af10bbe216c10a840b0c561e0456f88c328662c4a3f7c86b0fde2ca2435c311061e2bd2431c70b0f01200e47f8578900302c446147e9969a215459587e395e208549ec8ade8f8b06647db46398c721f8a3dac0ed10d51e1e0b280da84671f841194739963a1f3c5a247218b664dca0ffc41d1b0e050c13c81fe8deb0e94567432ba4ca0cac50d469f95a22c8c09d8b0a8cb716cc32f464584ae0e2a2f1cb4d0bbf2d244268b2a8b5716ac67745718ae251ec05e45c182da05ac5f445a1900203e22cdc2250fd102f601b8d230c4602f401b80a111ee0894110821b0b3633ac5f98b9d28fa32dc4f8869102da1f3c4c38c9b10e224e47468ce88b3721ec2b8c21b006e30120b0c9f102da058205ec0bd006e348a05ec0bd0ade00dc427821b109233bc6028341256d02f61128037017a348a26fc98710e23a3205ec56f09be00dc10d80bd1809137e01b80a10436166c2d0857109be326a2b8c6910ae2137c65b45a1814200dc10d859b17e62f8420c83410d224e245f4459b99d6137c6014571913e33ba2b7c03704422ee205ec0bd19dd00de112803684bf2144699415ba276322a01bc56f04be00dc0ad864128f611a22b7c87b04bf22c412f86f502b6149e424929889631064a15449fa85a2fba232c4192691097e01b825e854b24ac2b7425f91aa056a01bc15b109200dc3d580a102b600dc232849f0a4e166c03688490c82097c0cc82a5096224e42e88fca8a4f01b42d044b18de20cfc293449f806e1194036815b014216846cc8199054a086c5ef8be7074e191c2cd88490a5e47247de88031fb101366f083e7239214bc39e863b0a0e43948da80db0dd201343d14465806e464c27542a582da05ac5f3425f8fc237d46c783bb0e6a1ce412f85d1284100de0508465093e137c01b85711a16340449c8cf9198205b43e7887910e2261c926872b01e214bc2bf92670a0e00646c3806904c9047e0b687cf1d1900de2b8803708ca127c26f815b014250fc4738d01194a342c207859b104a33040b683a709620d1421887cf11be239447091b3125a1cac2b785df11260f9463a82a5023d15c6a3e849e88cb22c443d8720823f0cb408f403782b6212424f84650c8a08840508ba71a02107c0629489006e07e467c8ca5025e342c2a086070ae2196a01bc41f018a0ce401b880103f231840a185e501f217022b8c8dd096209aa24fc15b0b1a23ca0adc22502b50d8e1888b7082b7056c43d849e82b7086c1b18bfb0142056c2b888b10436464c33a8bd50832086c60c870b10ae4d540cc8bef02da3f7a2b8c21b1821157e42b937086c70d8c24fc21b02b60edea3d8bfa86c7056c1b188bc8727105c9ad4363887e0cd424f42cd882e0cd442b9340806f031420f8edf059a07e41e485eb028600dc6c94267818a0cc41db8241222e0e4c156826500fa099c9cb422f87464e820adc22502b505863e793b082b7056c685887b11a5056e11781610c0e0284311855f0f0e15c43da851502b6166c324893d21ea04c44f8869e82b7178c28a86230c0e1904098872d1312262c439891b06c6192461c948902b51ed666c8cff13e21f3c348816d130e328c43889391d1a33da2b8c6230c0e15c428a85a10b36086c3248be71dae))) (q (q (ReplayFast.packedGroup 6 0x18f42bf817502f6130a270c225169a088c112840595be0afc49c8b3f168a51f42bf8b1d0e72059c20244d581e21dfa0bfc3d30b8e024488340f98b7603e2096d10f27d602fc05b812c81f303e40a780f902fe021c0ec44c38a462414061921507224a0a260c16708971f3c202c9f1266221e2051c1eb104e112c8ba87dd23d2028c8fe438f8c5605c43e7838e878b0f543e082990dde20443d842b78a5e0ada1cec53d25510bc60f0830084fb252440e41cf83be252441041818a7a5302013c33b004e3412066c1772699012e2e183c522e5009e65782f1067e13041d28cd728fa0cc46298325190e0a9c1d58b47074a335c1d18d370812012c1858c1503ca033469c872526fe1e04315872d046a261438380d5125e148c0138404819b0cc402584450fc208545e480c70c36255c066839d0a361a4c0bb818107d20fac0e7802b0dd6130c946827d02122074a1284e289830cc426a913b09aa012c16d840905e20c2c643918b11f6232c87a88fd18a6135419f8d371792078ca3d8d39003a224c74880d5127510a62148c14878b1304270928f07890e761e3839d07d2146a178ccaf067e11a4424830b06620c9426a91fd22ea1f7474f81670e561f246d48c53190e335c153893311c6233c17844d58096305410a8bc90117186c1f7404b867632bc192808b067e11a4432804b06621fdca118eed1dd64c1c234804b0f3634e469b8d05190e10aca3e84d48e4b34e469b8c150e4a321a43ec71d1e6504a6009800f033d028e0518128811751ec045885726e2022a38ec87d0e3a425a43ec49709323cd2045c08b0f36012a435cf470e22124479f480f8b461674692479b9a0a086460a4787a73200aa045c08b0f361fdc37487872391022e29787f70e7a214c3cf407f811601fc01547f786620cfc33a411f823e4cc492643af8a520eba134c1810fed08fe019823f04d1200e0bb86dc8fef05dc02247f186220bba136c0931de1082e19a92c081f350ec61e80f8825b08f42f385e5041a082c1f880e901f209b409647e3810e08f208fc627023d1dfe29789688ee714f408d4303865a1d04181474b867e465a39dc0e5288911e623c81f48df71bec0e181ad1e1d1bee79681ab1f8510be510898711c210ba36ec09122110f961e383e48d5b104c9f8466d861e4f8232dc523023a1ed406142f381e60bca30fc6e7006517e69ab89888bc718ac6984405889e080c2d3821506262e2c3bf809128210fbe063942685fb144c26842fb8816200a17bc4bd010e0bda146c52f0729089e0718091027e075a07dc33f00ef0244a0f404b9a3e341407d944b009634da029c09105f5012e07d806f00960cc404882f71829012e07d804b105a2194234806f0cea508c0488f4d00a60bf4a4a8bc9190e314c058828d1186335c30f910480a7508c03781f1044e229c43e80770a26305464380530fee189c69740fb809601bc1f78d3701f610a420f8553018a07e4202813d11d503ee41688650cea508c07d43ef809601bc69b83ef0852177e062841f03f204f42a980910ab30cc408982ad0a8703b401543ef905a21942348675284608545e483db2106114431583ef190e1e0462943ef990e314c65783ef11851436294811a87c718ac21a81710f9e49348d8898907c64d5a266c5291165132e26584cd0fed12f643f857f07e605d40bd823d008a4e621b2c42b12050bf617e8364894f0f1c1d981dc88c30d141d2945887cb0614759428d8e5a0c44426828c86cb21347308bd917a62d6c5f583110e5a0a3217ed47d109a39842158bd917a62d6c188872d0e160a9c05882fd1186230431388cb181a0bbc12b866a851b0a9c14682fd8e16129a17dc33105ef15fc078817502f6011408942c9802e0772025c04b1a090916377824505450ace080810f24cd076e2e39419029a0ecc0ed412181220f6c723404b80de012c0908d390e0e51ec60a842901220cc420f80c503f2044c09e80ed0db904860908d3881d70c8413082fb05ee0f0c0754121824234da0b7c5c721d104ce2dd86be82434ea4198812110920f6c64380d902660c4460a942d06b6335c38f86fb109200c4697817107b604441f3842901220cc44be8553018a32bc08981f9055a0e9400b8fa6824304841ed8c1502670cc48f491fd1bb2257407480e302ea12f2090c12102660c446434133866240da090c331190e0c441ed812119ae0d6c38f82af0852107c4be80c50ab207e46578237025e10241d2834506ca236c8c5412181220cc422287e10852318406285e50226047427a8846809734e40258d3681b3116409040af81b2416a025c04b015e44e207dc32507b603ec82d812188ae409a07dc31318a503662299082815f012c2308c1518a601bc02580af0626508c33a832507b6409c10a8121074a0f6c1928091089203cc3a791670566036408d840527f603ec3f880db1b822e2a090cb9501b30f6c192809101e61d3c8b3840501f61fec18e81de815f3654025cc8700de508c629947b182a012c2148caf27d60f4c05482c9118e23e41ee8d15015b024c2e794c68097036466b83a518a6102c1888da900de19d4a11842903ca0d141538aaf01220f6c7958e7d26260f9444880a9015e02b4025941905fa34a42a1816f02660482214c21517910fbe05493ea81b350b40378dd901b20d6610a8c1481b3508c33a806f01b2) (ReplayFast.packedGroup 6 0xf4c0564209913e4fac054910f0bca052c49c820310720384104821d19f230fc67783b919820f4c0ab83151a021e241ee8d07014f214c1df809101f61bcc2b59137014d0f762a08625040614543858649127a24fc4508929122e28d42b683dd01aa11dc5698529120d227e5a9883989a6082610e821b04122cac41c89390412087467c88390412227c0ab83b9043a33043ee8d00913f0874685483996a608261ab8415079a20e410483cd127218941018357029648ac9638d4d223a0ee4899855100522b4c2cc889f00ae33643ee8d2a913f19d462c8d3b1a460c3c28b870b112b40dc0879098841310541ab83cd041220e69f6851c841348ac10b817f177e0d5c88e85510052085c41c930506162f3c44782a717960d5c2a88433005218946b4872d130e262411a8871119e0814177820910f122463478bb8911f085c5b94839842e2e5c10b8bcf0fbb05c422547a59c4652623c4cd0102e233023c0c091298d1d6e49e90f50e2b2fbc60d89f118211b26721802a877f214ca0243b987720efa35dc6ef1b210606378809308fe0602343cccf13e234b22fbc5f719f116b62d6915a8cf733944278d188cc72f3c4278ba68bef213c69644478f122d3219bc48f217d0aae4058374848f091c75341f38236136c0894147828e00aa077c0ef088e07ac19082ab083607cc0648da5066d147601485d70496198c3ad85f7042e147456f8561127252a4331851d09a618c433d8687225e18843a886490a2a2d22343c4d30c6224f487a86871d222d22343c4d3169919ee8978b3a8cc714742fb8635843a2caa2fbcaf10a3b086c39e851d09a644bc05e451d844a086c3208463006e2fca271c24b15e1082e37b82a283ab138c5954085983221445fd4029805214741258c110436085c5a28bc507964cdc39883f11aa6024440394c6805314742eb824b0052021426480a1079610540ea820b066a17dc9b741d5899202841e5805903aa085c5e584c901420f2c02c81d5042e1d545b984c90142016410b88d108661a3c5e745f781221e042c58d8483ab105426480a10796075419a845f07e210fc3be852105931ec456941d58eaa2f540ea84230e61075633d8c19028b1a3c60d4085899248ac05040298a3a02140a2802882a703b407387dc828b085c0a28bb9079601620a2cc3d0bed01fe38a8d2c80b330f40a593eb016e02fc13c867d00f6075a014c0850a3a175c12580290eb6086c3aa863080531d6c10d80a1225e085c0148ad703aa0fd439840298436028489782170eaa2b84331937f1316246c4528989119e189420a86870142148c31a912f0cc6086c10b8ae100b2051423f80d501ce00741ef802902ce0cd406486bb023a1b248c7807e810b14742eb824b0f4a30141e58c3d082a02143aa81530592148456945f7867620e2290c67b1832306c2fb8c0a810b14841a0845f07e60214043807b0056030c9cc484b813a07723d2c51d04960284897873d915e2bc218ac90d0b220c5453f446b843a3012023c8530a6e12fc3d2873d0c7647242ff80ed0a061f5c23580469033095c07d4735a9861e8a023c0470f3d1ba68ae88530fbe0a1401887350fca00cc37488189073024432d47e38c122d7a28ec51d0496304410e8d008fbb021c015451d849614743ee821d0fc620861118b5e8fc7055c05047dd843a088c0708b5e8a3b092c5fd851d0142085c0ab8ba68a3b092c5fd82170a391ec62dd870f88fe1c3a3cdc515121518f631a852327ed175e62d85518aa2092c31e84d307a6322c5ed821717024b1c0a58bad1a9a1d6c4be8157077e31f4a6780a9191222ac6118c8518ce1c2c28a89f10bae262a3c0c091272d0efe0a583bf27d519c637881808b731cd43f241578b76055a29ec3cb0a7a4f22164c093079619c402c85b9029e039c16446718b7243a231ecbdb043a31d22a8cb05049619c2231c0e10b4d10161898af285272d8c1898b7e849b1884425824d052627c2126c515098631aa125c24b049a21ec63a424d90f60932046c5cf011a44aa126c24d04963292126d47b0496101443d812d07a603e426a85511752340c684824d0986118c0bf8cf1082602c43858cfb0b261c4c41c455189aa03e4a1f83d3044e04b40f5864102fe03c431e887f0afe093426183f107ce0fdc0ba879b0f02143c39c92d501a6131c28491f50aa237423cdc4d50e251e06a5b84350f021e6c4c5891b0c92164c67b8ce90d1e30da3cdc13113e232fa3c0c43519fe33ac3478c388ed710d45d28b69173a1c96425868f861e1e02260c5930b32337a202c24b098221ec3478b2d0f121a3c2028b2c8d1f02f428ec0e1174d1306125822110f62caa231c87b188108263e4889483ab0754004851d04121daa21ec72b0879028e21080a284971c942608223171a05ee078863d10fe15fc1f3817502f609e4231868f04951ce643f83f30afe22fc9cc87e28e4b51ec26087390e491e06311872d0e164fa239cc22309820b6c5c64725817a2c4a375c0931cb115262a48147025648e22e1c089023914f60488084844f50f41dc817d0792089a260d47b0981138e4288b4886c70c341b144e1826233644f88bc2849b106c43f84bd07e20932260c225044613044278bcf025a2d32260c22309c204b45e7822309821382261d4850985130609680f902fe2f145df94810afe13045cb44c381e2)) (q (ReplayFast.packedGroup 6 0x33e431080770b261504683838b80ee0bcc45a84630cea181c01485150c9224fc491838a8827173c29490c6871732942ab855506c20f6c83242f380ee118c6774077843a01da104c16703f901de09d807717a905fe0c2910880ef087403b817f0b7607f6048945c82ff00a409d8077049a2f940bc818304f250642dd8c0b02fe1c3c5ff417f82fe01dc09d8167030a07f434185d90bb6188c1048bef183610941a29417282a30645ed86a705a908261d28bee83fb04ec49e894711ba21dc5f78425068a0e9416a8389103230620bfc463027611aa03bc21d02763044126807703fa0f9c0bf8e79027630641268077029a00a409d817f0c42082423194930a2a0bcc2cc856b15a501de10e813b182205fc104846302761a241c594cb027600a403b851108f101de42986210c922f9449e894711ba21dc24f885308160d141d282e50af20c2c5ed873f108201dc3e48644871705fc09d94cb08c60824310813b0d1200a426982f3881619245f28c191282251c189870b10e621dc3bb872b05ca104c5f742e5884a37a2104c463081d05fe126813b0052087417282f303b6102c60d8c1117ca1c545f78987068a0e9410487cf11c20c2c0bf838a83b70f1c0ed42f385ca0874231813b182600a429782f302763014605868308f32b4c1cec09307390bce49e90f5183610ac3a6872b05bd0b9610e824d0276118c32082e5029a487c43286750ada3012172c21d0276304c2318c0b05ca04ec344813b09a619242c98c1085cb24f43ad90f51832306c21582e502621d343e48bdb0e560bca231c08b049910c62908bda808f505c02342df867e0b7ca14437d81220df21cec6f1073910b62cc8c10882711143f08976881f04ec602438d82762f521b1c515054e0c3c207888b0c9202a449f8391058e2b4a17ed33f113a1ab2163c70b1246245c17e85dd0bc20b1c2aa431581261dca184c21d16bd0936126813b15ce0f7216fd3bd0de61e82126c13b043a20820adc345074a4bfa09dd47b0276171c0be815b1866130c0ad824d05be04ec2e3817d044644ec6658c67086a1a3c66c922b19810b7e09d85c7061205f45cb424d82b604ec2e3817d19b5056e126815b0826088c09d8309290a2db20adc4c3049a056c3118315086204ec2e382df03c6088c89d838d1126261441987c925ee0d8a1c6d48519090b7e126813b061252145e2415b849a056ca428c5082b704ec12682df071a056c231922b1a150e3609d824d04460b7e1849485178d093609d8309049a2dcc111887b187d09361c689f1130a209409d8309049a0b7c1258345085a103ca1a823503c611e49158ba688f304ec184824d085a0b7c1258345071a27c44c28825286a078c2078235098621ec3b5438d98b204ec184824d071a118c91582231a15118e16f824b081e0d1421684c3044621ec30481e319e23424058870b0a2a1ab433688c70bc2135a1c6c309179d093689d8c232276130c4218b81044609349158c74849b056c4f883150446103c89d8345130e23844c288990f9e10c409d85c7098615fc43d816718d609341c680b101260e8c23c444b87b2024499b833b1b8a0f12209cc4f146e30fa1b2c4090411093663b8c7318d21664126413b82f604ea1b1cd010527084468e417f84ae01da09dd47b02760a4c111817f10f65214679417f8526088c09d836310f6078c0148c9d227651f46368cb902fe21121b1c87b19f50a4e09d8bc1290a2ef4149887b173d0a4e0148b8916d6103c89d947d16f62e4c11ac30d04130e941b2413b8986529c104822310f604ea108cc85189e10d4915868f1a6504ee014813b046a2094108913b10fe5214a3e842319d630e46378727197508461258211193d08d609d94851a0504ee0f186210b2615046858825062a04eca3e857f02ce112c65b8c2d267e225c44d88f1124a1752104c87b28fa44ec26194a7041203c443f948508462f1c5da8b6d16fa1a3c3bf8bc284130c54310859301e221fc2bf842302ce0a4c1b188fb127a19242258b670a1e08d428a8969081e33645d2820916fd0d8e2b090f5125227c43a6830516ee1cac23b84f109c10a4e2c9862117762dd45cc8ba917060e942bc88fb120224a448d83050c921a0c23b850f0a2a2ec43758bcc846b103c5bc8b9d1722082618683a5231505f60be86dc82ff30dc4498cb882af0d8c14940a78c9245b42c98baa805300a430486050c0e029c0bf80e1014e055c32085a706ae08d20bfc57115aa24e459c415786ae055c053c17f0f4a00a605380290ae2082457880a706ae055e89d851c80530d5c053851d0052190489d8462814f0d5c18a84130296443c1dc85e50a7a055c053820908264fac96380290cea02b45698bd5180a144460c8bfb0e160c4c44a456d98322fec269870b06261fa4868453d8b220f4c3c0415788260ee49638209015a055c5698c130eb619242888c0489a7306428a8c048827082401483dd90422fea1e5c0f302250efe3ad864880530d5c0148235864614720a2c57115e100a61ab831500524b1c104835717aa301488e83b90aa214f45f78c19085a134c0a2402986ae0c5426983cb04120d5c88e922b02fe15440148bd518322d7c60d85210c420a9c1878413086a1a3c6b4872d15a608d460289852266024c29880d5113204bca094315a276092a104c21b043a20e41048b2a815b) (ReplayFast.packedGroup 6 0x18941ec845f084614543038bcf0262262c452891b00fe19242c8809103fa1a2c0b38123040e094c06a8ad302261664060867d17890ab6001809117720a4e291878c84fb2e040018011082e4492008c0110006154c062841f03f204f404885590005094e1368253008900465d38011061109c6188836484bb109c3f8404d90a601320b0c62702c109360ea8b4684231024172420b8b4a203a0b7c52d0729054620c93ec828303b431e413b8c4a178a066c75100dd02f61ab851c81730d5c2a840a7834202f2043c1a10ae100de264803680ff02e41564055834215ba029c5cf0cad012e2f287228023014c001c13b0006004410b8bd48023000c02a807f175a2dca001c087042e01fc02a922b0006171404983d903ba05bc0a0804b0022021c5d68bcb014e21a45e740a7886e22440668b80809714c402584b300d2030a001c055245601544348087042e01fc02a809107aa4cdc014833b078a171c0fe806704e61a2c09d80a707ce0fa40438bad175e082c15186d70dde1b9c00192f9006605445e58bad0a2e2f3c5c0830f06d1082e072827724760caa043c0552456021a0c0d429013a25a20a8c7470e75033619488eb0a19023e29192d6810f021c02a843f011e01fa043c13b1832015403f8bad02761f8c01480cd266e0cec1ea8091078a171c0fe868b0896019c072818105462b4c3739143010e306c02bc42d00ad039613b827c819b03341f3807f00aa04ec0148329266e0f540488d3d078a09cc2e381fd0d16098401080e5288a067ca188151054613b437787d882a3171c13b8949103a160c387832b15a5033602a807f027600a4053d125266e0cec1ea809111060f142e381fd0d16019c0a88141033e450c2c586730761015e02b8bda811f0f6442b85c7011d01fe03f8c4b014e01fc62a807f019a1894105805507b210649f6912f0422312428a824d0b3e311c312805507b210649f6912f1892145412685930b221394049913303ba0524627867d01ce1862126c6050c9217cc611421180fe082c02a84e518b1082e03f888f019b01fc1c640a7a456015203fc055245601fa046c84b03bd020e049884b21d101fe03f8d2b0276015405384e500fe0f64897841927da08440668d2c80ff0234053805507b201fc8998149027a024c20c93ed0b2200a4105808307ca02dc89685e70bca1f2c126420b811a029c02a912f00fe164c20c83d927da0a4c02a83d92266052409e841927da1394105424da66e0cec1e2420b9a6a020c07383ae80ff023409d824d1a5604ec02a80a709ca0234897841907b24fb4126821100fe033621b8d1b0d1e3202053c0a70416085c5df40a7811a033402a813b00520f641268093014e44ca126c59f15a5082e09d8c0b02760154066808d0b3e2ffc04983d9226600a4053c0a702f2058c02181818676082a066c0cd011a085c5df859317890336046813b2999023602a80cd0302023401483d90b7611bc99b833b01220f14345844b0b1609f41514211980a306c311824c819b023402a8029010e16ec1ec9337067602441e281fd0d1605e40b1803f0086044c15180f30b15021e2dd83d907ca06143f3866b073210e4a388093010e033472e915e82ef0c3c39740a787b23aca02bc62300ae2b4a046c0552456015405384e5011a0154053825d1a7634cc69587dd08de3362046c25d0c4a023430385150c9224f487a8055014e06040bb846f042209c4343421180aa084469a427180aa00a409d86250302145430386490b5e108c99b833b01220f1412b846f127a232c0f28271054e0c3c17680d506c509c663387dd19150976053808d00aa04ec2728c13030209320bbc0a700aa1394014813b011a2f940538055030205dc2eb4181883244920bbc029086632c43478cb2814f00a402a808d099219d409d818102ee029c98782f2814f085c5df821711462f2c16483d9042e181c28a8bcf0826029a0bbc1770c4230420bbcb5f0c0e13242698177181509362648c1b09a6306412e8bda830309345f2417789124cfa046c05524560154046912f02ee347402a912f291a346c02a84e500aa44bc09d818104e20c2c1948d230c4a348463e82a700ae14ac56980d50126173c29484a70229060602a912f19961f74691417780aa0234897840e811b01549158055005206041798869042e0f64a4c8bb9179e2f2c5df80a72266173c049853103ba05dc0468162814f10dc21c8625175e145c02b80a7170224f419493ed114243d41f483eb0e6e1d3406a872b26890bce02a88690593085c5e28b97179e1f745df424d842e2e320c0c05510d2060402a83d9027600a41268bff2266173c04981dd02ee058c60285310119093609d8055030200a4218832926f2024413083c48303015409d802903022ffc43494991832304c28b83be83030f6489985cf0126520c0ee814d8246067a03bc31d03ad015603b8c3f049a05340c0813b049a16ec0a68ad301220f6c0fe93bd0de61a2c1f2832b0b060152126c24d00ee3404164812119f10b2609d807717f6053417984790a82164c3128029194a181c288916d127e248c2ab855506c214bc3609094829b01dc683824d029a355c03b8cf902760e2c2cf82c8871704ec03b8bfb0c4a09340a68d5719f20bcc28a88b50c0e19241c5893f0bba245c268414d849a1094090c14d0241109603b8d0100ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae99d80e9002a2dd2074cb8d109a2e5c1388b8081c74fcc5e540cf978a2d7c9f98b8d019e2dcc5e58bcf109a11840758b96819f4fcc2e68b8d16e62f2c5e78b81109a0c441b28b970c5e14b41bc847b0bce17a42f5868b01220cc4401932302390336395852d274502f607982b0802b14b400a40b98006305205bc0031a71029e0018c52814321f438e90a109364252047c0031a29021e0019384810b0f4c1a68e30810733942ca8cf8806f341c61f870b19dd00a60018cae804b1c2c17d40119a0a000e01b801104460874112808f0106000c21580a7158e009447d90f5087a1d32012c0110446029c112808f043a2b1c0438ad9004a2b2c0148acd2882028456780370106113c2bc821102620c440428adc814f00dc04580828007023c00882250005021e01b8011044a113c0668086810b14dc064871b067217ec08c80cf01c618e2008c011011e021443d80110442023c595408583e202da008c037010a2e9c00888c8810b021401b801101060b6c3804029806e004401480bc81430eac37a408f806e0042001cb4d28f6023c1128003010f00dc0088086811f51ec01b80110e02000e9d7887b10ae000a042c0370109000e21f84b1006e000c05b4085a25e020a023c05b032d00de2c68037011e21243208469008e028418383e70f22021428d8217014d00de0478641008e02843c8808516a6023c02380a1006e16ec320846910920c1c1f983db03fa1a2c334818302920c743c340a184be3402047c08f014202e422382210cc5028605c808f088e23cc074808f05b60282047c84901d210042978849067e0f6c3798091011d03a602380b91a02213c69a40bf8a36169a05cd1d90172011c10e9417182102e602394171a01011e2c68046816f051445d404d87d22d82023c047009a029c3208469042e51ec04240a7974e21445e540478b1a011a051c69f00aa04da047c73512d1011e023804d0cc6023c1108446811f011c026866309aa085c474406d81e225a202ac13502722e7a023c06d008e080c02684ea808f011c026806d109201543d58af080db01b410e804d15ce01b6424913910920134036804d07b901b612580e906ae028a026c0a7018e023c036804d014e44bc0ea864108d203bc05e8561109202dc10d8084816f47f474f86930336412a053c06d009a02dc0538630816f01340368527006f16ac01b81d480db0134424806d266e1c4a036c08b09ca0134077806d27d604b41dc897d029602b405c83d3010a087433a85ab109230fc12888b52132040c087810d0bfe3dcc81b81d705c251ac80a406d82420134036817b043a0212036c04d016e173c67c85930a5202fc062841f0aa601b41c840bf8b5619d461f88b50c8e431a05bc04d28f6021410e804d28f602140778ca51c0a18ec67280b70bbe30fa05bc5ab116a33e4260825103ca181c2b0884918ea341c3c48cc1054e10cc18782c7119a24ac4b1830510f21f2441f872b05de1dd41c084950122243a036c25303f10136026806d016e44bc22382db11e502de036804d014e4c74223406d809a01b4915821d02f623a2036c08b073a01b203bc093255101b6915804d19de158433d85990a2201b49f5910f025a0ee41e980b7017e23a429790951a1633043c487cf1f9242742c387f505d101b6090806d01220ce4a45406da4560134677867b0bee1504652817b11d214442cc80ef0c42239c6858c750a5e01b41e3942907663f2410780ed01fe01da036c1e50ac233043c487cf11260a92026c04700da0134a3d827315e20874026947b00da09cc595404d81de381407a804c81df212489c80ee84e700dc2cd425b865a14bc18180f30e82141c18a8a5481df212423282b70e25033600880cd04962c4c014c08301de00a2066d47b01060b6c43d82ad0022113c111947d0afe059c066414584361cf2066cad115c2056c567408796560874578408384e6157c00880a1010e2d14139825b07da00440438b3b05ca021c00880cd169a020c0438011086e2c1457d87251691033612d82e504e6020c0438011270e52241648b4d010e033431282df1d2214544c5814526bd096e041821704b50b9698e827285bf2c6c3ee8b3c85932c1c57e87dd16010ab60088b2a84b7004412d42738022021c31a808284b7021c56f4145814252a2041c011010e2bc443d8145227651ec008808709c6021c050857f28fa059c041414580220512098caf504462b22041cb1d169a2cac0ad8b44802304c400183350022015e1ec85cf099a020c13640118022085c0018131066a105c240922b224a447c56984310262000c19a84170902447c0488c1b0b8e04c49158003066a105c88f807f224a0f64008860903ba09cc0c18057183109463cd8ced0a22338a122cc3d005504c60088217026108f609f91328263000c198800305ee04c45fd41a988361df2098c223002103d689b80fa802b12f406087388023000c0088339002a0244a4540e9867203d48f491fd01d2038c38c8175047a011412840158022000c320852f00fe0ce4048831b01f60ccc1ed82450f6a1e344b482df002a00ac139850103524c7c27d861d0fb61eb41a940cb8c9a114c12d40118006004419a841701962f2c0088003082e0cd409880cb812203140fc80cb04fb044c129c13d040f01fc2a14131855a000c0088417066a447c240827d16be) (ReplayFast.packedGroup 6 0x197a152c16105261854a174293a67632120b0d47b002a09f499d8b050b2e150499d8c8b109a058499d947d18cd09f6296948504e6063c9dc42738a5a172c049912a84e321849ec426b8c4e137c9db426981fe0232129c4bf0a3e18bc1bb82bb0a11084630993c084031d6460241d596e2228c5db41a982d605b45f6418383aa168c0c1413b8492080202bc33103f20bdc02b807f8172004410a820e80af015c19a841707b6117c1f9807f0b7607f434587930cf9015e43d80b9065e066c19a841707b6117c21f813b00ae07e443d8253016e09a40bd833508ce2124510898b114a261c43889851132105c22f83f102e228d456980d51be2083c10881810c1e02440d485c7022600a40ef80a908221d12134c7cf02f507e62a98091018a107c13e81f884bf17f43b287610eda4382129c091052508c61a683d30e19009e41786b5004e1f4c337866712b208c2013c6b512e2247c4ad89510cca08c2000c3810f4e0e0c3ea8001246d000e001802680df000c0374251800611f2125c00315d908d60019422844b000c60b422380063342110c00315ed08760018c208437000c5ec421780062c0a108c0031a3d083e0018bc88413000c63141e38006324a0eac003198507360018cbc8337000c66b4183800633320c0c0031a5105f60018c4c82f7000c697417580062c9a0adc003161d05160018ca08273000c58c413780062d1a09ac003185d04c60018c3a81d7000c638401b801e006c3b340cd974a08645ae40bd802a0864041c21f16bd00de316857f01e21ccc32e40158006341401b80150b663402029c3310b8500560018d0500a62fec3198561006e164400a85cd0b7e2cac67c85410a5a063ca3e947b0cba3304685884902c1014e00180371a0a1734595808300a6000c01b8d050caa00540ad8ce48107000c5958d0527b2014a01bc0031a0a14b4001801519ca056c5d38d050c5e00dc32c8083031e341c0988b2b04262fea041c003006e340400a8ce51a0a184c3088cef0106144c84a4037800634149bb80031a0a1c840018d050c5a02f4424801519ca4eac677803719f205145d38d070a2642542d18b2b10aa52146858bfb0c5603ac63a8d69130a24bc3568c3f01220cc409c40bd800614b4682403780064e3468240158006341400a853b02f61e6200ac0031a0a17246808037076e000c00a8b2b1a0a04dc30a805384262e9a01bc00302ea341c682853b1a1600dc5fd81351316197c4248e911a1e033463a40378006005459581751a0e341429d8633267616f463a8cf90e5a047c1354015800605d46838d050a76172c09b865f0bce184c30a8849174e02f45fd933b18ea014c6808739002a51ec0548c3f0bde00dc6858627118502f60018d050b9604dc05e817b1a0102f60018d050b9614ec32f80bd10aa342a09cc139023502f60018d050a76172c32f884902ea341c09b813513164dfc68780bd18e905ee00185e71a0a14ec3db83ff0b6213648ea80d501e2342c32f81670f922fec42482ca82eb000c29c8d0482b7000c6829361187e022c677815b276a341a0adc7530a261c2c33a9098828b000c9f18d048273000c682811d015203c40798bfb18ea051409c85cb0a66329432f8ba710924cf444b90f527e612bc683937f1a1505160018ce51a0a04740a2865f011a204c0504145800617346824139800634142e583d3011904de00190791a0904d60018d050a7604d45958213174e18542e49180826b000c09a8cf90a82341429d892d10ea229431380930b9604dc1ef80d5022a04e466087cf0ae611dc47a41398152129c1e38ba703ba077c3068269025e17bc0fa41378ac2059c8848788826b000c682853b256104c600193f31a0904b6414882b006504861f392cc81eb017c24340e98006321a071c0031a6d01c606486d880db00440018071085251ec001806d0ea601c40138469195e2f241ac80031a5e34e431384090ea6130c17b913b1a3e508c6298801190d01b600180711a6e000c0388bc90a5e08540368c14819f032c569407b8a5e1a2c0c081fc80e317349cd802580f61734067802501c603a46598c1b02fa4cec0778cdb1916348c1d282fd01621c2c69682fb109201c2074c07b042a033a071d3f31a75009603d80cf0b9a038c42680e9042a32b4608817d267603bc66a8c851a3a0e94058802481d3213420585cd27e6189c10a862f0a5a46e41bc847b0c0603a40758313109a0d9407a817d1996333c17e8c6681d30ae45f280e9039a4cec05888c318b503a68dc8caa81c74fcc699840b0b9a4fcc10a937710923064658817d2676336411a8c88819f2f3c5e285cd01d2038c0678b5e81d314b49f98b8d179603ac2e691b91702218c5dc40cf82fa4cec074407b819e01ec10a8c4f002a3042075c0f3286101ee03d8c59019e01ec00a8215183501ee07580cf0b9a01ec319857f10fe14b439c8379031e05d41fb847b0bce17a4991856a80f717348dc807b042a2f5203dc5cd00f6173410a8be526d20de430180f5980a2134313882503c62f6c6058e910a8226144c588ef1132132c99e407b864214b41bc80f3120e48d4266811b00f64a0a075d3f301d603d400a8c5681eb17349f980f5274e00542e6817d27e630c4104815a81eb005461440eb819e4fcc10a8c18819f033c075801516d903ae2e6817d01d6038a077c6130cf1)) (q (ReplayFast.packedGroup 6 0x1b9c09d828904fa1c1427c86750116531218dd15d0635054e8ae87df0652054c18d8637108e4e541f883e7027e4e4407381d282a730f42dd915d0fbe20743e182a903a6054c0504329895a015c2dd830310a6023c8ae86370fbe148c33a8321103a1f0c154884707e61c1401984830d36072c1954321a2ba18dc3ef831b108e0fc41f383f327221c1430f431b8dde0aa2181d15d0fbe00c418383f107ce0aa49c887ea850b0a142dc42fd8b46023a03bc53b00ed0bbe04280e280f301e42b285631f690b4e7d580790ace410212fc46d00dd08061008c18849b1fbc202424584be1d9419687650eba1d8c82c41bd813a06f211ec0df09fe1e8a0ecc08900fa00aa095c1df037a01ba093c127025607641224045808a0b4a0cbc19703921eea0adc15b011d08ee046811c8143028425d808e8463144c04741979e8a06d4784400f801e004c11d8196810b02143a9858d07b609320b2c19904963eba06dc19904963ec2042c2fd00ae0bf41778753109216342348015014e0c4c18d83210bfe036c33a8165046202140a58e4b006508c62c6811181f201fa06dc19b0606024406d823d2386044411882a8847b148c25f85ff0c7600c4284850301da039c11e848684631f5c3de94c90512206a06dc0910a4612fc31d80db0d762414281811101da039c15483e7027e08c2190c75310921634a16846886371d4c424858d227211a217ec7530b1a093617e824c8623086405c42fd86360052177c7530b1a0054177831b04990bbe3a988490006163400a80f900fe015c04582fc80ab068402a415ba0be3c8c247905c827304e41d2815a851b12e4177808e81bf12d406f808e83cb0cac04740ab8c560794396937f01560c3c4c488cf068503be3a9806a811f023c43d8ad2811f3394569808f01de345a135c2f500dd023e0478ad310ba025c13593d300dd09ae0478ad310ba087c5d7853f0a9d091636d806e832b2fd41098ba082e318dc033895d0f9604ac0ca40fb81f2169a065c4350bf220da03dc17102f501ae1358011048a04dc07186f301f60f6c19f8091019601ac36994d900f5032e33880cb011d09ae12281372456038a122c321048a02e40d080e304d60c4415b833f0336004414680290a5e05ec1a28011075203c48f480b710de46ca146c17b034224e40c08597051a1744194845921550a3604a828c865324e42e89032862309140e780b884d70c8412280b9062221240cd80110342073c0bd816d0d221f3c1358029030224e415b4321848a21ec05c424581c6091433082f0848b0914178c2190029091642f80e283f711240fd82f081b7024415086c50c760a64124945f2642036c28480e701da09141ae40db8e860aa406d915d29a60dfa181d1370c7612fc29185ff0c2e141217ec2350cea02ba17bc41d03d20d248ff87ed0f7249a436687030fca04ec1b842ef85de0bf417b83031e810bfe1ea847485cb0b942e08cc882cf0ca4165816683df04b40f742cb90c24c320b3c3bd04c20c843e4843b06524e24233921907d621249e68167101a0bfc05b80d5059602e2196d0550eae415a190c3c1088218a49f6431d8c2612fc329431b8432069e07c80b881471ae49294023834e008c7c181b51f1101560518055170d0c56308904880031af400041b383663f5c83681b11e8106ce18a8fbb03663c9218ac1b503923c1a15fc24721f1078e1d483ab03c5073e0c8948501f221ec00180e30a5e0adc078857f104604620c8c87b057e521415b40f9a2760c4443d80110ea603e4163884d105a219481e40f986221d4c43d882d10ca0044215884d0662029c205800306160c941e880e90322066c39788fb05aa0ea409b8293012603e42e786f72502207c0e7857b053d064619280e90e5a000c1e8887b0022213419880a7061606442218349044e05ec7518627059e0adc06a90fb0bca07fa188d47b016d0c26838830921021d8c83f4309a0e20c243ae907c86131d5c83843059f7a3c9c0d9906e86070bf42468f4885fb0bbc17b849709163d0a17bc49b09320cda179c37b10c90bbe4358711093a124c85e42e185c22d5c10f8bf285b7179c96940df85b6037c35542ed95a6144c066c0cd043e084c5fc42e184320b82172c5c102d2300a170c2131739047e5dd8bb51766047c5c8420b8416023a16fc1992382153426e42db8d563cd4247908a859317a495042218bd23fd210ec6bf26d9036630985f1275502be06c80ae8263500c070806e81d703ac09883110439085e10b830f04410b1e008831101d10ade008820f043e04da075c30f062603aa149c753052621eca3d8057098611a443282a5846a19d485a427d9e3a40cc249902e81df51ec68c808f02c21cb4a3e857f02ce18cc13e82a5162e01bc309853501de4e941fe859116622cbc92687cf0c4e15049d842a5856e0a9468c884d011e0584a3e842706224454163845b11f6331c3978c46858f0a94a3e83a9198d0ade0479361175e087c152c87b19c909f6a42808f0b9a14b413e42938b9a14b4a42827d831e0de20b0c87b04fa4cec0b0829328f60adc6418b0118da31fc152947d18bd0a96426842b075227c44c68877043e0b541528b7a856f18cc158c52d07f90a969b08c1e8527058499d852d23a632020b0c27d02c20a4c152806f055b184c29a93a4854b005499d82a5043e2e0201bc52d006e) (ReplayFast.packedGroup 6 0xe5a005c06910fe03c493d8472800b51ec0db8003000a100c0074005836e000c00c8753060a01bca3e813901de080c198830b0016197c9358849043e2dcc5cb8bcf07520012005c3310ea6000c43f8305036e19d400c806f07ce0fc4a3e80f10afe03bc31985b3031e197440888150016141c184806907520eac93d90eb0d6e087c5c2400b800606dc31985b3031e1974408875310fe0fdc18283fd0afe0064198867500de51f407880ef227607ac39591f50aee180427b80df0216087c1cb811f032608c484c400588160a9c3968825084e0b5447d88fd21ea232c0bb892f106235a400e825d0d7a176c027822b24a2219c45b88b90f52223406e800b013608b417d82c504721c24002401980320a4a03bc00325220e140808326801f1d4c001830528fa03c42bf809505d6045400780198dee01da007c331001e006406941b78a5a000a05ec33b0179064e0ea8b730e162ee2073c1b71e6d01d60738613032601d4037823f288202f2133cc0b042608645cf41bd81fe06f2132cf9b037241da124cfcb035a418211fc33b21e1064e07385e50bce16d40c2915282670a7481940e781ce06143f3813281cf000c03a944121e2169a03ac6150006004420e83490776457403a808b0492039c1b892ad0a160cdc13a8339090a08fc17440e7802201d404582490a5e45743e184fd272a074c073819304ca1e5a0c9d15d002201d404582490a5e1f0c27e81d301ce064a124c00321e2099a0c9c3bb0692064c24286c883271f9c124819301da163a124c3bb06921b2211fc279049208fc15a939884cf2194133833385de0ccc0714339883a0d242978371255a142c19b82750de6037a19bc7e7244e49a40c986c304f24e6219ac0570b4d0cce11a867501d6416a088ce7f0222038a0bac1850b761b72018c031028a05d2197c0b902d2066a196d12f018a190a195ce7110d90ca609b820f042602b2092c685024a387a12fc25f026d0c1689d80f1060909363f7824d15fd0c865a6831b826e215413543058a3e12fc12992a68607002437041cd87ce486a0a2c031039a0e9c0a242eb8b620afa16fc2a10567295406f410f8742043a0b1c5b5225100b60168162853b3c7413e903081471be405186b905d6257a146c1c7012201ba113c7f90519043e52a839e8213000c30a8633021e04241cb4077800601dc149420d8e5a0f8a0ffc54706e6531455641a7842a2b8a02ccc19042a2f2a001c0ef089e016400181a701f207fc16f41a781de0164001814b8172113c03f8219077204da077c33b0029016602c80ad834e01aa02cc33b044e0834001833104060c0c18280ef01c608d400a805905f602a403f93eb043201ba02cc0030676005410183a303360ea409b809100fe4fac887814b00b202b4080810f05660a740eb43078d96534a181c331014d089e19d80030606089c963807e860b0c94074422781f2089c0354303800604dc18180e1056d0c0e1a0912f01c6083c07c82f7842602e216fc06b044e0ada106c33f05dd07fe22183c903fe179410690fb030e04042d042bfa0f214943db42a98f5e0912142d28301ce1032022c3310089023e250808e84fb1264047427b8b3a023a128c595011d091e24a808e843b124c04741f98922023a0f1c48f011d073e246808e832f122c0474191893a023a0c4c49b011d058624b808e82a716d410e40d98a6a036200dc41f0035015602a869e81830cfc28c40538182014a051c04f014500de01b81ce82871dec95d413982c203e208bc3310311004625680108063078c09c4011a82a045c3aa807f0eaa004401881170172050c00181f902a5050e3aa80110286045c0b8c0b902a7086409b41438b760244053814302fe066a0a1c0e9061a0f6c018800320460e94014411781f21b8c071403187a21f7c0a984a50c6e211c1f3811707e20dcc402920906de1adc1f99415095a00c40a1915d0eaa0644962817100661c14120867482e31ee4241869b02e21b520c8c0fb01c5054e08b845c8063045c4298031060e0a1470b4143822e16ec9dd4117822e1ec425681170b6e1ba407180f90fbe1bb48ae85b70d1a0aa43ef883b05be35f208bd415022d04ee0cb8304822f054c25687550322169c1818117095a054c0c88523027620443ef82f7009631844298675064104ee09d84ad0606214c0718755028603ac0aac675046a40da0a1c755095a0c0c42981530322169c20e813b018a371c70d82410f0504ee08b84ad0322054c18187550a4601bc3fb8109021e09443ef85ad095a06448ae82f7028605544bf85e90096201c12387490e860aa409d86a8848f18dc423941d07e6216208bc4ad02a60c0c8ae86370eaa1f7c413827d063620f43a4874305521f9440e8247065209240c886a904f60afc14f81050656121408b85750fee186c2d3432b920a1fda13dc27b226e037a194c7df06f6463413d857d01bd091e3ef827d06361d243a187e522ba0aa418185ad02a604ec354883d06b636448c682f7048e45da18dc7df04fa054c256830322ba18dc3aa88470f720fc41f3831b100e532495681910492074c9ca80e705d2169a18dc19122ba20743e1836d03a6028436881050d3647c213ec4ad0322054c1818853011e18dc3aa87df104e2014408831b108e1ee41f883e707e60fd4a64804b068e15148ae939103a64ab407180eb051e))) (q (q (ReplayFast.packedGroup 6 0x152400b803325de439c09984ff0096085c10580b08027031c350800304aa004c32d40c78006036c23380bf024208d43fc8811216604ac086835706460ed483280c7026a0e0480a4135817e038c09a830f0411031e8028f21018e259a06dc0bf024208d4071809b000604fc3fc881110ca04ac008810d0dee1b9c179801d29a6459c0fe80eb01b504fe09080bf015f08d400180af00290486350800302424e1c02b92cf018a0ca209cc24b1e090486373812101360cd2090c003083e0314630811d0226048416c85e509ea0abc019806b0fae211a098c0030235047e1ba8d0d067904563ed8350817f4c74379806b10a602fa06ec003143e174c98840cf813605c2049c09b0006092c3e2408785de0a92042c0a10b9e0aca035c09b0006005405c8115012601ac0438753010a0864432813700ae029c18983db2059024e00a809b0006047c03f813100ae05d40bd825b01ba0f1c0ed81810126094481983ad207a2044048941f14aa033a049c0030126173c253826c826304dc00a812981360c4203fc09b00fd047e04d807f10ca005404d80b90006086409b8057011619d411a83c3015d045604d80150296026c03f806b0ea6219404d80b9002a000c10c80e1026e25f433a8235079e02ba086c2990542010ca03410b838a1b3a061c51f0c26472c42484bf0c5e050431f83030185041e677884d1a45041613e81971e5d0096012909e81fb070c78240f98cea0072077d03102c240d2058c1b3016204ec0f181ad1e510376053830d01d1033e0018091019d02fe001852f05f101e603c82d280b3016484c40ad815a40940e28f1a815b070c0e38f1e8137080ca3e80ac80a31ebc0774039852a0a0c1804035852e00d402880bf09fe13dc04d80390956419406e828d25e64a9c9e080bb0ff21afc33e86c30651037601a865f01ba42d205fc03500a213fc27b828f013600e425585611d323b547fb8091052e0a0c83b901b017e46e49f1831500de09940d691771fb502fe83b80bf21ba03763a582ee817f1fe485988050002436a04dc003023101468519099032e423201ac091006a000c0868785051e0b5c29680bf206e0a0c07180f9020e0a5c028806f0136085a05fc0350f0a14b417788112169014683281c7214500d629484ed006a014205ac20f01fa084c187821a8137000c0e693ed017d01460868107000640dc7b98f5d211a4054856809b0d6231e201ac10b09da04140e8810d020e000c13a90ad206e3dcc7ae908d1fe2014404d869726120af401a88a9115a02d44448887099202cc037821301b9042e276810b0d9a01740838973021a000c81b8f731eba3f3c102809104ea3fc416b82bd15c609fc0d69064821704340838003206e3dcc7ae908d1f9e06fc80a410980060472082d0a3215a07e484641019ece3d8c7bc80011ef503be1f39350818f071c82740bda12a3cc410e9086815353243984077846a3f6a02cd08d03c63cda007c271002a14b400780c72291003e30a879d001e185463080031a3a08c48188313189d003e9da8d32800b427c22c903080070cec00a800300ee00146088219001d002e0ca8219043e2d62001c0bd00064dcc05e800306f20cc40778675017a000c9f1852d0152016400780050676179c308800b0202041411882e0820b003c002833b218e0bf41334101800614b405e82bf23aa11fc0828226801703bc05e800327c6002a077c003017a1a02054c0bd000618b418c80a880b30cec00a80bd00064f8c002805881a7417c791818920c502f62d9800280ef0cfc03b40b19fae3f640f18f0a8153003c00280bc8103205c1554077801e01dc19d82f080ef0cec03b8081015200540028be5066230640588627001e000c185842b033a21341d5845b11f614b49f193d921ea20544088e91106a2f6c39580f3130619d418440b1800600149d68c1a815300145af40818676005403b800301020d7c0028331000630645af8bd51836038492e840b109a189c10080a911860c945ed408187a2158400781a1000a0cc40cc8b5f17de03841d4816d040219d47e0407781de087c007c00300ee1734190800f000645240078081000620b408080b1064a094a058c003001e14d41084081897e000c317853505ea1e543c585f50202142203bc0032372003a012d09303c63cf2007c00300de17340078025000604c4037827300064eec040813f012201dc19f82850fee002c00e40258006003c1af802480ef16d40bf402580de003c00185cd01de0244001817f27c60092030c8130141003e03783db001e01bc04880610006173403b4097825205240eb4077800a0774095806902990186001806f0b9a003c0378091000600140ee812b0246067c03081b711e9003e007806e809f428c0c890ac801f06dc007401d9e6e428c10e908c801f0cc419f80030cea02442da862d0ac20c9412793d105b61f2c13980a105121fe4402800f2166426483280191e323c4c0008f4a803309f4851400f867e002e002833101de080410a8192800b000c31980050a7e08ba002c00f00160014001833b06623484307947d00322d2404885cd0d160f6c0b185ef025e315405881f5112e43d40db93d124b221246998d3b13e2336200cc00b043e03ba007c00328f6025c182400b800a0cfc5e580030c661854084854f24d601dc2e685b31022002c06f81050216) (ReplayFast.packedGroup 6 0x1fec89c4031807e02fc07180eb0061011e02b80bf0cea08d4395803f00260bbc0718003008e416c432801107b6409c04882a30542012c11b80850a1e1ddc4b1892f002a029c07484511bfd011e05f803f01c6011c075404b807e011e3a7806a807f005c05f912f083201bc02b82350cea0f649f6804b0063000c81b4017806204dc0588003090202dc00192c1080e015c0b38439078e02fc17780e3013602e4053804b01d218ac153872d01561f240658257002d00c601881370026000c1ed80910542095c01f807f0902015c05f80e3013602e40cd80b702f6012c10680e8807f01fc001801307b6024415082570902447405f82ef013602e40cd80b702f600a41a2838e806304dc011c01100d60f6400180570b76004c04882ff03fa005c15180e50b0612dc0f240178026000c04887c08027008c018825f006200fc009827705060a0401186c7017e0bbc04d8003008244bc20c8151065a119c8a1858b046a19d4033801680830104109820e8083026c05c4031807e01ac01180470062004c1418281017e0bbc04d86f700222954125819900823eea023c063007e011c035801304ee0a0401180bf013601b420e80e1065601bc11a8675007e004c1418023017e0bbc04d8011002f092c00b406d80460ada031c03f008e01ac00982830dde1b1c05f8003275244dc8a18063022603240fb871f0c760b0a023c01304ee0a040018467100a02a2020cf03043a023201fc01304c200fc02380bf01c603ac020801305060a0401180bf0006204443280ad0635011e0098277008e02c401fd371102200fc237801304c20a0c1408023017e038c04d8003015a4e1c05a403f804604da01cd3a900d5008e01c80f30072008c1e386f7007e2044405800308ce008c0ba801314aa09dc14180bf05de038c012903d020603ac023877900d900fe01183c702ea004c01c82830dee29540018269023a02fc02b8523046a03e201cc02302ea004c05f80030122046c37b8a5500ae148c04382350cea204400e402380261b1c04d8003004600e440888050ff21a2c0fe86ef0246019c0cf9143087644941f483eb0a9601c401f8229034901c600986c7007220440fe80672286000c14183ca80734cdc011c06b007244e4009803904c6008c04d881103fa053434540398046004c140805705061b1c8a18067007220440ee4039817e038c07582ef000601ec7db4023802201aa009c02300260a3c01c93af00fe011e05f8003083e031406886428073004c1478023017e00e4035841700060cb4048832880734e1c035402380464dc4009829700e2008c04486f7017e0bbc07180030072489c06e839f095603ac19987ff2086148c8298197209900e6009809100e2008c04480030072062c3f3807711d651ba01cc0710046004c04880bf01c6026c0018d0d008e07b41a7803907ce110419984e701f500e604d8013052e024403880230dce1bbc14780bf073604543f9811f00ee07bc0f0842100721a4c74380ae80ef02fc07180030666022c07d40718046004c04886e7052e1bbc05f82ef01c6026c001807100d620b400883210126092c0cc80eb1f8a11240fd8db5028901c69b88023802601f404886f7052e02fc00188110176008c897815111ae08d433a806f01d200d40c082fd209e406c17190d88047004c14b87f90176031c402881100fa024437386f70dde02fc071809b000621944168011064212ac125819900ee03ac0fd835304f21124011807080ef000c1bf8079044501c63fc8805102202fc2ad92f90f66082c71480768047026c00982970ff202ec0638091017e21940088199049620b419081e9102201f437386f70dde0fa41fc802304f2033c2ad8da5006201c47e040cf817e038c00181fb06aa03ac0ac837f03063eb2011c3f907d204b405f80e300061e3c262802303f603aa063c091017e026c1cf846f10ca1114008839b069e011a05dc20f0026024405f80e3013603ec17b825e81630444035407b813602e403d819a811b023440988171fb902367e288111f7d01c605f82ef00063f147d38f5110220b047df86f704f605f200bcfdf1e1a204c4088fc103923f6a009c013002e204c9b8404b817e038c053830f01d1010605f82ef000640f200bc013002a0f6c0674013802e0104001829900261a74373804b05a20f2a025c0bf0006156c0fd806a802f010403580410026012c9cb869d017e0bbc04d8011002e1c7c3428057046604dc0188199049641ac78188110215012e0208003002602fc071867501d607cc37b801106ba1b6405f82ef0006136c0128811026501060018299002602fc2338041224e496c37f93fd10ae02fc33a800303e6449c23387070dae038c40286f7102201c4025850f023a02340998217037a1bea038c003017e19d40f9912f01c6026c291865b023a128c0468133082a43c41a58549042e1d841b986e50275012e05f82ef01c6026c3b88961017248f405b40418006119c14c80130136015c1688243270e20443fc811d0226148c10384f300de04ac09381230b12042c09c401380060a6400180c700e2004a00bc0d1017e038c008806d01f5004e0018017253a031c009803381c201fa00bc6f7018e004c07086a1017e038c04d80030a46047408d80410176023407980ed0cb60b9c15b8467082a43c487987f907e62014373837303fe)) (q (ReplayFast.packedGroup 6 0x16c06b80b503763e1a05ac03b052e45dc80481b51f450296011900e8137403c13e8f1480bb008c001811b013605840188091006601741418f97038209fc831405d80620244019805d004600ec13f828320c6010c74b8e95036a29540438fcd01ae029204dc0310046024c048805d00660a0c0218a55010e035c04d8f93007609fc82f81b515d2010c01d8e8f1f9202962c091770e520214068409b838209fc82f4093804604c203ac09301aa008c00190110236035c52a809104fe026c89b80310066008c05480a700da01d40af409b84fe02440188033004644ec13080a700da1b9412440938046010c05882832021022e001903280f3057c02a8f9480db41840dc8f9480cb008c04d405b811602ea002c1a100b60014032806980fa063c0364065818a02dc1708231213d016e001805a800b0684001800500b721ec0718198800b06840018017016e063c0cc942d020e00541188004807f08041098192805f34340b9803b0886061c1f0402d9f923f1c0e78fcc802703cc7c981a31f91004681a8761215d002603f8008801b01a427780108013008c33a801300061ebc03b8009010e00bc006802d0112121c02f8065023500b62bf8087005a02840488053007d00b606d87f90b1202ca006c07700f21ebc0048087005e19d4009809f29a600b4037800d00a7099c07980b4801b44ec15d80be801319d402980e51022037c3fd8093102a0234025800301c219d400987af00ee498438f80a500124b2494483e707e603fc36f40098d4a024c0338815011a000c424800900b600343e840a580de002c079909d210e417c2b481b91f9245dc7c9400d8cee1c1c001800d22760fec137835b0aee43ec052818c81e70bb417040e58086050c07c40e18112036c96587f900850346300855d0206131c0a340bd8e3e490c37e40b585fa4252021c043021502c605e810501623cca059c00309560d7408d409b810a026a058c0bd03c64222045c805016901863b6876921a5010e03081610085018684b8197211501160b090ad099e3d6a021c10b03f2421a016c08b005a0244050402d81620144045807100fe19d407280b300c217b405380db01e61a743fc871f01c2473c37f8179030a011402182d1005a03dc33e4045811601c43fc80e102f201840e580db012e02c405385eb01a201149918108808b022c03887f901c205e403080db012e1614034807f0162014433a814f0836011207bc0f708990186048806082273e447c981cf1f2d0446409807080c3022c0ef806100e10436830905f032e4172085d0952112073c85040078422001a007c00f000d040e957800681f709ac00340c18182001a07cd1b7000d03ce127800681d7466c00340e9863a001a072d259000d038e165800681c3054c00340d981b2001a06ec2c9000d036e16d800681af4f8c00340d18442001a067c40d000d032e0b7800681930e1c00340c7822e001a062d3d9000d030e2a78006817f1a6400340bb8b52001a05cc317000d02de17a8006816b11c400340b3a30e001a058d36d000d02be9248006815b23d400340aba39a001a054c379000d029e8e980068137460400340978c5a001a049c64b000d02362df8006811716d400340898b66001a043c62f000d0216308800680ff2174003407d8c66001a03dc51f000d01e642a800680ef218400340718cbe001a036c65d000d01ae32a800680cf194400340638c9e001a02bc615000d0146309800680971734003403380662d22023d1b9000d010601c805f009500e60039149009603fc94189828067001c037861307de001c03785350006011c08e80c3000e097c03785350006011c08e80c9023603540b782f501e60104424803900660c6c5a6872d169a189c1678af5034e2dca023c04700de00fc254804b800e184ca1380ff06ed011e003806f0a6a184c023862f284e12fc07f850903ce2412023c06f055a001a020c25f15b22c9410a8aea807f001c8dc806e8073216c57f40338ea601bc064824c80634dcc003402f8562001a014c5c9000d008e2968006803f001c0048849003d006e9c58006802f472c0034013a6c2001a008c4e924f5001e05f80310066008c20b80070876059c00981e9018a44bc0088d4c8027010400b400781d2008c00380330062005c0d080bf05de038c04d8003044a02e401480b726fe261c4c588e1114a084c9c3820f03360cbc0628d4d068a10bc1d383df00360e243e487cd01ae450412b8c7907ae0dfa008c12511d9001e0188007059a008a003c03100060e4c01893a9002202fc07182c7002e06840198145013606641258013017e0bbc0718003012605947d3881510121ff47d98fb50d2a1abc07d80031f5a00c400b80072912082a003c003006203147a781f1057202547558f01129a254c0178885110202cc003946880670f440188241007e031403f83cd000643c405f90f3006600e40188013048201448f8403f806600c420d80bf00061a8c16b40338062000c064911707e643cc0194039864600e4018c0230062059c00b81a1007e0544194403f87ae008e01180148063008c00a8017013600c417b820e806303a405f80e3014e0c3c00180bf225e0552011c129002f04dc00b808b07b6000c0098091054202fc02380570cea08d400b803f013600c41be826300d6008c22480970e7600ac09e868b22ce) (q (ReplayFast.packedGroup 6 0x20540448069001e002400680030046001440a881700520224025808d0056001c00580110025003e0028815018900361eb8004800f00b40d181128007008c0028815102e00a4044804b01be000c08d80cb016e0314076823d09fe002403784870f5e00e40038245007e03349c3801a80170a4402f802080130014044804b05b900160028009102202da004c029011200d4002802901120102002c0290112012c046806f00122954002800b001a018c033800f002a0e8407a881b0cfe19cc3e38017035a01bc0d18f8e802f0db40214015835a034a006c023001a1fec00b400d802a0034002800b005202240048a55009601bc00e801901a606c41cf82e5003608c4798401d805202240048a55000a0e7c00a800d0016012c037857f0036000c02f9283055203d200dc1a919a605a4607401580fe02aa002c0290046001400f8014800b006c0048029013e19cc8ef808d24764774033881b0f8e022452a8d6d04821ebc002829e803700a400491dd0112027c3df8035000b00a40448009060e012c01191dd00ce1e7c04f867323be023491d881b0f8e499c02b806f007a459401b8443000a033200ac0290012021c04691df0aee012c6a184f90c02131c00a80290012008c8ee8089060e027c52a800303b2030414d87af003a048c1228f9900363e2c7cb8f6100e63e1a00ec0290096002401191dd013e02241838a5500de0a1c05c87af048a06e4832801ba012419c0518f64802b00a400491dd011200d2007c0290112002403180b2801700a4044800914aa012c0378fb91f46002c7e680fd0742017c0878fd325060e047e880231f921d740138fd500fe3362005c089009601bc25580fc801300f40148015004600743ff8811001200ec7ea8fb908ae0a547e48fa91fa61dbc3798283073e3e8c1c08cbe8013012c037803d01120094004800f001605ac041400f802a15fa004c01d1022008c061804b00de0224007816b002a30143ff8089001e2044061808d02d6302c0b680290c162fbc2a086d70b220e7c026801b0aae249c489828302b600240d88569011d006e097801a804b00542bf804b00de00f4012816b17f5009601e80891a010076011804b002a00a4019806f035a00b200ac023002a022400e8d0d00fa00ba00ec003002a012c01e8029011a00940198811051e007404080af1f1e015412c906a804b000c025806f007a00a404481b902263e2c4088453000a1bcc683401d9022037401840158052037c408802502b600f400e84550029010e001829a807b01dc99a403b9f923c140f18fc680733c147e681891f9100de1a48a550e2e3b8a019c03320bd00760118003003a40c201ac02300060b7a019d063039e4172018c0ff01d5008694187a2803b3c740f1902e8033000c0654007800e01640038031000e00740258007003a3cdc00c807b00dd00660e18020801b204400b4007801a01ec003400d80463cdc84c8019001a42b48ee8fcf009601bc0d88021902e4192006cf3703121b5c027909900d6003407d86d70096013a006c0631d3a3a640d0802101ce00347cc4031a15a3cdc123908c80433f3c0d58f368023017c01c4009a13a3cec0f190908003008c001800900e2036c00080b10236042405980a9012e01443fc88130b1202740954001802200840008f6e804300c40118071006a00cc13d80210012000440287f9102600dc1478feb0022017408040378062008c0388035006600840498109037a04ea01ac0090046000c0488093102608ea010c009000200c4011800304fa00840588ef706ba13fc05f80c901ae01c4023881301e608ec0194021806202440198197001200040088f6b006a06ec7b04011804601c407f80d900620244019806501ae03c403b8052801300040188023000602840218021006e05847b880ff09fe01c406c8011001201146904037804200c401180a1012200cc0548057010a071c0dd905f1f2600ae1e8815e8043008c02180a1000200c40018021208a3ddc86280ff09fe01c406c90c900121d7c024402180460284000803101163dbc07f807101b200aa000c02300e2008c06a80030002008408c402b801201840244021806e024401e828b006200cc01580a900da015c042805102ba057c1b3802104820daca4f40018002008c02180d500761b2c067403b804601d412b8001000600dc02180f501ae011c053829b001200ac0458031006e024401980d5004601dc1e8805300f244ec063821f02ad00060118037007612ac2b0828f005601d47f6800100e1012618f8d20800320143fc8813214e42a400090608077035401180ac806f0354049402b81aa008c001811b0056012401880910066008c0dd8f928057012406a8023000600dc077805b0076008c021805f024600ac04c8075212e1acc63c405b804601240188091006606bc7e44037806a00c40488033004600da024c031012200cc06a80230136029401a8037852e071c0864035807600c404880330046000c255809700b6035c377815d02be53148bb804903da4574074858903a602f43fc81f7006a00dc01f40a5813600ec0b08091006200cc05481af00ae02148bb8fcc8137058401880910066026c0dd8f96813700c40488033038e00c40488033013606ec7c7409b8046044203ac0d50062008c03a805d0136024401980a502c2065c809900d0956) (ReplayFast.packedGroup 0 0x8023000644ac04a80018002000e0028815009603ec00280290046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30590 : (runProg 6 (evenMask 217) (s30590,get4 s30590 0) p30590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h34 h62 h72 h80 h84 h98 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3087 124),Z7567,(R u1 Z3 1)⟩,⟨Z722,Z4220,Z722,Z722⟩,⟨(R u93 Z1497 93),Z5278,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6272,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3357,Z7723,(R u84 Z175 84)⟩,⟨(R u84 Z1024 84),Z4568,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1800,(R (R Z5570 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3618,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1196,Z4972,Z1196,Z1196⟩,⟨(R u103 Z2023 103),(R (R Z5741 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2719 113),Z6767,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,⟨Z1369,(R (R Z5113 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨Z2870,Z7166,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3104 124),Z7628,(R u65 Z28 65)⟩,⟨(R u16 Z790 16),Z4334,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1552 u126 126),Z5426,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),Z6376,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,(R (R Z7748 u34 34) u98 98),(R u65 Z227 65)⟩,⟨(R u84 Z1040 84),Z4676,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1842 u34 34),Z5603,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u113 Z2552 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z429,Z3707,Z429,Z429⟩,⟨(R u72 Z1230 72),Z5003,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2059 103),(R (R Z5812 u62 62) u126 126),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2782 u126 126),Z6824,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,⟨Z1411,Z5142,Z1411,Z1411⟩,⟨Z2255,Z6106,Z2255,Z2255⟩,⟨Z2889,Z7320,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3259,Z7658,(R u65 Z67 65)⟩,⟨(R u84 Z920 84),(R (R Z4415 u62 62) u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z5463,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z285 72),Z3527,Z7779,(R u72 Z285 72)⟩,⟨Z1111,(R (R Z4730 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u109 Z1905 109),(R (R Z5661 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),Z6596,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z3761,Z489,Z489⟩,⟨(R u72 Z1247 72),Z5042,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 Z2084 45),Z5946,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),Z6849,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z581,(R (R Z4116 u62 62) u126 126),Z581,Z581⟩,⟨(R u124 Z1446 124),Z5177,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2281,Z6146,Z2281,Z2281⟩,⟨(R u124 Z2986 124),Z7348,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3309 124),(R (R Z7690 u34 34) u98 98),(R u65 Z125 65)⟩,⟨(R u84 Z967 84),(R (R Z4507 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1654,Z5526,Z1654,Z1654⟩,⟨(R Z2487 u80 80),Z6462,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3575,Z7833,(R (R Z325 u8 8) u39 39)⟩,⟨Z1154,Z4920,Z1154,Z1154⟩,⟨(R Z1973 u98 98),Z5711,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6656,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z509,Z3826,Z509,Z509⟩,⟨Z1323,Z5072,Z1323,Z1323⟩,⟨Z2189,Z6000,Z2189,Z2189⟩,⟨Z2850,(R (R Z7043 u34 34) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z618,Z4172,Z618,Z618⟩,⟨(R u29 Z1475 29),Z5238,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2309 45),Z6210,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3032 124),Z7501,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3091 124),(R (R Z7578 u34 34) u98 98),(R u1 Z11 1)⟩,⟨(R Z771 u80 80),Z4236,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5294,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6284,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3382,(R (R Z7734 u34 34) u98 98),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1028 84),Z4587,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1818,(R (R Z5582 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R (R Z6534 u34 34) u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z389 72),Z3645,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1200,Z4979,Z1200,Z1200⟩,⟨(R u103 Z2027 103),Z5749,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2738,Z6771,Z2738,Z2738⟩⟩,⟨⟨Z551,Z3884,Z551,Z551⟩,⟨Z1381,Z5120,Z1381,Z1381⟩,⟨Z2238,(R (R Z6064 u34 34) u98 98),Z2238,Z2238⟩,⟨Z2874,Z7227,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 (R u93 Z3150 93) 109),Z7640,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5439,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z6386,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3488,(R (R Z7752 u34 34) u98 98),Z247⟩,⟨(R u29 Z1057 29),Z4691,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,(R (R Z5615 u62 62) u126 126),Z1853,Z1853⟩,⟨(R Z2574 u98 98),(R (R Z6564 u34 34) u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u65 Z446 65),Z3716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u72 Z1235 72),Z5008,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z5845 u62 62) u126 126),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨(R Z2786 u126 126),Z6832,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z569,Z4078,Z569,Z569⟩,⟨Z1419,Z5147,Z1419,Z1419⟩,⟨Z2269,Z6118,Z2269,Z2269⟩,⟨(R u49 Z2908 49),(R (R Z7333 u34 34) u98 98),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3264,Z7662,(R u1 Z90 1)⟩,⟨(R u84 Z924 84),Z4456,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1594 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2456,Z6432,Z2456,Z2456⟩⟩,⟨⟨(R u72 Z289 72),Z3534,Z7799,(R u72 Z289 72)⟩,⟨Z1119,Z4906,Z1119,Z1119⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6606,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z496,Z3767,Z496,Z496⟩,⟨(R u93 Z1281 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z5964,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),Z6863,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z585,Z4132,Z585,Z585⟩,⟨(R u84 Z1450 84),(R (R Z5185 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2285 124),Z6162,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z2999,(R (R Z7354 u34 34) u98 98),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R (R Z7694 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R u84 Z971 84),Z4531,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1658 u80 80),Z5532,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2494 49),Z6472,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3582,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1165,Z4927,Z1165,Z1165⟩,⟨(R u103 Z2004 103),Z5718,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z2665 124),Z6680,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z518,Z3843,Z518,Z518⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨Z2209,Z6014,Z2209,Z2209⟩,⟨Z2856,Z7121,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4184 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5249,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6242,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3038,(R (R Z7522 u34 34) u98 98),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3095 124),(R (R Z7590 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z776,(R (R Z4248 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1506 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6352,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z3405,(R (R Z7739 u34 34) u98 98),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u84 Z1032 84),(R (R Z4614 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨Z2522,(R (R Z6542 u34 34) u98 98),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z398 72),Z3652,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1210,Z4987,Z1210,Z1210⟩,⟨Z2041,(R (R Z5772 u62 62) u126 126),Z2041,Z2041⟩,⟨(R Z2760 u62 62),(R (R Z6796 u34 34) u98 98),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,⟨Z1394,Z5129,Z1394,Z1394⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z2878,(R (R Z7248 u34 34) u98 98),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3233,(R (R Z7644 u34 34) u98 98),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4374,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z5450,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6402,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z267,Z3495,(R (R Z7758 u34 34) u98 98),Z267⟩,⟨(R u93 Z1082 93),(R (R Z4702 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u98 98),(R (R Z5648 u62 62) u126 126),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2578 49),Z6572,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z465,Z3729,Z465,Z465⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5015,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u72 Z2069 72),Z5856,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2808 u39 39),(R (R Z6840 u34 34) u98 98),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z573,Z4083,Z573,Z573⟩,⟨(R (R Z1438 u20 20) u60 60),Z5156,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2273,(R (R Z6130 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u113 Z2934 113),Z7338,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3284,Z7671,(R u1 Z101 1)⟩,⟨Z928,Z4470,Z928,Z928⟩,⟨(R u16 Z1618 16),Z5498,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2473,Z6444,Z2473,Z2473⟩⟩,⟨⟨Z293,Z3545,Z7811,Z293⟩,⟨Z1140,Z4910,Z1140,Z1140⟩,⟨(R Z1945 u34 34),Z5693,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2616 113),Z6630,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,Z3797,Z500,Z500⟩,⟨(R u93 Z1293 93),Z5061,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5980,Z2133,Z2133⟩,⟨Z2835,Z6921,Z2835,Z2835⟩⟩,⟨⟨Z600,Z4146,Z600,Z600⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5216,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2290,Z6182,Z2290,Z2290⟩,⟨(R Z3020 u60 60),(R (R Z7358 u34 34) u98 98),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3333,Z7706,(R Z163 u8 8)⟩,⟨(R u84 Z1016 84),Z4538,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6494 u34 34) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3593,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1172,(R (R Z4935 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u103 Z2011 103),Z5724,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z2671 124),Z6698,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z531,Z3853,Z531,Z531⟩,⟨Z1355,Z5098,Z1355,Z1355⟩,⟨Z2214,Z6024,Z2214,Z2214⟩,⟨Z2861,(R (R Z7131 u34 34) u98 98),Z2861,Z2861⟩⟩,⟨⟨Z671,Z4198,Z671,Z671⟩,⟨(R u93 Z1489 93),Z5258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z6254 u34 34) u98 98),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3079 124),(R (R Z7526 u34 34) u98 98),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3099 124),Z7598,(R u65 Z24 65)⟩,⟨(R u16 Z783 16),Z4326,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1529 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),(R (R Z6364 u34 34) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z194,Z3452,(R (R Z7743 u34 34) u98 98),Z194⟩,⟨(R u84 Z1036 84),Z4652,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1836,Z5598,Z1836,Z1836⟩,⟨(R u49 Z2529 49),(R (R Z6550 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3674,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4997,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2051 u39 39),(R (R Z5788 u62 62) u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2773,Z6813,Z2773,Z2773⟩⟩,⟨⟨Z561,Z4062,Z561,Z561⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨Z2247,Z6086,Z2247,Z2247⟩,⟨Z2883,(R (R Z7252 u34 34) u98 98),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3242,(R (R Z7649 u34 34) u98 98),(R u65 Z62 65)⟩,⟨Z901,Z4402,Z901,Z901⟩,⟨(R u93 Z1580 93),Z5458,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R (R Z6412 u34 34) u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3501,(R (R Z7767 u34 34) u98 98),(R u72 Z276 72)⟩,⟨Z1095,(R (R Z4714 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1869,Z5656,Z1869,Z1869⟩,⟨(R u49 Z2588 49),Z6580,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z475,Z3739,Z475,Z475⟩,⟨(R u72 Z1243 72),Z5022,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2073,(R (R Z5868 u62 62) u126 126),Z2073,Z2073⟩,⟨Z2818,(R (R Z6845 u34 34) u98 98),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z577 16),Z4104,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1442,(R (R Z5163 u62 62) u126 126),Z1442,Z1442⟩,⟨Z2277,Z6138,Z2277,Z2277⟩,⟨(R Z2971 u62 62),(R (R Z7343 u34 34) u98 98),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3299,Z7678,(R u65 Z115 65)⟩,⟨(R Z957 u20 20),Z4476,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1626 16),(R (R Z5508 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2483 u80 80),(R (R Z6454 u34 34) u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z317,Z3555,Z7823,Z317⟩,⟨Z1145,Z4915,Z1145,Z1145⟩,⟨(R Z1950 u34 34),(R (R Z5703 u62 62) u126 126),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2649 u60 60),Z6640,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z504,Z3818,Z504,Z504⟩,⟨Z1309,Z5067,Z1309,Z1309⟩,⟨Z2178,Z5988,Z2178,Z2178⟩,⟨Z2844,(R (R Z6994 u34 34) u98 98),Z2844,Z2844⟩⟩,⟨⟨(R Z613 u80 80),Z4156,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1458 124),Z5230,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2304 45),(R (R Z6194 u34 34) u98 98),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3028 124),Z7370,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3351,Z7714,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z4548 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1786 u39 39),Z5547,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2509 113),Z6506,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3613,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1183,Z4962,Z1183,Z1183⟩,⟨(R u103 Z2016 103),(R (R Z5736 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2682 49),Z6748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z542,Z3861,Z542,Z542⟩,⟨Z1359,Z5106,Z1359,Z1359⟩,⟨Z2220,Z6046,Z2220,Z2220⟩,⟨Z2865,Z7149,Z2865,Z2865⟩⟩,⟨⟨(R Z718 u80 80),Z4207,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),Z5264,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6262,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3083 124),Z7548,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3088 124),(R (R Z7568 u34 34) u98 98),(R u1 Z4 1)⟩,⟨Z724,Z4231,Z724,Z724⟩,⟨(R u93 Z1498 93),Z5279,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6276,Z2329,Z2329⟩⟩,⟨⟨Z176,Z3359,Z7726,Z176⟩,⟨(R u84 Z1025 84),Z4570,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1808 103),Z5571,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3619,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1197,Z4974,Z1197,Z1197⟩,⟨(R u103 Z2024 103),Z5742,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2720 113),Z6768,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z547,Z3881,Z547,Z547⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨Z2235,Z6056,Z2235,Z2235⟩,⟨Z2871,Z7176,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3105,(R (R Z7633 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u16 Z793 16),Z4336,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1553,(R (R Z5429 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6378,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3462,(R (R Z7749 u34 34) u98 98),(R u65 Z232 65)⟩,⟨(R u84 Z1041 84),(R (R Z4686 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1849,Z5604,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1232 84),Z5005,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 (R u72 Z2060 72) 103),(R (R Z5816 u62 62) u126 126),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2783,(R (R Z6829 u34 34) u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z566 16),Z4071,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨Z2257,Z6108,Z2257,Z2257⟩,⟨Z2891,(R (R Z7322 u34 34) u98 98),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,Z7659,(R u65 Z69 65)⟩,⟨(R u84 Z921 84),Z4422,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),Z5464,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2453 16),Z6422,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u72 Z286 72),Z3528,Z7780,(R u72 Z286 72)⟩,⟨Z1114,(R (R Z4731 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z5667,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),Z6600,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z3762,Z491,Z491⟩,⟨Z1254,Z5043,Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z5954,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2827 103),Z6850,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z582 16),Z4122,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1447 84),Z5179,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u124 Z2282 124),Z6154,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z2987 124),Z7349,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3310,(R (R Z7691 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u84 Z968 84),(R (R Z4508 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1655 u80 80),Z5527,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6464,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3577,Z7845,(R u72 Z328 72)⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨Z1974,Z5713,Z1974,Z1974⟩,⟨(R (R Z2654 u20 20) u60 60),Z6658,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z510,Z3827,Z510,Z510⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨Z2197,Z6004,Z2197,Z2197⟩,⟨Z2852,Z7099,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4176,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),Z5243,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6218,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3033 124),(R (R Z7502 u34 34) u98 98),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3092 124),Z7581,(R u1 Z12 1)⟩,⟨(R Z772 u80 80),Z4240,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3384,(R (R Z7735 u34 34) u98 98),(R u72 Z180 72)⟩,⟨(R u84 Z1029 84),Z4588,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1823,(R (R Z5586 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R (R Z6536 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z391 72),Z3647,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1201,Z4980,Z1201,Z1201⟩,⟨(R u103 Z2028 103),(R (R Z5752 u62 62) u126 126),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2750,Z6772,Z2750,Z2750⟩⟩,⟨⟨Z554,Z3885,Z554,Z554⟩,⟨Z1382,Z5122,Z1382,Z1382⟩,⟨Z2239,Z6066,Z2239,Z2239⟩,⟨Z2875,(R (R Z7228 u34 34) u98 98),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u93 Z3151 93) 109),Z7641,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4362 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6388,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z255,Z3489,(R (R Z7753 u34 34) u98 98),Z255⟩,⟨(R u93 Z1070 93),Z4694,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R (R Z5623 u62 62) u126 126),Z1854,Z1854⟩,⟨Z2575,(R (R Z6566 u34 34) u98 98),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3718,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1236,(R (R Z5010 u62 62) u126 126),Z1236,Z1236⟩,⟨(R u103 Z2064 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2787,Z6834,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z570 16),Z4079,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1425,Z5151,Z1425,Z1425⟩,⟨Z2270,Z6120,Z2270,Z2270⟩,⟨(R u113 Z2921 113),Z7334,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3272,Z7663,(R u1 Z91 1)⟩,⟨(R u84 Z925 84),(R (R Z4462 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1595 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2467,Z6434,Z2467,Z2467⟩⟩,⟨⟨Z290,Z3536,Z7803,Z290⟩,⟨Z1134,Z4907,Z1134,Z1134⟩,⟨Z1928,(R (R Z5678 u62 62) u126 126),Z1928,Z1928⟩,⟨(R u113 Z2613 113),Z6608,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z497,Z3793,Z497,Z497⟩,⟨(R u93 Z1286 93),Z5053,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5968,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6875,Z2831,Z2831⟩⟩,⟨⟨Z593,Z4134,Z593,Z593⟩,⟨Z1451,(R (R Z5188 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2286,Z6164,Z2286,Z2286⟩,⟨Z3012,(R (R Z7355 u34 34) u98 98),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,(R (R Z7696 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z979,Z4532,Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),Z6476,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3585,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨(R u103 Z2008 103),Z5719,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u84 Z2667 84),Z6685,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z519,Z3847,Z519,Z519⟩,⟨Z1350,Z5095,Z1350,Z1350⟩,⟨Z2210,Z6016,Z2210,Z2210⟩,⟨Z2858,(R (R Z7128 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4187,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5253,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z7523 u34 34) u98 98),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3096 124),(R (R Z7591 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R u16 Z778 16),Z4252,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1508 29),Z5302,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6356,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3422,(R (R Z7740 u34 34) u98 98),(R u72 Z185 72)⟩,⟨(R u84 Z1033 84),(R (R Z4615 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨(R u49 Z2523 49),(R (R Z6544 u34 34) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3656,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1216,(R (R Z4989 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2042,(R (R Z5777 u62 62) u126 126),Z2042,Z2042⟩,⟨Z2763,Z6801,Z2763,Z2763⟩⟩,⟨⟨Z558,Z4052,Z558,Z558⟩,⟨Z1402,Z5131,Z1402,Z1402⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z2880,(R (R Z7249 u34 34) u98 98),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3234,(R (R Z7645 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4378,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6404,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3496,(R (R Z7761 u34 34) u98 98),(R Z268 u8 8)⟩,⟨(R u93 Z1083 93),(R (R Z4703 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u98 98),(R (R Z5652 u62 62) u126 126),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2579 49),Z6574,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,⟨(R u84 Z1240 84),Z5016,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2070,(R (R Z5858 u62 62) u126 126),Z2070,Z2070⟩,⟨(R Z2810 u39 39),(R (R Z6841 u34 34) u98 98),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z574,Z4088,Z574,Z574⟩,⟨(R (R Z1439 u20 20) u60 60),Z5158,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2274 124),(R (R Z6132 u34 34) u98 98),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2942,Z7340,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3295 124),Z7672,(R u1 Z102 1)⟩,⟨Z929,Z4471,Z929,Z929⟩,⟨(R u16 Z1623 16),(R (R Z5501 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2475,Z6449,Z2475,Z2475⟩⟩,⟨⟨Z298,Z3546,Z7818,Z298⟩,⟨Z1142,Z4911,Z1142,Z1142⟩,⟨(R Z1946 u34 34),Z5694,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2617 113),Z6632,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,Z3799,Z501,Z501⟩,⟨(R u93 Z1299 93),Z5062,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5982,Z2136,Z2136⟩,⟨Z2840,(R (R Z6972 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z606,Z4147,Z606,Z606⟩,⟨(R u124 Z1455 124),Z5217,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3021 u60 60),(R (R Z7360 u34 34) u98 98),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3335,Z7707,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1017 84),Z4540,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6496 u34 34) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3594,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1175,Z4952,Z1175,Z1175⟩,⟨(R u103 Z2012 103),Z5732,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6700,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z536,Z3854,Z536,Z536⟩,⟨Z1356,(R (R Z5100 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2215,Z6026,Z2215,Z2215⟩,⟨Z2862,(R (R Z7132 u34 34) u98 98),Z2862,Z2862⟩⟩,⟨⟨(R u16 Z682 16),Z4200,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R (R Z6256 u34 34) u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3080 124),(R (R Z7530 u34 34) u98 98),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3100 124),Z7613,(R u65 Z25 65)⟩,⟨(R u16 Z784 16),Z4328,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R (R Z5312 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6366,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3454,(R (R Z7745 u34 34) u98 98),(R u1 Z195 1)⟩,⟨(R u84 Z1037 84),Z4656,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨(R u49 Z2531 49),(R (R Z6551 u34 34) u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3677,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4998,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5800 u62 62) u126 126),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2776,Z6818,Z2776,Z2776⟩⟩,⟨⟨Z562,Z4064,Z562,Z562⟩,⟨Z1408,Z5138,Z1408,Z1408⟩,⟨Z2249,Z6090,Z2249,Z2249⟩,⟨Z2884,Z7273,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3245,(R (R Z7650 u34 34) u98 98),(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z4404,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1581 93),Z5459,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6414,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3503,Z7769,(R u72 Z277 72)⟩,⟨Z1102,(R (R Z4715 u62 62) u126 126),Z1102,Z1102⟩,⟨(R Z1870 u98 98),Z5657,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2589 49),Z6586,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,⟨(R u84 (R u72 Z1244 72) 84),(R (R Z5027 u62 62) u126 126),(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u72 Z2074 72),(R (R Z5871 u62 62) u126 126),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u103 Z2819 103),(R (R Z6846 u34 34) u98 98),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z578 16),Z4108,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u124 Z1443 124),Z5164,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2278 124),Z6140,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z2975 124),Z7344,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3300,Z7681,(R u65 Z116 65)⟩,⟨(R Z958 u20 20),Z4492,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1628,(R (R Z5519 u62 62) u126 126),Z1628,Z1628⟩,⟨(R Z2484 u80 80),(R (R Z6456 u34 34) u98 98),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3564,Z7824,(R Z321 u8 8)⟩,⟨Z1146,Z4916,Z1146,Z1146⟩,⟨Z1966,(R (R Z5707 u62 62) u126 126),Z1966,Z1966⟩,⟨(R (R Z2650 u20 20) u60 60),Z6644,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z506,Z3821,Z506,Z506⟩,⟨Z1316,Z5068,Z1316,Z1316⟩,⟨(R Z2183 u98 98),(R (R Z5990 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2845,(R (R Z6995 u34 34) u98 98),Z2845,Z2845⟩⟩,⟨⟨(R Z614 u80 80),Z4167,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5233 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2305 45),(R (R Z6196 u34 34) u98 98),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3029 124),Z7378,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3352,Z7717,(R u72 Z172 72)⟩,⟨(R u84 Z1021 84),Z4551,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1788 u39 39),(R (R Z5549 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2510 113),Z6508,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3614,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1190,(R (R Z4964 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z5737,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2708 113),Z6753,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z543,Z3866,Z543,Z543⟩,⟨Z1360,Z5108,Z1360,Z1360⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨Z2867,Z7150,Z2867,Z2867⟩⟩,⟨⟨(R Z719 u80 80),Z4210,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),Z6264,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3084 124),Z7549,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3089 124),Z7573,(R u1 Z5 1)⟩,⟨(R u16 Z729 16),Z4232,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6278,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3373,Z7728,(R u84 Z177 84)⟩,⟨(R u84 Z1026 84),(R (R Z4583 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 Z1809 103),(R (R Z5575 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2515 113),Z6528,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3620,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1198,(R (R Z4977 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u103 Z2025 103),(R (R Z5745 u62 62) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2731,(R (R Z6769 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨Z548,Z3882,Z548,Z548⟩,⟨Z1375,Z5115,Z1375,Z1375⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨Z2872,Z7181,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3121 29) 45),Z7636,(R u65 Z30 65)⟩,⟨(R u16 Z796 16),Z4352,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3465,(R (R Z7750 u34 34) u98 98),(R u65 Z233 65)⟩,⟨Z1042,(R (R Z4687 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1850,(R (R Z5606 u62 62) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3710,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5006,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u103 Z2061 103),Z5838,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2784 u126 126),Z6830,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z567,Z4074,Z567,Z567⟩,⟨Z1414,Z5144,Z1414,Z1414⟩,⟨Z2260,Z6114,Z2260,Z2260⟩,⟨Z2892,Z7323,Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z88,Z3261,Z7660,Z88⟩,⟨(R u84 Z922 84),Z4426,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),Z5469,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2454 16),Z6424,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u72 Z287 72),Z3531,Z7797,(R u72 Z287 72)⟩,⟨Z1116,(R (R Z4732 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5668,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2604 113),Z6602,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z3763,Z492,Z492⟩,⟨(R u29 Z1255 29),(R (R Z5045 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5956,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6856,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z583 16),Z4123,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5181 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2283,Z6156,Z2283,Z2283⟩,⟨(R u124 Z2988 124),Z7352,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3314 u126 126),(R (R Z7692 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R u84 Z969 84),Z4516,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1656 u80 80),Z5528,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),Z6468,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3578,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1158,Z4923,Z1158,Z1158⟩,⟨(R Z1975 u98 98),(R (R Z5715 u62 62) u126 126),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u84 Z2661 84),Z6660,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z511,Z3829,Z511,Z511⟩,⟨Z1328,Z5089,Z1328,Z1328⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨Z2853,(R (R Z7118 u34 34) u98 98),Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4182 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),Z6224,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3034 124),(R (R Z7512 u34 34) u98 98),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3093 124),(R (R Z7588 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),(R (R Z4246 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z5298,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6292,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3385,(R (R Z7736 u34 34) u98 98),(R u84 Z181 84)⟩,⟨(R u84 Z1030 84),Z4595,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1824,Z5587,Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z6538 u34 34) u98 98),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3649,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1203,Z4981,Z1203,Z1203⟩,⟨(R u103 Z2029 103),Z5757,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2756 u62 62),Z6774,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z555,Z3886,Z555,Z555⟩,⟨Z1383,(R (R Z5125 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2240,Z6068,Z2240,Z2240⟩,⟨Z2876,Z7231,Z2876,Z2876⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7642,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4363 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),Z5443,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6392,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z257,Z3491,(R (R Z7754 u34 34) u98 98),Z257⟩,⟨(R u93 Z1076 93),Z4696,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,(R (R Z5641 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z6568 u34 34) u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z455,Z3719,Z455,Z455⟩,⟨(R u72 Z1237 72),Z5011,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R Z5852 u62 62) u126 126),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2796,Z6835,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z571 16),Z4080,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5153,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2271 124),Z6126,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u113 Z2927 113),Z7336,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3273,Z7666,(R u1 Z92 1)⟩,⟨Z926,(R (R Z4463 u62 62) u126 126),Z926,Z926⟩,⟨Z1604,Z5494,Z1604,Z1604⟩,⟨Z2469,Z6436,Z2469,Z2469⟩⟩,⟨⟨Z291,Z3538,Z7804,Z291⟩,⟨Z1136,Z4908,Z1136,Z1136⟩,⟨Z1934,Z5688,Z1934,Z1934⟩,⟨(R u113 Z2614 113),Z6614,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z3794,Z498,Z498⟩,⟨(R u93 Z1287 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z6877,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z594,Z4136,Z594,Z594⟩,⟨(R u124 Z1452 124),Z5189,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2287 124),Z6170,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3017,(R (R Z7356 u34 34) u98 98),Z3017,Z3017⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z7698,Z141⟩,⟨Z980,Z4534,Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z6484,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3589,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1169,Z4932,Z1169,Z1169⟩,⟨(R u103 Z2009 103),Z5721,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2668 124),Z6687,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z522,Z3849,Z522,Z522⟩,⟨Z1353,Z5096,Z1353,Z1353⟩,⟨Z2211,Z6018,Z2211,Z2211⟩,⟨Z2859,(R (R Z7129 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4188,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5254,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6248,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,(R (R Z7524 u34 34) u98 98),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3097 124),(R (R Z7592 u34 34) u98 98),(R u65 Z22 65)⟩,⟨(R u16 Z780 16),Z4314,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6360,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3427,(R (R Z7741 u34 34) u98 98),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1034 84),(R (R Z4616 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1828,Z5594,Z1828,Z1828⟩,⟨(R u49 Z2524 49),(R (R Z6546 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3671,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1222 u8 8) u20 20),Z4991,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2044,(R (R Z5781 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2770,(R (R Z6808 u34 34) u98 98),Z2770,Z2770⟩⟩,⟨⟨Z559,Z4054,Z559,Z559⟩,⟨Z1403,Z5133,Z1403,Z1403⟩,⟨Z2244,Z6082,Z2244,Z2244⟩,⟨Z2881,(R (R Z7250 u34 34) u98 98),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3235,(R (R Z7646 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4380,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5454,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6408,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3498,(R (R Z7762 u34 34) u98 98),(R Z270 u8 8)⟩,⟨(R u93 Z1088 93),(R (R Z4704 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1867 u98 98),Z5653,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2586 49),Z6576,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z471,Z3735,Z471,Z471⟩,⟨(R u72 Z1241 72),Z5017,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u72 Z2071 72),(R (R Z5862 u62 62) u126 126),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2815,(R (R Z6842 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z575,Z4099,Z575,Z575⟩,⟨Z1440,Z5159,Z1440,Z1440⟩,⟨Z2275,Z6134,Z2275,Z2275⟩,⟨Z2946,Z7341,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3296 124),Z7673,(R u1 Z103 1)⟩,⟨Z934,Z4472,Z934,Z934⟩,⟨Z1624,(R (R Z5504 u62 62) u126 126),Z1624,Z1624⟩,⟨Z2478,Z6451,Z2478,Z2478⟩⟩,⟨⟨Z300,Z3547,Z7819,Z300⟩,⟨Z1143,Z4912,Z1143,Z1143⟩,⟨(R Z1947 u34 34),(R (R Z5696 u62 62) u126 126),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2626,Z6636,Z2626,Z2626⟩⟩,⟨⟨Z502,Z3800,Z502,Z502⟩,⟨Z1304,Z5063,Z1304,Z1304⟩,⟨(R Z2157 u34 34),Z5984,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2841,(R (R Z6982 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨Z607,Z4148,Z607,Z607⟩,⟨(R u84 Z1456 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2299 45),Z6188,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3023 u60 60),(R (R Z7361 u34 34) u98 98),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3337,Z7708,(R Z165 u20 20)⟩,⟨(R u84 Z1018 84),(R (R Z4546 u62 62) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5540 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6498,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3595,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1180,Z4955,Z1180,Z1180⟩,⟨(R u103 Z2013 103),Z5733,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u84 Z2673 84),Z6704,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z539,Z3855,Z539,Z539⟩,⟨Z1357,Z5101,Z1357,Z1357⟩,⟨Z2217,Z6030,Z2217,Z2217⟩,⟨Z2863,(R (R Z7136 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨Z696,Z4203,Z696,Z696⟩,⟨(R u93 Z1491 93),Z5262,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6258,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3081 124),Z7537,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3102 124),Z7617,(R u65 Z26 65)⟩,⟨(R u16 Z787 16),Z4330,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1532 93),Z5421,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u126 126),Z6368,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3455,(R (R Z7746 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R u84 Z1038 84),(R (R Z4667 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1838,Z5601,Z1838,Z1838⟩,⟨(R u113 Z2549 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3679,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R u84 Z1228 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2057 103),(R (R Z5805 u62 62) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2779,(R (R Z6819 u34 34) u98 98),Z2779,Z2779⟩⟩,⟨⟨Z563,Z4066,Z563,Z563⟩,⟨Z1409,Z5139,Z1409,Z1409⟩,⟨Z2251,Z6094,Z2251,Z2251⟩,⟨Z2886,Z7313,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,(R (R Z7651 u34 34) u98 98),(R u65 Z64 65)⟩,⟨(R Z906 u20 20),Z4406,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),Z5460,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6416,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z281,Z3505,Z7770,Z281⟩,⟨Z1107,(R (R Z4716 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z486,Z3758,Z486,Z486⟩,⟨(R u84 Z1245 84),Z5038,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u72 Z2075 72),Z5907,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u103 Z2821 103),(R (R Z6847 u34 34) u98 98),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z579,(R (R Z4114 u62 62) u126 126),Z579,Z579⟩,⟨(R u84 Z1444 84),Z5172,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2279,Z6142,Z2279,Z2279⟩,⟨(R u124 Z2976 124),Z7345,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3307 124),(R (R Z7688 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4500,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1650,Z5521,Z1650,Z1650⟩,⟨(R Z2485 u80 80),Z6458,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3572,Z7826,(R (R Z322 u8 8) u39 39)⟩,⟨Z1147,Z4917,Z1147,Z1147⟩,⟨(R Z1971 u98 98),Z5708,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2651 u20 20),Z6648,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z507,Z3823,Z507,Z507⟩,⟨Z1321,Z5069,Z1321,Z1321⟩,⟨(R Z2184 u98 98),(R (R Z5992 u34 34) u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2846,(R (R Z6996 u34 34) u98 98),Z2846,Z2846⟩⟩,⟨⟨(R Z616 u80 80),Z4168,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z5235,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6200,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3030 124),Z7382,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z3353,Z7718,(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 Z1022 84),Z4552,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1789,(R (R Z5557 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6515,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3615,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,Z4967,Z1193,Z1193⟩,⟨(R u103 Z2021 103),Z5738,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2713 113),Z6757,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z544,Z3868,Z544,Z544⟩,⟨Z1362,Z5109,Z1362,Z1362⟩,⟨Z2224,Z6050,Z2224,Z2224⟩,⟨Z2868,Z7152,Z2868,Z2868⟩⟩,⟨⟨(R Z720 u80 80),Z4212,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),Z5267,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),Z6268,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3085 124),Z7550,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3090 124),Z7576,(R u1 Z8 1)⟩,⟨Z750,Z4234,Z750,Z750⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3375,(R (R Z7733 u34 34) u98 98),(R u72 Z178 72)⟩,⟨(R u84 Z1027 84),(R (R Z4584 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1815,(R (R Z5579 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2516 113),Z6530,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3642,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1199,Z4978,Z1199,Z1199⟩,⟨(R u103 Z2026 103),(R (R Z5748 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2734,Z6770,Z2734,Z2734⟩⟩,⟨⟨Z550,Z3883,Z550,Z550⟩,⟨Z1380,Z5116,Z1380,Z1380⟩,⟨Z2237,(R (R Z6062 u34 34) u98 98),Z2237,Z2237⟩,⟨Z2873,(R (R Z7217 u34 34) u98 98),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 (R u93 Z3147 93) 109),Z7638,(R u65 Z31 65)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4354,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z6384,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z244,Z3471,(R (R Z7751 u34 34) u98 98),Z244⟩,⟨(R u29 Z1044 29),(R (R Z4688 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,Z5607,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3712,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1234 84),Z5007,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2062 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2785 u126 126),Z6831,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z568,Z4075,Z568,Z568⟩,⟨Z1416,(R (R Z5146 u62 62) u126 126),Z1416,Z1416⟩,⟨(R Z2267 u60 60),Z6116,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u49 Z2895 49),Z7332,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3263,Z7661,(R u1 Z89 1)⟩,⟨(R u84 Z923 84),Z4428,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2455 16),Z6426,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u72 Z288 72),Z3533,Z7798,(R u72 Z288 72)⟩,⟨Z1117,Z4904,Z1117,Z1117⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5670 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),Z6604,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,Z3764,Z495,Z495⟩,⟨Z1278,(R (R Z5049 u62 62) u126 126),Z1278,Z1278⟩,⟨(R u109 Z2115 109),Z5960,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),Z6857,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z584 16),Z4124,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u124 Z1449 124),Z5182,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2284 124),Z6158,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z2997 u126 126),(R (R Z7353 u34 34) u98 98),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R (R Z7693 u34 34) u98 98),(R u65 Z128 65)⟩,⟨(R u84 Z970 84),Z4528,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1657 u80 80),(R (R Z5530 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2492 49),Z6470,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3581,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1160,Z4926,Z1160,Z1160⟩,⟨(R Z1976 u98 98),Z5716,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6668,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1341,Z5090,Z1341,Z1341⟩,⟨Z2199,Z6012,Z2199,Z2199⟩,⟨Z2855,Z7120,Z2855,Z2855⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4183 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1484 93),Z5247,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3035 124),Z7515,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3094 124),(R (R Z7589 u34 34) u98 98),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R (R Z4247 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5299,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6350,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3388,(R (R Z7738 u34 34) u98 98),Z182⟩,⟨(R u84 Z1031 84),Z4608,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R (R Z6540 u34 34) u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z395 72),Z3651,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1205,Z4986,Z1205,Z1205⟩,⟨Z2030,(R (R Z5759 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2757,Z6775,Z2757,Z2757⟩⟩,⟨⟨Z556,Z4050,Z556,Z556⟩,⟨Z1386,Z5127,Z1386,Z1386⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨Z2877,(R (R Z7238 u34 34) u98 98),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3216,(R (R Z7643 u34 34) u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4364 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),Z5449,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6396,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z266,Z3493,(R (R Z7755 u34 34) u98 98),Z266⟩,⟨(R u93 Z1077 93),(R (R Z4701 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (R Z5645 u62 62) u126 126),Z1864,Z1864⟩,⟨(R u49 Z2577 49),Z6570,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨(R u84 Z1238 84),Z5014,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 (R u72 Z2066 72) 103),(R (R Z5855 u62 62) u126 126),(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2802,(R (R Z6839 u34 34) u98 98),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z572 16),Z4082,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5155 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2272,Z6128,Z2272,Z2272⟩,⟨(R u113 Z2933 113),Z7337,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3274,Z7668,(R u1 Z100 1)⟩,⟨Z927,(R (R Z4464 u62 62) u126 126),Z927,Z927⟩,⟨Z1606,(R (R Z5497 u62 62) u126 126),Z1606,Z1606⟩,⟨Z2472,Z6440,Z2472,Z2472⟩⟩,⟨⟨Z292,Z3540,Z7808,Z292⟩,⟨Z1137,Z4909,Z1137,Z1137⟩,⟨Z1940,(R (R Z5691 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u113 Z2615 113),Z6616,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z3795,Z499,Z499⟩,⟨(R u93 Z1292 93),Z5058,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5976,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),Z6920,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z595,Z4144,Z595,Z595⟩,⟨(R u84 Z1453 84),(R (R Z5192 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u124 Z2288 124),Z6180,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3018,(R (R Z7357 u34 34) u98 98),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3328,Z7705,(R (R Z162 u8 8) u20 20)⟩,⟨Z988,Z4536,Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),Z6488,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3591,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1170,Z4933,Z1170,Z1170⟩,⟨(R u103 Z2010 103),(R (R Z5723 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6696,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z524,Z3850,Z524,Z524⟩,⟨Z1354,Z5097,Z1354,Z1354⟩,⟨Z2212,Z6020,Z2212,Z2212⟩,⟨Z2860,(R (R Z7130 u34 34) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4196,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6252,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R (R Z7525 u34 34) u98 98),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3098 124),(R (R Z7596 u34 34) u98 98),(R u65 Z23 65)⟩,⟨(R u16 Z781 16),Z4316,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),Z5306,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3451,(R (R Z7742 u34 34) u98 98),(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),Z4619,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1835,Z5597,Z1835,Z1835⟩,⟨(R u49 Z2526 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z402 72),Z3672,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4992,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2047,(R (R Z5784 u62 62) u126 126),Z2047,Z2047⟩,⟨Z2772,Z6809,Z2772,Z2772⟩⟩,⟨⟨Z560,Z4056,Z560,Z560⟩,⟨Z1406,(R (R Z5136 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2246,Z6084,Z2246,Z2246⟩,⟨Z2882,(R (R Z7251 u34 34) u98 98),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3237,(R (R Z7647 u34 34) u98 98),(R u1 Z43 1)⟩,⟨Z883,Z4388,Z883,Z883⟩,⟨(R u29 Z1569 29),Z5457,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),(R (R Z6410 u34 34) u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z275 72),Z3500,(R (R Z7765 u34 34) u98 98),(R u72 Z275 72)⟩,⟨Z1091,Z4708,Z1091,Z1091⟩,⟨(R Z1868 u98 98),Z5654,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z472,Z3737,Z472,Z472⟩,⟨Z1242,(R (R Z5019 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u72 Z2072 72),(R (R Z5864 u62 62) u126 126),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u103 Z2816 103),(R (R Z6843 u34 34) u98 98),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4102,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1441 84),Z5161,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 Z2276 124),Z6136,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2970 u60 60),Z7342,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3297 124),Z7674,(R u1 Z104 1)⟩,⟨Z936,Z4475,Z936,Z936⟩,⟨(R u16 Z1625 16),Z5505,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2482,Z6452,Z2482,Z2482⟩⟩,⟨⟨Z314,Z3550,Z7822,Z314⟩,⟨Z1144,Z4914,Z1144,Z1144⟩,⟨Z1948,(R (R Z5700 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2628,Z6638,Z2628,Z2628⟩⟩,⟨⟨Z503,Z3813,Z503,Z503⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨(R Z2158 u34 34),Z5986,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2843,(R (R Z6992 u34 34) u98 98),Z2843,Z2843⟩⟩,⟨⟨(R Z612 u80 80),Z4151,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5229,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2303 45),Z6192,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3026 124),Z7363,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3339,Z7713,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1019 84),(R (R Z4547 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1765,Z5541,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6500,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3596,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1181,Z4961,Z1181,Z1181⟩,⟨(R u103 Z2015 103),Z5734,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z6738 u34 34) u98 98),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z541,Z3857,Z541,Z541⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨Z2219,Z6038,Z2219,Z2219⟩,⟨Z2864,Z7145,Z2864,Z2864⟩⟩,⟨⟨Z715,Z4206,Z715,Z715⟩,⟨(R u93 Z1492 93),Z5263,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6260,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3082 124),Z7547,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3103 124),Z7626,(R u65 Z27 65)⟩,⟨(R u16 Z789 16),Z4332,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1534 93),Z5424,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6374,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z226 65),Z3456,(R (R Z7747 u34 34) u98 98),(R u65 Z226 65)⟩,⟨(R u84 Z1039 84),(R (R Z4668 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1840 u34 34),Z5602,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2550 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3691,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1229,Z5002,Z1229,Z1229⟩,⟨(R u103 Z2058 103),(R (R Z5809 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2781 u126 126),Z6822,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z564,Z4068,Z564,Z564⟩,⟨Z1410,Z5141,Z1410,Z1410⟩,⟨Z2253,Z6096,Z2253,Z2253⟩,⟨Z2887,Z7318,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3258,Z7653,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R (R Z4414 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6418,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3506,Z7776,(R u72 Z284 72)⟩,⟨Z1108,Z4720,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5659,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z488,Z3759,Z488,Z488⟩,⟨(R u84 (R u72 Z1246 72) 84),(R (R Z5040 u62 62) u126 126),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨(R u72 Z2076 72),Z5938,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2822,Z6848,Z2822,Z2822⟩⟩,⟨⟨Z580,(R (R Z4115 u62 62) u126 126),Z580,Z580⟩,⟨Z1445,(R (R Z5176 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u124 Z2280 124),Z6144,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2982,Z7346,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3308 124),(R (R Z7689 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R Z960 u20 20),(R (R Z4506 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1653 u80 80),Z5525,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2486 u80 80),Z6460,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3574,Z7828,(R (R Z323 u8 8) u39 39)⟩,⟨Z1148,(R (R Z4919 u62 62) u126 126),Z1148,Z1148⟩,⟨(R Z1972 u98 98),Z5710,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6650,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z508,Z3825,Z508,Z508⟩,⟨Z1322,(R (R Z5071 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2185,Z5996,Z2185,Z2185⟩,⟨Z2847,Z7016,Z2847,Z2847⟩⟩,⟨⟨(R Z617 u80 80),Z4170,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),Z5236,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),Z6208,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3031 124),Z7391,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3355,Z7719,(R u72 Z174 72)⟩,⟨(R u84 Z1023 84),Z4564,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1796 103),Z5566,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2512 113),Z6518,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3617,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1195,Z4968,Z1195,Z1195⟩,⟨(R u103 Z2022 103),Z5739,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2714 113),Z6766,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z545,Z3875,Z545,Z545⟩,⟨Z1368,Z5111,Z1368,Z1368⟩,⟨Z2225,Z6052,Z2225,Z2225⟩,⟨Z2869,Z7156,Z2869,Z2869⟩⟩,⟨⟨(R Z721 u80 80),Z4215,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5275 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6270,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3086 124),Z7551,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30590 ok30590)
