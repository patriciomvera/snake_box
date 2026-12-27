import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s33932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443580601) (lf 8707800042780114944038) (lf 57349)) (node (lf 10478020865789331144716) (lf 13087604776) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532541) (lf 105564793733166) (lf 532541) (lf 532541)) (node (lf 48933972287513) (lf 135249326424076) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 13355901063) (lf 3375389) (lf 9003074076237361938520) (lf 13355901063)) (node (lf 11342766217) (lf 900827139535339566) (lf 11342766217) (lf 11342766217)) (node (lf 963880284776317062) (lf 7822320301741961707564) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321431) (lf 8707908115977032499214) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980976582794) (lf 3342663) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433769) (lf 117657408552976) (lf 1433769) (lf 1433769)) (node (lf 59928820162573) (lf 16375832692) (lf 59928820162573) (lf 59928820162573)) (node (lf 15369543845) (lf 8560181045397803286550) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3342711) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 8264961083723387158552) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 7674593206973476683784) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958119) (lf 13959692368) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1335431) (lf 16510730430) (lf 8707908139066776682552) (lf 1335431)) (node (lf 1466531) (lf 13423108168) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 116560447045686) (lf 4362592303) (lf 4362592303)) (node (lf 123709622493337) (lf 7969885229540465754124) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7181017131) (lf 918839882200670272) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874309) (lf 7822320306140008218676) (lf 57729796874309) (lf 57729796874309)) (node (lf 1013431976714764496) (lf 9933160468) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9346855575561) (lf 3490133) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405043) (lf 7822230214356251344912) (lf 12282405043) (lf 12282405043)) (node (lf 130305886822541) (lf 8559919828922833928200) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911047) (lf 118758262374436) (lf 16040911047) (lf 16040911047))) (node (node (lf 10256632912558071889926) (lf 756694357259911184) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772813353) (lf 109961632350236) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237829) (lf 9002893888271801679880) (lf 121510599237829) (lf 121510599237829)) (node (lf 1990771) (lf 134156391448686) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 972885280242204740) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 878296496611885096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 123159530176596) (lf 12953575609) (lf 12953575609)) (node (lf 1827037) (lf 7969669057857863204878) (lf 1827037) (lf 1827037))) (node (node (lf 7379454317793767399558) (lf 3506485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068532865973856010252) (lf 1008918473160097859) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013063) (lf 7896161332227578953792) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990885) (lf 8707836061681529323540) (lf 1990885) (lf 1990885))) (node (node (lf 14026940557) (lf 3375457) (lf 14026940557) (lf 14026940557)) (node (lf 64324987297813) (lf 8264843990133075312664) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407022094) (lf 9002677715489687502856) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 15638241481) (lf 135251071254566) (lf 15638241481) (lf 15638241481))) (node (node (lf 48929945346069) (lf 13087473688) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639129) (lf 7527091322972686172188) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587207) (lf 8560262102494514708488) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662517) (lf 7305793448880598712356) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 1044943973791891526) (lf 2617319431)) (node (lf 31338833174565) (lf 819749701120606252) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8265006128515753967656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761941) (lf 6789149494732342476814) (lf 761941) (lf 761941))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142112669538808283150) (lf 7895891089861657165840) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 9932333076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 6789140491931134230550) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3244397) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 7527028270378879615000) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 118756383326216) (lf 15101206733) (lf 15101206733)) (node (lf 7315693613) (lf 135253084520516) (lf 7315693613) (lf 7315693613))) (node (node (lf 101715094446217) (lf 756694358065217564) (lf 101715094446217) (lf 101715094446217)) (node (lf 352283) (lf 109962437656616) (lf 352283) (lf 352283)) (node (lf 135804116066455) (lf 7969633027961332547596) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1044925282094219300) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 155659) (lf 135256306679992) (lf 972868787567788070) (lf 155659)) (node (lf 103914386137229) (lf 11678277678) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210304249880) (lf 7969732107153134878732) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 13745036271623) (lf 3490077) (lf 9003074085033454960744) (lf 13745036271623)) (node (lf 128104447402121) (lf 900818892459933748) (lf 128104447402121) (lf 128104447402121)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 53332690018385) (lf 7674521155976508391444) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 3154255887) (lf 3391821) (lf 3154255887) (lf 3154255887)) (node (lf 1417385) (lf 6715371526736136437776) (lf 1417385) (lf 1417385)) (node (lf 100344827885064449117683724) (lf 1269888) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986815079) (lf 8707800033984021921814) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 7822320290746845429784) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 747672313524437000) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 134154915053656) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597579) (lf 8657838145) (lf 8560181070686570725444) (lf 1597579)) (node (lf 29140078338053) (lf 13690830915) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581247) (lf 112163071557696) (lf 1581247) (lf 1581247)) (node (lf 15101272265) (lf 7969930265536739541004) (lf 15101272265) (lf 15101272265))) (node (node (lf 84122371432583) (lf 3391789) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 8265096207105371308084) (lf 57729259970569) (lf 57729259970569)) (node (lf 123709823844560) (lf 7305793440084505690132) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1224988445433233416) (lf 3424599) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308953267) (lf 7527136352371890192400) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132620) (lf 6051171642093026263048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615582834823) (lf 900809545336029200) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 123155772080156) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704738771093) (lf 7969885227341442498568) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 16375611508) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 8560226107782356140102) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 819747495654899752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 7527055300772736909352) (lf 581699) (lf 581699)) (node (lf 1827027) (lf 101164599672846) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3473719) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 1008922877850550356) (lf 11611185293) (lf 11611185293)) (node (lf 119310502125705) (lf 8265060189303468556360) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 91269531746326) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 98966247473176) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 7305586267904576503816) (lf 5436448785) (lf 5436448785)) (node (lf 15638012073) (lf 114361557975096) (lf 15638012073) (lf 15638012073))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 7822284264148849655836) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 972852294893371400) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 9002893903664964468772) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764852231) (lf 3522835) (lf 8560262142076933308496) (lf 4764852231)) (node (lf 57728185999399) (lf 900814488306475052) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377247941) (lf 8265060171711282511912) (lf 125908377247941) (lf 125908377247941)) (node (lf 761885) (lf 8781478919489890746382) (lf 761885) (lf 761885))) (node (node (lf 112710479093899) (lf 3522881) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594819598) (lf 7084252365015470014480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443769480) (lf 747680004065943574) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693605) (lf 738672810851074070) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801122309) (lf 3482023) (lf 46732801122309) (lf 46732801122309)) (node (lf 1499191) (lf 7527046284777389129752) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 134149546344456) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906726061) (lf 127556637229126) (lf 15906726061) (lf 15906726061))) (node (node (lf 828746454143238280) (lf 864780749122306076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 123156577386536) (lf 1548459) (lf 1548459)) (node (lf 9076770979996205891734) (lf 82472767504396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 8560118003799113007142) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 134155989614776) (lf 7305793459875714990136) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 12080144436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 109963242962996) (lf 12953559213) (lf 12953559213)) (node (lf 119311441764505) (lf 7305658327697637818380) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 40133852209157) (lf 3227941) (lf 40133852209157) (lf 40133852209157)) (node (lf 101716168319113) (lf 954862082686738484) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 12986944728738600517712) (lf 107762072190996) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96216999387271) (lf 3408207) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953395345) (lf 6420241635954756255760) (lf 12953395345) (lf 12953395345)) (node (lf 114912724082885) (lf 5239505895649074839560) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927719) (lf 972859991474765846) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230220957885309074) (lf 3473789) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 8265060162915189489688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 8560117987306438590472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040927441) (lf 130857453863016) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1089541) (lf 3219847) (lf 7969930296323065118788) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 14228676692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 112163608428616) (lf 1581121) (lf 1581121)) (node (lf 8265118743802991411352) (lf 8707836057283482812428) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 92919001391241) (lf 3359023) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964965) (lf 954873077803057219) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745161) (lf 8265006136212335362102) (lf 57730333745161) (lf 57730333745161)) (node (lf 942183) (lf 7674737328758622568468) (lf 942183) (lf 942183))) (node (node (lf 1225023080250851336) (lf 3293529) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 29140480991253) (lf 8265042144118633463824) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436399631) (lf 6051198663690790535176) (lf 5436399631) (lf 5436399631)) (node (lf 13282128667113555558440) (lf 107763280150566) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 963853893275631750) (lf 918841536031588368) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953443865) (lf 8264898035527627112476) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 9076689871766028861448) (lf 134704470204565) (lf 134704470204565)) (node (lf 1108019665060905138) (lf 7969741127546529169444) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 936857582734803014) (lf 11074117765)) (node (lf 100617059360903) (lf 918826693899681832) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 7527082322370501181480) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 118756785979406) (lf 1663131) (lf 1663131))) (node (node (lf 1155085) (lf 3277113) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 83572547584016) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455598217) (lf 10403020812) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925283) (lf 114359276273686) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3195235) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 112160387203096) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 8707538817509052563464) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726059) (lf 135252279214136) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028832560988180) (lf 918841536568459288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7084382990303170461848) (lf 8265042150715703230492) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441748167) (lf 9003074032256896827400) (lf 119311441748167) (lf 119311441748167)) (node (lf 65428660084791) (lf 9076689887159191650340) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 8707908152260916215888) (lf 9597689991)) (node (lf 57727112224777) (lf 954857689941966892) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 8264925065921484406828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832804045) (lf 9076689875064563744782) (lf 14832804045) (lf 14832804045))) (node (node (lf 112710479126669) (lf 3227973) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 94567664025616) (lf 16040452263) (lf 16040452263)) (node (lf 5167996939) (lf 11007123492) (lf 5167996939) (lf 5167996939)) (node (lf 16443580645) (lf 7969822184643240591382) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321931657363) (lf 3228021) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638441930791) (lf 7822203197156533583896) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728595) (lf 6789140484234552836104) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 135253218738246) (lf 15906480301) (lf 15906480301))) (node (node (lf 972878684850667656) (lf 918823944650850332) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564827) (lf 105564659515436) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 107761535320076) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 8707745999584586399782) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1335429) (lf 1711438234393477180) (lf 7674737348549831868472) (lf 1335429)) (node (lf 417827) (lf 12885426211) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 7305793435686459179020) (lf 14564384969) (lf 14564384969))) (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637881001) (lf 954863182198366262) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745223) (lf 7527091336166825705524) (lf 57730333745223) (lf 57730333745223)) (node (lf 12987084341976316444752) (lf 127553281785876) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 95667176464522) (lf 3375445) (lf 95667176464522) (lf 95667176464522)) (node (lf 864786797510852752) (lf 7527055287578597376016) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 121510062301381) (lf 6789032397843495747592) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040927463) (lf 101166076067876) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 734170311808974864) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 95667980976156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311307530389) (lf 7674728314962298044424) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941737) (lf 130857722298476) (lf 1941737) (lf 1941737)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 936856483223175236) (lf 4630585349)) (node (lf 125905692565637) (lf 15033720928) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705601592) (lf 116561923440716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778267) (lf 81373390077966) (lf 778267) (lf 778267))) (node (node (lf 6198790635083801870468) (lf 3162419) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068316684945203691532) (lf 963882481382768716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 7822320312737077985344) (lf 114912455614661) (lf 114912455614661)) (node (lf 942147) (lf 7969930269934786052116) (lf 942147) (lf 942147))) (node (node (lf 9731956873) (lf 3473755) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 6346382606463792283672) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449665551) (lf 7674512142180183867400) (lf 7449665551) (lf 7449665551)) (node (lf 1908967) (lf 127554489745446) (lf 1908967) (lf 1908967))) (node (node (lf 963870385950048390) (lf 1008913528579162128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 7822203199355556839452) (lf 12416639157) (lf 12416639157)) (node (lf 9002984002601856041108) (lf 8707800026287440527368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 7305739405685070168100) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 972886379753832518) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 954870334661230632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 7379517376979811090472) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 134149948997646) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143965709) (lf 3506491) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810471) (lf 7084234350616960499728) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668971721) (lf 747675606019432462) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 130851950936086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3260777) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 6641584554839210524696) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396644407632368042000) (lf 101164197019656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941613) (lf 118760409858116) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462613) (lf 1008913529116033048) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 95668786282536) (lf 516139) (lf 516139)) (node (lf 119311441649815) (lf 6051171644292049518604) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 9002983975657512042532) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134610055) (lf 3326231) (lf 8707908156658962727000) (lf 10134610055)) (node (lf 101716168335525) (lf 1008913530458210348) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839069255) (lf 7084369473998944649260) (lf 5839069255) (lf 5839069255)) (node (lf 1826911) (lf 8560262105793049591822) (lf 1826911) (lf 1826911))) (node (node (lf 112711552966797) (lf 3162439) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745468585) (lf 105562780467216) (lf 11745468585) (lf 11745468585)) (node (lf 1053954476615417994) (lf 14496235547) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676933) (lf 7674728322658879438870) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3211639) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258007) (lf 7379508360984463310872) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309199059) (lf 8707601867903835865096) (lf 16309199059) (lf 16309199059)) (node (lf 7449927727) (lf 129756331606096) (lf 7449927727) (lf 7449927727))) (node (node (lf 1286299) (lf 1008892084880695324) (lf 1286299) (lf 1286299)) (node (lf 855787295240175770) (lf 117659287601196) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287348761) (lf 127552744914956) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798361) (lf 8560181054193896308774) (lf 16577798361) (lf 16577798361)))))) (node (node (node (node (node (lf 548869) (lf 16443449529) (lf 936839990548758566) (lf 548869)) (node (lf 10478164998020038606868) (lf 11544059948) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 109962840309806) (lf 4094074925) (lf 4094074925)) (node (lf 53332287234073) (lf 9396289548) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13356032135) (lf 3391773) (lf 1071975467160813656) (lf 13356032135)) (node (lf 15637749927) (lf 963865988708352046) (lf 15637749927) (lf 15637749927)) (node (lf 1035937878814244998) (lf 7896107278036934131756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1843423) (lf 1062927585975828494) (lf 1843423) (lf 1843423))) (node (node (lf 7527046286980775231620) (lf 3424585) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1581231) (lf 123154966773776) (lf 1581231) (lf 1581231)) (node (lf 59928551661581) (lf 16509747227) (lf 59928551661581) (lf 59928551661581)) (node (lf 9003074085041038983332) (lf 891795198181949462) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107957927) (lf 7822284261949826400280) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 7969741112153366380552) (lf 1744981) (lf 1744981)) (node (lf 16040911023) (lf 127557845188696) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597575) (lf 16510599358) (lf 1044936277210497080) (lf 1597575)) (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 117659958689846) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 8560181039900245147660) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 918841539252813888) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 7896107282434980642868) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709958095064) (lf 9002749779680795328532) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 44531361898509) (lf 3539285) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170899) (lf 7084369458605781860368) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132676) (lf 8707493781512778776584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911015) (lf 127554355527716) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546404981246148614) (lf 810737552788455440) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 112160655638556) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510599237781) (lf 9076680864566774104072) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 135255903092846) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8707908145663846449220) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 783718705078321192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 123159664394326) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810643) (lf 9076473702282449567758) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793767399556) (lf 3522869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11611234469) (lf 1008918479804039244) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035271) (lf 8265096213702441074752) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 972858891963138068) (lf 1876163) (lf 1876163))) (node (node (lf 14026940553) (lf 3408225) (lf 14026940553) (lf 14026940553)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 666607520231620616) (lf 1712209) (lf 1712209)) (node (lf 1908937) (lf 11141120038) (lf 1908937) (lf 1908937))) (node (node (lf 31337759301641) (lf 756694357796782104) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 7822239228152575868956) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254343) (lf 8707836055084459556872) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 7969876235535350530084) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 1062958372301406278) (lf 4764803079)) (node (lf 22542605918217) (lf 864785697394393132) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 7822320299542938452008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820701) (lf 7674593210272011567118) (lf 6241820701) (lf 6241820701))) (node (node (lf 86321394720907) (lf 3440961) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852390) (lf 85771570872336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 10403086356) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258149) (lf 7305649325995941199894) (lf 7047258149) (lf 7047258149))) (node (node (lf 46730922074117) (lf 3309933) (lf 46730922074117) (lf 46730922074117)) (node (lf 9002839869819446395028) (lf 8264898033328603856920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556881) (lf 127552476479496) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 13154385988) (lf 7315497005) (lf 7315497005))) (node (node (lf 119307280490633) (lf 878294296783290396) (lf 119307280490633) (lf 119307280490633)) (node (lf 11584834534455200006170) (lf 112161460944936) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061571270) (lf 8559928838321111941132) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023655) (lf 1071946879858491428) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 548875) (lf 135256306548920) (lf 8707908129171172032550) (lf 548875)) (node (lf 846763051944411276) (lf 11677491246) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499757) (lf 123156980039726) (lf 499757) (lf 499757)) (node (lf 123709622509781) (lf 8707601870102859120652) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 22541129293831) (lf 3522845) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524453) (lf 900818886352986164) (lf 12416524453) (lf 12416524453)) (node (lf 44535120453701) (lf 7379517380278345973806) (lf 44535120453701) (lf 44535120453701)) (node (lf 70925010313305) (lf 90169885884436) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 3154239499) (lf 3457357) (lf 3154239499) (lf 3154239499)) (node (lf 12953428113) (lf 7084306408210998558736) (lf 12953428113) (lf 12953428113)) (node (lf 100344827939109294114947084) (lf 747687700647411739) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7047274567) (lf 936831194455736342) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136283269) (lf 3391869) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 8265042148516679974936) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 7231952413996934955016) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040960233) (lf 135254426697816) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1335443) (lf 3162371) (lf 8707755023276515573828) (lf 1335443)) (node (lf 55528894341157) (lf 13691805772) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 123709622395033) (lf 8560226075896518934540) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187370119) (lf 3440941) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016811) (lf 918844286085726280) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 7379562420672666271798) (lf 57730333810761) (lf 57730333810761)) (node (lf 843877) (lf 7674728321559367811092) (lf 843877) (lf 843877))) (node (node (lf 10035389073414974177288) (lf 3473751) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 7822284257551779889168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854107422429315212) (lf 6789041405042750504968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 135250937036836) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879239) (lf 900799095143686160) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542185) (lf 6420223628153316507676) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206597) (lf 8560181037701221892104) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 16509829238) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 8707800060372300988486) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 864783498371137576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 1827019) (lf 107761669537806) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3506487) (lf 11476770955) (lf 11476770955)) (node (lf 15906218149) (lf 1008923975214694486) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147913) (lf 8265105225299742343240) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 101165136543766) (lf 1892547) (lf 1892547))) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740181) (lf 100065759117336) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 7674521149379438624776) (lf 6510223433) (lf 6510223433)) (node (lf 7449976939) (lf 118759604551736) (lf 7449976939) (lf 7449976939))) (node (node (lf 48929945329673) (lf 864780748853870616) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526441) (lf 7896071240443822080028) (lf 12953526441) (lf 12953526441)) (node (lf 103367511432038939215151174) (lf 8707908112678497615880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 7969885242734605287460) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2617434119) (lf 3178773) (lf 8707836094666878156880) (lf 2617434119)) (node (lf 57727112241161) (lf 900827139401121836) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 8265096200508301541416) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305045) (lf 7969876223440722624526) (lf 15101305045) (lf 15101305045))) (node (node (lf 86321394720901) (lf 3547567) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 7822122127965194256400) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443753096) (lf 936831191234076694) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564549) (lf 6789149499130388987926) (lf 7852564549) (lf 7852564549))) (node (node (lf 83417800140907063963435012) (lf 3539315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 7822194189957278826520) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027399313) (lf 135249057988616) (lf 14027399313) (lf 14027399313)) (node (lf 130307900154029) (lf 129755660517446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972861642219094152) (lf 864776894858919964) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 95669054717996) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061472918) (lf 90169349013516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 8707691956389057855526) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1106053) (lf 8658002029) (lf 7674728341350577111096) (lf 1106053)) (node (lf 8117414155484147122316) (lf 12215148598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 112162266251316) (lf 12953559197) (lf 12953559197)) (node (lf 123709622509769) (lf 7674593209172499939340) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 40134925950981) (lf 3260709) (lf 40134925950981) (lf 40134925950981)) (node (lf 128105521160357) (lf 963869282075697204) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 8265042160611307880494) (lf 48933703852103) (lf 48933703852103)) (node (lf 12987084341976450695256) (lf 108861583835156) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 783705509597364358) (lf 3457359) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1581225) (lf 6641602564839673528336) (lf 1581225) (lf 1581225)) (node (lf 114912724082829) (lf 76974940848136) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798663) (lf 8707908120375079010326) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 8265096191712208519192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 8707691939896383438856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958121) (lf 134155988795496) (lf 1958121) (lf 1958121)))) (node (node (node (lf 872488965) (lf 3260675) (lf 8560226106682844512324) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 14362632278) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567481) (lf 116561655005256) (lf 70922862567481) (lf 70922862567481)) (node (lf 778333) (lf 972854493916626956) (lf 778333) (lf 778333))) (node (node (lf 110511187435657) (lf 3408175) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 963880277192015939) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 7896107283534492270646) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 843843) (lf 7969885233938512265236) (lf 843843) (lf 843843))) (node (node (lf 1225023080250834952) (lf 3359067) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987412517) (lf 7822338300747308433424) (lf 64324987412517) (lf 64324987412517)) (node (lf 7449747471) (lf 6789068426640514777096) (lf 7449747471) (lf 7449747471)) (node (lf 13282128667113555558440) (lf 108862791794726) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 963870386017198226) (lf 954852740864573456) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11511025036863824265240) (lf 6420241642551826022428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9003002018649834406084) (lf 891787501600555016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 8560262136579375169606) (lf 13221601413)) (node (lf 127005875364007) (lf 918841537642201128) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 7822230227550390878248) (lf 1663171) (lf 1663171)) (node (lf 999920077649821850) (lf 127552879132686) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 24740152582149) (lf 3359035) (lf 24740152582149) (lf 24740152582149)) (node (lf 130303739076749) (lf 6198790635077291409424) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 675618011243266062) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990851) (lf 118757322850326) (lf 1990851) (lf 1990851))) (node (node (lf 14161191059) (lf 3309923) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 116558433779736) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 675614719486377992) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943819) (lf 12349079608) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988168) (lf 954852741401444376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516157) (lf 8265060165114212745244) (lf 516157) (lf 516157)) (node (lf 119311441748119) (lf 1071931486695702536) (lf 119311441748119) (lf 119311441748119)) (node (lf 65427854778423) (lf 891802894763343908) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 10134560903) (lf 3293461) (lf 1044949471350030416) (lf 10134560903)) (node (lf 57728185999369) (lf 954857684640227372) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832803997) (lf 891790800135438350) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552868493) (lf 3260741) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452239) (lf 95667175669776) (lf 16040452239) (lf 16040452239)) (node (lf 614411) (lf 12349300792) (lf 614411) (lf 614411)) (node (lf 15638241477) (lf 8560117995003019984918) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190675) (lf 3277173) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 8264925054926368129048) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 7305649318299359805448) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 13288603718) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 972878684850651272) (lf 918820090991370268) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 109962706092076) (lf 1466539) (lf 1466539)) (node (lf 48934106603593) (lf 108861046964236) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896681) (lf 9002893904764476096550) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1597573) (lf 1711431637323710524) (lf 8560181064089500958776) (lf 1597573)) (node (lf 1351843) (lf 12886237248) (lf 1351843) (lf 1351843)) (node (lf 864795044384964764) (lf 105565330604086) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14564384921) (lf 7969876222341210996748) (lf 14564384921) (lf 14564384921))) (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749897) (lf 900825489529700416) (lf 15637749897) (lf 15637749897)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025179345) (lf 129752305074196) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95667176464518) (lf 3391829) (lf 95667176464518) (lf 95667176464518)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 7231754255613330292744) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577798375) (lf 107763145932836) (lf 16577798375) (lf 16577798375))) (node (node (lf 30238247673875) (lf 10939924496) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 98966515908636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319301) (lf 7969876220142187741192) (lf 134704470319301) (lf 134704470319301)) (node (lf 1941713) (lf 134156257230956) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 8560262135479863541828) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441222253865320508) (lf 117661435084876) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 679963) (lf 666610818766503950) (lf 679963) (lf 679963))) (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856059428) (lf 963882476215304259) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 8265042170506912530496) (lf 119310502125765) (lf 119310502125765)) (node (lf 106994141370981130044981282) (lf 8560226080294565445652) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114908697059465) (lf 3490139) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 7084252369413516525592) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879407054918) (lf 7969660047360073564168) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 15638257865) (lf 129753513033766) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253401) (lf 734172511369134104) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 8264925057125391384604) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 8781587002582412951560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 64328208916533) (lf 8560118002699601379364) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1105927) (lf 3211535) (lf 8707908146763358076998) (lf 1105927)) (node (lf 8486322021408760414342) (lf 783720904101576748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55531042086981) (lf 7527091329569755938856) (lf 55531042086981) (lf 55531042086981)) (node (lf 794717) (lf 135249460641806) (lf 794717) (lf 794717))) (node (node (lf 42334217707533) (lf 3522875) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 7379382255796850196496) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 828740400520060942) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 134150485868566) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3309929) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 6715371531134182948888) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 107761266884616) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742765) (lf 127556503011396) (lf 7315742765) (lf 7315742765))) (node (node (lf 119307280507029) (lf 10940022812) (lf 119307280507029) (lf 119307280507029)) (node (lf 516123) (lf 98967321215016) (lf 516123) (lf 516123)) (node (lf 135804116164807) (lf 7231763265011608305676) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 9076770951952484466724) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8781695132953935151192) (lf 11208351879)) (node (lf 92919941079177) (lf 810743601377476654) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 7896026213243641315372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338135) (lf 8707836058382994440206) (lf 6510338135) (lf 6510338135))) (node (node (lf 6346382602072256233604) (lf 3211591) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745468561) (lf 109960827043856) (lf 11745468561) (lf 11745468561)) (node (lf 1679437) (lf 15838576667) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 8560172038198548529174) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 8264952076524132401176) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 738665114269679624) (lf 14295916691) (lf 14295916691)) (node (lf 1648378493627318318) (lf 130855843250256) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1269907) (lf 1008895937198424092) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 123156845821996) (lf 4362575925) (lf 4362575925)) (node (lf 48934106505241) (lf 129751768203276) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577798329) (lf 8707755006783841157158) (lf 16577798329) (lf 16577798329)))))) (node (node (node (node (node (lf 286727) (lf 15638143161) (lf 8560262118987189125158) (lf 286727)) (node (lf 10478164998020038606860) (lf 11543273516) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 112161863598126) (lf 4094074909) (lf 4094074909)) (node (lf 12691760790363645214744) (lf 6789140486433576091660) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 7305658333200028598407) (lf 3440925) (lf 1098997064925085784) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 819754099167117364) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 8265042159511796252716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827031) (lf 1071934785230585870) (lf 1827031) (lf 1827031))) (node (node (lf 7527046286980976582788) (lf 3457353) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433745) (lf 6420223621556246741008) (lf 1433745) (lf 1433745)) (node (lf 100344827939109294114947140) (lf 16510050422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892455) (lf 7969930271034297679894) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626117) (lf 3187075) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 7896071238244798824472) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 8560036922513145774088) (lf 64327135158341) (lf 64327135158341)) (node (lf 1958063) (lf 129756868477016) (lf 1958063) (lf 1958063)))) (node (node (node (lf 1204363) (lf 15973728446) (lf 7674737355146901635140) (lf 1204363)) (node (lf 29140078370853) (lf 13423370312) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 123157516910646) (lf 12953575607) (lf 12953575607)) (node (lf 119311307448473) (lf 8707754992490189996044) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 79791760605869320014209030) (lf 3424553) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11611234443) (lf 954868685058244672) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709958095056) (lf 9002758786880050085908) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 44531361898505) (lf 3359063) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 7379517363785671557136) (lf 16308936883) (lf 16308936883)) (node (lf 8117504253868195217548) (lf 8781280757807751200776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781959) (lf 129753378816036) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615582834835) (lf 864770297789153296) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558569) (lf 116558702215196) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771141) (lf 882780302345797640) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 15972958318) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 1044942874280263748) (lf 4630814725)) (node (lf 1368103) (lf 810740302842593320) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 6641602578033813061672) (lf 1597507) (lf 1597507)) (node (lf 1810635) (lf 90169483231246) (lf 1810635) (lf 1810635))) (node (node (lf 1138699) (lf 3359031) (lf 1138699) (lf 1138699)) (node (lf 11611234445) (lf 963886874261880899) (lf 11611234445) (lf 11611234445)) (node (lf 114912455614601) (lf 8265105220901695832128) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876131) (lf 8707908119275567382548) (lf 1876131) (lf 1876131))) (node (node (lf 936828446616682632) (lf 3440993) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593337380) (lf 94568200896536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448841) (lf 82472499068936) (lf 5436448841) (lf 5436448841)) (node (lf 1908905) (lf 107764488110136) (lf 1908905) (lf 1908905))) (node (node (lf 48929945346057) (lf 774708756306296856) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953526453) (lf 8264961085922410414108) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 8781623031379431981064) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 8560172045895129923620) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 1071965571556163654) (lf 1543626759)) (node (lf 57727112241189) (lf 864785690951942188) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 7896107275837910876200) (lf 117111747322053) (lf 117111747322053)) (node (lf 761933) (lf 7305739393590442262542) (lf 761933) (lf 761933))) (node (node (lf 95117487743115) (lf 3473729) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328842320922066958) (lf 6420169578360718196752) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 10066550806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852630117) (lf 7969732112650693017622) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801155093) (lf 3162479) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 7084324427007554584600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 129751499767816) (lf 14027432081) (lf 14027432081)) (node (lf 13429720636300764741676) (lf 114362497499206) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119309428007061) (lf 810737553593761820) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564861) (lf 116559507521576) (lf 1564861) (lf 1564861)) (node (lf 8191327264458147414166) (lf 639588121490604044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023639) (lf 7674674288259443916838) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 286739) (lf 1108019664322756792) (lf 1044926381605847078) (lf 286739)) (node (lf 990878240020267148) (lf 13087653934) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499741) (lf 100067638165556) (lf 499741) (lf 499741)) (node (lf 119311441764553) (lf 6789149493632830849036) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 40133315338247) (lf 3178789) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342749833) (lf 918833290969448500) (lf 11342749833) (lf 11342749833)) (node (lf 48933166964805) (lf 8264961095818015064110) (lf 48933166964805) (lf 48933166964805)) (node (lf 70925010280529) (lf 91269397528596) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9961448974183116652550) (lf 3490125) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1581229) (lf 7379454313390888255504) (lf 1581229) (lf 1581229)) (node (lf 100344827939107644646129676) (lf 828752495148040219) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274535) (lf 8560262110191096102934) (lf 7047274535) (lf 7047274535))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 7822338305145354944536) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 7305739390291907379208) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040960209) (lf 14496563288) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1597587) (lf 3187075) (lf 9076689904751377694788) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 14228414548) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1564855) (lf 117660629778496) (lf 1564855) (lf 1564855)) (node (lf 15101272217) (lf 8707800028486463782924) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432581) (lf 3457325) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 918844288233209928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 7527136373262611120182) (lf 48933703852041) (lf 48933703852041)) (node (lf 827459) (lf 9002893894868871446548) (lf 827459) (lf 827459))) (node (node (lf 10035389073414974177288) (lf 3211609) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 7822320286348798918672) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898083468) (lf 7969633025762309292040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621353597059760200) (lf 11006902308) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118209782161559) (lf 900827137522073616) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542169) (lf 6641584557038233780252) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510330671253) (lf 8707754990291166740488) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 9002947965552190685254) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 900812295390167080) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 6715425583125804515368) (lf 680003) (lf 680003)) (node (lf 1826971) (lf 108861181181966) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3178809) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 1008923977362178134) (lf 12684992653) (lf 12684992653)) (node (lf 119311039013061) (lf 8265105227498765598796) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892515) (lf 107762206408726) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 105563317338136) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436416017) (lf 7969669054559328321544) (lf 5436416017) (lf 5436416017)) (node (lf 7315742763) (lf 127555697705016) (lf 7315742763) (lf 7315742763))) (node (node (lf 48932092846101) (lf 900809545872900120) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 103366625961301253300994070) (lf 9076842994153359736840) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 8560181053094384680996) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 8781623070961850581072) (lf 4764917767)) (node (lf 31338833158153) (lf 918828892922937388) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 8265105207707556298792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305037) (lf 7969885230639977381902) (lf 15101305037) (lf 15101305037))) (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 8264843985735028801552) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 82471962238998) (lf 1663051) (lf 1663051)) (node (lf 7852564517) (lf 7305739397988488773654) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980732527781374738436) (lf 3178869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772796951) (lf 7895981166252251250712) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206673) (lf 9127854088) (lf 15101206673) (lf 15101206673)) (node (lf 15906676941) (lf 130855172161606) (lf 15906676941) (lf 15906676941))) (node (node (lf 972878684850667668) (lf 900805692213452828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564851) (lf 98967589650476) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 91268860657676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 828753599491670054) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138821) (lf 1711438234930479164) (lf 8560172056890246201400) (lf 1138821)) (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 116560312827956) (lf 12685058221) (lf 12685058221)) (node (lf 15101272279) (lf 8707610877302113878028) (lf 15101272279) (lf 15101272279))) (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 1008905283517022260) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 8265060175009817395246) (lf 57729796874311) (lf 57729796874311)) (node (lf 12987084341976450695248) (lf 114359142055956) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 79174434898054) (lf 3539279) (lf 79174434898054) (lf 79174434898054)) (node (lf 1384593) (lf 6715389541134645952528) (lf 1384593) (lf 1384593)) (node (lf 130305886871749) (lf 6051162634893771505672) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798631) (lf 9076843001849941131286) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 92369446043676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 828737106817253384) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958097) (lf 135255500439656) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 8707800059272789360708) (lf 1409359877)) (node (lf 99517413531813) (lf 14362001475) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702584) (lf 117661166649416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761931) (lf 8707908114877520871436) (lf 761931) (lf 761931))) (node (node (lf 110512261177481) (lf 3506479) (lf 110512261177481) (lf 110512261177481)) (node (lf 59927477723173) (lf 954875282128011340) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527523827993837576) (lf 8265042165009354391606) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 942187) (lf 8560181044298291658772) (lf 942187) (lf 942187))) (node (node (lf 79724190736521) (lf 3391835) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 8265060158517142978576) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449698375) (lf 7231790284410349322248) (lf 7449698375) (lf 7449698375)) (node (lf 1621353597059530792) (lf 114360350015526) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7896026202252887867526) (lf 954870333050617872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11511056563710483300376) (lf 7822194192156302082076) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8117540287063797563540) (lf 7969930263337716285448) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679221) (lf 8707610890496253411364) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 8707836089169320017990) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 954855490918711336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 8264952085320225423400) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 129751902421006) (lf 1810525) (lf 1810525))) (node (node (lf 42332338626565) (lf 3391803) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707709974640019669132) (lf 6346364587667236257808) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502109321) (lf 9529679886) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990819) (lf 127553416003606) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3178857) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 117657945423896) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 90169080578056) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 108864805060676) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560971784) (lf 954846689523949592) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499755) (lf 8265096193911231774748) (lf 499755) (lf 499755)) (node (lf 122610110881991) (lf 1098953084459974664) (lf 122610110881991) (lf 122610110881991)) (node (lf 1684411689229664342) (lf 8560262117887677497380) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 11208302727) (lf 3162391) (lf 1071971069114302544) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 963864889196724268) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670172895966150788) (lf 7379508371979579588652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832738461) (lf 7969930266636251168782) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049477) (lf 3293509) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 98965710602256) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 13153894427) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 828744803398647830) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 3309941) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 6715425574329711493144) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933395) (lf 7969732104954111623176) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 118761215164496) (lf 1957999) (lf 1957999))) (node (node (lf 237595) (lf 954852741669879836) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 112161729380396) (lf 1466523) (lf 1466523)) (node (lf 48934106603545) (lf 114358605185036) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896665) (lf 7674737338654227218470) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1138823) (lf 16577716415) (lf 8560226100085774745656) (lf 1138823)) (node (lf 1368227) (lf 12885450816) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 8560172032700990390284) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 79790579942186610048679940) (lf 3227943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 900825483422752832) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709890961617) (lf 134150351650836) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95667109314694) (lf 3424597) (lf 95667109314694) (lf 95667109314694)) (node (lf 3691421747) (lf 7084360451406527102992) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257863) (lf 108862657576996) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447000599) (lf 9664225296) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 8560172030501967134728) (lf 117112149942421) (lf 117112149942421)) (node (lf 1908945) (lf 135255768875116) (lf 1908945) (lf 1908945)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 8707836088069808390212) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 15033983072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441222253865320504) (lf 123158993305676) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 614427) (lf 82472901722126) (lf 614427) (lf 614427))) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532857727317475340) (lf 963882483530252364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 7896125303430559924288) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 8707800032884510294036) (lf 1892581) (lf 1892581))) (node (node (lf 14026940559) (lf 3539291) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864341) (lf 7379400274593406222360) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322848423588385046542) (lf 8559955857719852957704) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1908965) (lf 130853024677926) (lf 1908965) (lf 1908965))) (node (node (lf 13745439023113) (lf 10939990040) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 7379508363183486566428) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834291348) (lf 9076734907762302648328) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 8707691955289546227748) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1006706695) (lf 3244303) (lf 9003056051943247773766) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 810742501865848876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 8264961092519480180776) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321693) (lf 9530507278) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123585063) (lf 7526956208386795044880) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 891790796242771982) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 135249997512726) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801122323) (lf 3342697) (lf 46732801122323) (lf 46732801122323)) (node (lf 6936804533563976614036) (lf 7084306412609045069848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 108860778528776) (lf 14027432137) (lf 14027432137)) (node (lf 59930564993069) (lf 129755526299716) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 101715094462601) (lf 10469531676) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 100066832859176) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 7305550241306580729868) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023667) (lf 972867688056160292) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 9076843038133824847960) (lf 13355835527)) (node (lf 128104447402149) (lf 819750800632234030) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 794719) (lf 9076770939857856561166) (lf 794719) (lf 794719))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433773) (lf 112159850332176) (lf 1433773) (lf 1433773)) (node (lf 59928820162629) (lf 15838961772) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 7674737329858134196246) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 3277175) (lf 99516339658901) (lf 99516339658901)) (node (lf 93694038668630720082395158) (lf 7084369463003828371480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309215443) (lf 6789149491433807593480) (lf 16309215443) (lf 16309215443)) (node (lf 1958123) (lf 134154378182736) (lf 1958123) (lf 1958123))) (node (node (lf 1269899) (lf 11275624488) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 98967723868206) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 130851279847436) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577667257) (lf 891803994274971686) (lf 16577667257) (lf 16577667257)))))) (node (node (node (node (node (lf 548871) (lf 135256306680024) (lf 8707836071577133973542) (lf 548871)) (node (lf 85837127663780156267462668) (lf 13087637548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 12691792317210438467608) (lf 7231862344203410636812) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1122313) (lf 3473693) (lf 8781713156148537688168) (lf 1122313)) (node (lf 128105521160359) (lf 864790088998453300) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575395639430) (lf 8265060173910305767468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843297) (lf 82473304375316) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3375437) (lf 1171471) (lf 1171471)) (node (lf 12953428137) (lf 6641584550441164013584) (lf 12953428137) (lf 12953428137)) (node (lf 100344237589254090412032012) (lf 1048603) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449944167) (lf 8560226081394077073430) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108525670533) (lf 3219847) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 8265006119719660945432) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 8707610875103090622472) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040943791) (lf 130856380121176) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335435) (lf 135255903944894) (lf 7969885260326791331908) (lf 1335435)) (node (lf 24741763391493) (lf 13691543628) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 14564368537) (lf 891789700623810572) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605869320014209028) (lf 3375405) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15772000427) (lf 954868679756505152) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 8265060178308352278580) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709958062288) (lf 7674674278363839266836) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 44531361882121) (lf 3408215) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 7379562399781945344016) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 78074452492296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577781927) (lf 130852890460196) (lf 16577781927) (lf 16577781927))) (node (node (lf 118207768879251) (lf 878307490117713936) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 117658213859356) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307415701) (lf 7674737322161552801800) (lf 119311307415701) (lf 119311307415701)) (node (lf 13651122103080490516530) (lf 135256305746036) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 7969930297422576746566) (lf 9463472261)) (node (lf 30239724216359) (lf 819747502097350696) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 1810587) (lf 91268994875406) (lf 1810587) (lf 1810587))) (node (node (lf 1006739467) (lf 3408183) (lf 1006739467) (lf 1006739467)) (node (lf 12684992677) (lf 1008922875703066708) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906183) (lf 7822338331533634011208) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 90170020102166) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 95667712540696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 7231799291609604079624) (lf 6510223437) (lf 6510223437)) (node (lf 15638012073) (lf 108863999754296) (lf 15638012073) (lf 15638012073))) (node (node (lf 48932092846103) (lf 810737553325326360) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416622761) (lf 7379562406379015110684) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254295) (lf 9076770936559321677832) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547829) (lf 8707745998485074772004) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 1098987169320435782) (lf 2617368583)) (node (lf 31338833174537) (lf 900814494413422636) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 8265042157312772997160) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 7969822180245194080270) (lf 6241755165) (lf 6241755165))) (node (node (lf 95118293049483) (lf 3506497) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 6641530507245635469328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262138234951729288) (lf 10403102742) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693637) (lf 9076536757075279380502) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 7379472332187444281368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (node (lf 15906726093) (lf 118760544075846) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007049) (lf 819744752848519196) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 117659019165736) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 81373255860236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023607) (lf 7969822193439333613606) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 548883) (lf 135255501242552) (lf 1071947979370119206) (lf 548883)) (node (lf 990895282651873428) (lf 12080930868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 14564384981) (lf 7231871351402665394188) (lf 14564384981) (lf 14564384981))) (node (node (lf 40133852209159) (lf 3195173) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637749925) (lf 954862087988478004) (lf 15637749925) (lf 15637749925)) (node (lf 57729259987013) (lf 7896071250339426730030) (lf 57729259987013) (lf 57729259987013)) (node (lf 106390194929471084095537232) (lf 101165002326036) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 96216999387275) (lf 3359055) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417361) (lf 8264898028930557345808) (lf 1417361) (lf 1417361)) (node (lf 100344827939109294114897932) (lf 101163660148763) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986864231) (lf 8707836062781040951318) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 7896125281440327368728) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632900) (lf 7674674271766769500168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1958125) (lf 129757942218856) (lf 1958125) (lf 1958125)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 891820486949388356) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 14227767363) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564847) (lf 123158187999296) (lf 1564847) (lf 1564847)) (node (lf 14564270233) (lf 936825696897597452) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187370117) (lf 3506477) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 954873083104755784) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 7822284278442500816950) (lf 57729796874249) (lf 57729796874249)) (node (lf 827427) (lf 9076680871163843870740) (lf 827427) (lf 827427))) (node (node (lf 1225023080250851340) (lf 3277145) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339638579237) (lf 7896107262643771342864) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747527) (lf 81372987424776) (lf 7449747527) (lf 7449747527)) (node (lf 1621353597059760168) (lf 101166210285606) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 819738705199775878) (lf 918813493921603600) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339638497305) (lf 7822176177757792567324) (lf 31339638497305) (lf 31339638497305)) (node (lf 134705007206549) (lf 9002902895471056437256) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 7305658340891777351716) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 9076734941847163109446) (lf 10000375941)) (node (lf 100616656707719) (lf 900812289283219496) (lf 100616656707719) (lf 100616656707719)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (node (lf 1728715) (lf 114358739402766) (lf 1728715) (lf 1728715))) (node (node (lf 7453250302387237781643) (lf 3211577) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906218125) (lf 5756068777307456864272) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035269) (lf 10402988040) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 108861718052886) (lf 1925315) (lf 1925315))) (node (node (lf 10134659219) (lf 3162467) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 109961363914776) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223377) (lf 8559964864919107715080) (lf 6510223377) (lf 6510223377)) (node (lf 15906726091) (lf 129754720993336) (lf 15906726091) (lf 15906726091))) (node (node (lf 48932092846089) (lf 918823944382414872) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416524441) (lf 7822320292945868685340) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151126) (lf 1044909888931430408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4765048839) (lf 3227925) (lf 972891877311971408) (lf 4765048839)) (node (lf 57728185999397) (lf 918841537910636588) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 7527055302971760164908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304989) (lf 8560181040999756775438) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3195205) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419407) (lf 92368640737296) (lf 11745419407) (lf 11745419407)) (node (lf 630859) (lf 11006148635) (lf 630859) (lf 630859)) (node (lf 6778560549) (lf 7674674279463350894614) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840614172431630340) (lf 3195253) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508531) (lf 7527055291976643887128) (lf 65424767508531) (lf 65424767508531)) (node (lf 1008921229187940496) (lf 6125057697579801018376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676909) (lf 134153707094086) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 900827138327379996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 101164465455116) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7674728331454972461094) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 1711438234930348092) (lf 9076680890955053170744) (lf 1204357)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509721) (lf 7674674273965792755724) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524425) (lf 1008913530995081268) (lf 12416524425) (lf 12416524425)) (node (lf 44535120453641) (lf 7084369478396991160372) (lf 44535120453641) (lf 44535120453641)) (node (lf 12987084341976450662480) (lf 118757188632596) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 783705509597364358) (lf 3244369) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1581201) (lf 7822194185559232315408) (lf 1581201) (lf 1581201)) (node (lf 112713566560397) (lf 6124949611188743929864) (lf 112713566560397) (lf 112713566560397)) (node (lf 6912794663) (lf 91270471270436) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 94568469331996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 7305793433487435923464) (lf 119311307530437) (lf 119311307530437)) (node (lf 15906709713) (lf 15570305128) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 9076734940747651481668) (lf 2483101701)) (node (lf 125906229502117) (lf 14362894422) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601592) (lf 123158724870216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778323) (lf 1071933685718958092) (lf 778323) (lf 778323))) (node (node (lf 110512261243017) (lf 3522863) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 954875284275494988) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485861384) (lf 8265060179407863906358) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 876611) (lf 891794098670321684) (lf 876611) (lf 876611))) (node (node (lf 9731956877) (lf 3440987) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 85772107743256) (lf 33538930286629) (lf 33538930286629)) (node (lf 7449698319) (lf 7305577260705321746440) (lf 7449698319) (lf 7449698319)) (node (lf 1621353596925313064) (lf 118758396592166) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 963870386017198214) (lf 963859940119330832) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974297) (lf 7527055294175667142684) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834406036) (lf 8560226073697495678984) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 64329148440629) (lf 747687706687225892) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 9002983994349209714758) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 954855485616971816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 7084369471799921393704) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 130851414065166) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 6641512492847125954576) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 10403037198) (lf 128106595131529) (lf 128106595131529)) (node (lf 1597603) (lf 129752439291926) (lf 1597603) (lf 1597603))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 123155503644696) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 91268592222216) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071986469458493610) (lf 114362363281476) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 84122774184073) (lf 963853888912908312) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 94569274638376) (lf 516147) (lf 516147)) (node (lf 135804250415303) (lf 78074720927756) (lf 135804250415303) (lf 135804250415303)) (node (lf 1684411689229664310) (lf 8707836070477622345764) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 13355786375) (lf 3277079) (lf 1098992666878574672) (lf 13355786375)) (node (lf 11342766245) (lf 1008900885470511148) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 1008927826794610844) (lf 936826796409225230) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112710479093893) (lf 3342661) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 100065222246416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 13288128539) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 7305793441184017317910) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3162487) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 7084360455804573614104) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 8560027915313891016712) (lf 14430150867) (lf 14430150867)) (node (lf 7449960495) (lf 127557308317776) (lf 7449960495) (lf 7449960495))) (node (node (lf 221203) (lf 954848888547205148) (lf 221203) (lf 221203)) (node (lf 1400987) (lf 116559775957036) (lf 1400987) (lf 1400987)) (node (lf 53332287348809) (lf 118756651761676) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896633) (lf 7969885243834116915238) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1204359) (lf 16510730462) (lf 936849886153408568) (lf 1204359)) (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 112162400469046) (lf 4362592311) (lf 4362592311)) (node (lf 15101272277) (lf 8707745985290935238668) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760533807327459983364) (lf 3260711) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154485291) (lf 918839888039215168) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852101) (lf 7527172400960118521908) (lf 48933703852101) (lf 48933703852101)) (node (lf 1013431976714764496) (lf 135249863294996) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 7379508356586416799760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121509793800333) (lf 7674476113383164837896) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257831) (lf 114360215797796) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832446984199) (lf 13087408144) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953558581) (lf 105563585773596) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319253) (lf 8707745983091911983112) (lf 134704470319253) (lf 134704470319253)) (node (lf 130857723298000) (lf 15838740588) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 774711505823563816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441222253865304120) (lf 117661971955796) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 12765570287955020955674) (lf 7305586271203111387150) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7379454317793297612932) (lf 3424565) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11068532865973856059404) (lf 1008918477656555596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 8265060184905422045248) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 9002947938064399990804) (lf 1925349) (lf 1925349))) (node (node (lf 9731940489) (lf 3318163) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299813) (lf 7526974227183351070744) (lf 64325524299813) (lf 64325524299813)) (node (lf 12322920488879407054862) (lf 8707529810309797806088) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 15638241481) (lf 134151559610406) (lf 15638241481) (lf 15638241481))) (node (node (lf 31337759301653) (lf 10201096216) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639145) (lf 8264952078723155656732) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 936823497874341896) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 828752499980042276) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1543577607) (lf 3375377) (lf 9076843028238220197958) (lf 1543577607)) (node (lf 1384489) (lf 810742495423397932) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 7527136365566029725736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 738668412804562958) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000833945388945089052676) (lf 3375425) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 7822104113566684741648) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 972855590743400462) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 10067378198) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3195245) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 7379454317788934766616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912724066449) (lf 114358336749576) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315693645) (lf 134153572876356) (lf 7315693645) (lf 7315693645))) (node (node (lf 119307280507017) (lf 13087506460) (lf 119307280507017) (lf 119307280507017)) (node (lf 417819) (lf 105564391079976) (lf 417819) (lf 417819)) (node (lf 135804653068487) (lf 7674485122781442850828) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 8707908128071660404772) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 8781713147352444665944) (lf 11208417415)) (node (lf 12416524455) (lf 900815593925050414) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789314) (lf 8265006130714777223212) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 778327) (lf 972855593428254734) (lf 778327) (lf 778327))) (node (node (lf 7527046280383705464964) (lf 3293511) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745435793) (lf 116557896908816) (lf 11745435793) (lf 11745435793)) (node (lf 44535388872717) (lf 16375513115) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547813) (lf 7969885235038023893014) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525703317) (lf 3309943) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 7379517368183718068248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 7305658325498614562824) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 135253889826896) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 11274838056) (lf 1286173) (lf 1286173)) (node (lf 4362575901) (lf 100067235512366) (lf 4362575901) (lf 4362575901)) (node (lf 53332287332377) (lf 134149814779916) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580633) (lf 8560226090190170095654) (lf 16443580633) (lf 16443580633)))))))
set_option maxRecDepth 524288 in
private def p33932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ce200840b18e5467e320919d885a208a8cdc0470172007407f41b7836e3a3c0e58f4a836f07240e78e96836706dc00f81b2a3331f9c41c5197a32e4664791826d1e99466613882731e31465e6b18d5904de35523ebc7090dbe1e8c3968955130a25dc3eb51959f523cb41a08ea0a32734bc6b483411aa9464610d805104752df61d783a107562df28c7c567231b18a4353518b804a03a485751898cca036c8998763057e461e4c888ad92d222b28c2c301022d460e3858732a3030a7c173517f8e02090a2cec59d0ca545f606480faa2f710ac1c85179829e06c24aec8dd12b908be10a803d056e08ba8bbc14f032545d60648116a2e7032407f425d8e4e0972354c117054a032416a46a78d52190435348db87c623ac46d5171889e1bf423a86730b6210f2108c1f9042145be0fe81f901f945b62bc87b092df261c4b7516b843e0a94017516986ea092a8b3c0210db14596224806f08f5458e449897392ce25ca8b0c057031d457e10e87230db1174e852884482ab05542e98580a2bb0284447c88f22b7261c4235159a14a25528abc8f9130a21128aac58f22a7263c48ec9831239454622784d5009a11ca8a7c011111a2614415514d87c6237c4cb88d2a297108421b5149888e11828a3c98511f1451610a822ea28701cc05d5141888e1b842508460a27f0ce43718041046144f637084a50e6544ee1d99139913226144664105829e063a080c101002a0412894d1290d2544de33884650a4944d634287f1104544962109124a267102c3b18818a263100432d867b225f1a54894c43b0a1f25244a588e6832f1a0c0cb45098a1218d42874197885220920c8c191002e065a061c21b00961bfc1aa82910481030606180130181447e03980c0a223015c2374831804a007c08a482f802220c441747538ea613e2875c0cd0a2603fa143c081050d225e3ee88230c921ec243fc98310fd0a1e22885e10e4a121a08dc42f104d0236379846c800f08741c3828704b50016030806300ba047c0028e4d1e66016c003408b8dc608ba002c11f00be018402e805b000a38f4764800785de046a002c127023e018402e805b000a022c72780070235022e002811f00c20174003805b02361e5472b4007800e391c1798f3c800f0bc41778e56800b049c045808d00c2017402d80050002001c7278f3505de0874394912d21da09647bb8387071e09dc3838f491e3e1b8c44b87331eae255c418888f04620cb419c833b1d2a3df40a780570b62064c0ed880e800f022c044808d023e018402e805b000e4444875912d0236394a888d1091e7143ae10e872905de394c261828321d644a2003c08b011a047c030805d00b64444003811b1c8d001e08f805b0e52046c00351118e0e022c046806100ba0b5c88f879b22223cea88fc2ef0e52016c003c00721fd43ae88f825a800f087426084b91ca2392c44b90eb000e39142818e3904ee395402a82cb0df608fa439c3c1101d20e621688208b5720e4439459b8b3616ac329512d843a1c7c1418258a25719c4294512988a2130c38e8484a24f015c0c95125880210ea891d10d119d24be4c28954906b20d44978604a243053c0da511f835a2d7a468c96711a14476227821b00b200ba88dc5770ca5446625e9106a22f4454399486d930e21b24b2c98512c944568868956a2271c0402c8470a2231b743a58733105b255441689650ef5443e49f88f4a21b261c447510b873e2d62884c4c3220f1c7487f510580aa0d6c0c948978e0e1b84002800121d61ccc06d895d045e20ee41d8896819f07f406740078b12001a881c2ed05d60fe2003c00700021b84383873321a2118a880c967125d12062288480a1ff114424150fd88a21ca424150fb8e4e096a87cc21d04b943de0a781aea13319bc84c50f58832083a487c90f132e2502879c18702ee00ba107c673041d43c633885b4a1df114424350dd83f24372876c21d0e52097242ac97b10a943ae38390d4a1d318bc84650db83f2436a873c997121d43960b788f310e3259c438496192f62582461c66d0a49210e42188c2a1c7261c47750e18e52096a492c9971249244e4418942907f20fc48948a9931a22a286fc98b128520f641e8928a1bb19d486dc4130421436647a893f112924b647789871259426e33a909aa1af22fc4c18884a1ab001c00086e108c2434e39990d191de261c4ab50cf917e260c4c750cda12a264a865c0f70421432610f822107f1431e1328f2aa18b2384441c98d1105219685984369083210443250c391c222f64c688bca183114c22a8652a17f0c741a350bd83f208340f580d1010e04b285dc5730b9d42e622887210102120a85bc32105470a8c20a83f8a16b07d43348202a167262c47050b1882e05f421e50af8422083420b81929917108420f8c8aa15b19a440b50ab830607ca854c6fd08e5429e44690a5930a226208cc119003a046a851c43711d3210c47448b7908622da4a7c82d129e1aea458c997116142860a7802ea13f15dc2db498b931a262a84ec3e70725426e0fc80f921331064108509788420ffc0fa843b01ae239c102909590822222849c1f501ae0814848c12f10c3220c4c68860887f19f434a420f83f205fc107443d83f2083a1e9c43f07a610f2847c1f50cba0ffc101508d816e07ca34cc4f50a451a5e34c86330d2d422e1d3841f0879) (ReplayFast.packedGroup 6 0x1ac8f9493b826e45f249cc06f2405022e10a808a840707d410149378cea432a116c215045908ce10a823284630854118420583ea0812103c1f5040d08060fa820088bb111c22e445f888e117a126c217049911ee224847a8493085c12448eb894a490a0a6c8eb0299222e475888a90cf23ac43348d592962352490c94b129124364a5892091bb252c486484f91ba213a41bc93f106d24c649f893091ff24fc47f4859927e2162485c969121524164b4890490c725a443149039306240a45fc983117d22964c188a49173263445c4833931a20ca484c98d1211235e4cb88d6918b265c462493592ce25f248bc97b122d214e4c38852863f261418f482b930a20aa3d3c96b0f4d1aee4a986ba8c7f24f431f4933926e18fa46cc9390c7d235e499863e91ab24ec31f48b9926a18fa1f1c8d907c521a646b83e2906723541f1431f91720c7a0a6c869029900464198010905720ac0084837906e00428fbc1f923ed4976390847e8d43182c35051db80de476a8d2c451234945fe10d917e845f1ba4117415588aa05523a9c4530ea544fe137913ea223113c888408d889e023284cc1f92131055e0fd8156855b087c1564259843a096212bc21d04ad13e622984f8841707e4105420d83f20832109c1f90425090e10d82428483086c120423d843608f211fc21b047d095610e825488df113c2374475889e11d2242c45109090cae110832a8b0311542c0423b843608ea856c40d215911c6227847088db113c236438f80fe0e3a4bcc72512f1001e03f8006a25b01ec8965135885a44d2876c08321d9444e2279112a4b71474238525987e60fbc1c952578aee178a88fc2810272447a92ac281027202f2929c29724a304fc05c5235894a48d2125c70d042e456412551cf829e473a927c6e111ea490a926c95710da05ba925c075043a0a041778258a49312fc87f52478bd624b4304523f852e04e405c520f80ee43ba8d5c63f07c648fc49d51a780d6085c90791a7235546ee25291baa48b04e48ea448788a2121a921c0432375490603b892f8e4243fa44cc70b113224bc8c150b7885642da444c88907c648fe4a588d8a47b0cb40c9523b80ea0a148f148a391ba228a8f8c26923e123e632185e29133085c224889911f2092c23d83690b7e06d2919c1e3009248ca1c1c38307f1118601f80db08c1470e02684d5073123d68e188f4a4731b7c39652378d0a046a91ac043227a43448dd489d84d22272919c075050202fa494c63f1252173a918c269014e45668ac8732a45f02e487dc015022d0e3e10e838f21f548b641788faa45708741c4872704ad096e10e825b04b20e0c881518b8cea462a8f1c21d23c5468639291a0a453250c48dc98d123546ee22386e12375438613f90e0a44f018439992152441487686284348b5b112490e459d8b5a1672231c44708c5489610b824aa3e3085c38691f0a4470484050425d80fe08741c7825ca1c308748705221806a072c051521f8cd61a7a90ec5c508f5486e31f89299252260c49b50e1870e438290cc07d21dd485e36f9182a3c71c9c8f1495d909e2574398521592ba213a909c8ef0145483e0a481c1034546be0f0920e8bb7177c2ed51a9810246ba4c0c5990ca525e622880810bc212124a8c06b235121e633885b68e1f1c74241c45100ee120a006c70f0e961f644bc8981130e23744a888790d7600340d1495f930e257a908c1e3241f012405f51d98de64762906c6830d4947662d391d891a7265c46983e2a41705240e092098b12010c0b75207882a0d928fcc5c5089247e2902c58d18a547e6133871723f2480e1b991daa403078c02480baa3ff114438e84cb090547f610e90e0a3731f648dc88a2a3f71fac1cb45bd83ae02fa2dcc5b90c8616f2239c44f08e547e68e6847aa3ef19cc10651f58c9e192c2f14875930a21d28f9c6af0d5647c61b9824aa3df0d441a583f8814f085c05351ed8e961d928f5c149034546be38e8451098e46ba896c2ef225947a616b8116a39b473447f451f8a3e145c32945db8bb6194a8f3c7dd0db146e646e89808fb71c4c22491b90b9223fc3ed893f12fd479610e825a92ef26144bb44878fd6121a8b4c0c9026e045a053c71522d102960528001014d478e1c4825aa3c3111c01c8462a243076489051d9889e47628adc2ab07f123be8ad88eea3bf00e42f551dd842e1c541bd824aa3b3015c8ec51db842e1c5c12540078e3e001a8ecc4d308e5475e178912ca3ab079c14b80c0913b0dcc19e913b1139474e00980230dfa169423951c58e1a0dcc44e9159238947462d3818ea39f0d5c0c951cd927e22828e5c8ff2387470c39651c98c96148a8e3c2cf0a4203fa8e2c6dd0e65470e49f895aa3830f1c18c517d859a08248be45eb888e1bac2c384628bd317a432485eaa1fb020c87e51bf8c2246f62bb85e6a377162423151518dfa16948a850a9889e42a28dcc7130b9211ea8dbd18300c646d64ad91b38146213649f884c8733077c03980be872f0e5c1f68398a363011c09a9172a27f085489f489d842e46aa42ec10d113a25ec42e51af8bb212128d6c013036146ae386806b049511fe228847ea353085c0a481bf06e6092c0d191a7913e21de4b38876a34b01f424143678fca1f9c0d9436386ce0f9c1b146a18cd61a0435050e1810643828d1c17f0ce616da8d0c5d708fd)) (q (ReplayFast.packedGroup 6 0x185c351539983060d829cbc99312421a3a9cac425077a110a9c9c72508fd4e460af8202a71f433c1a3538d8d064df29c5c18908794e2648e858ea70f1a0430a86a2a70b19bc7ed5383863a234a9bdc68126f54e069bb8506a6ff100c32f80dd02ce081a9bec61f0cd61a8a9bdc60b0d454de638f8256916f22dc48a53779216221a9bac72509054dce46e8992a6e31bfc11e536f89f2194a9b6c9911216142a9b5c0ef042121f6441887ca6d3015411d53678dea08f29b2c66f21b54d8e3378210a6c30204240535f80c2126c38b80a322ae11ea9aec1d722f14d6e37a9359809608fa92fc4cb24bd4d5e988833b22454d560e492ed111e02929a9c3712691428603c90a0a6a31c5c124415182a20caa3aac75507f116a62d49104a69f15cc2c7534d8dc600dc4238845221a429404582312532100c14f934a800b028c00280a4a6971c340309299244a0c742119349906622cc173534780fa24ba909d2130bd546ee01a922111de46ea941c58d25050bd603d82f4a68b1c343995343865a08c289ec70d22794d0646988a7057d4cfe01a84a725990686422887506e6068299ec4bb08e54ca6380932885270154149523d8dde48f299dc04f089e16c4017847501d2065285bc70100b242da99cc0550dfe0d6c1205337924e172a99ac05308dd49e625d9278a6671c0402c8474a6631c2c24e80370dc64c923aac75505594cbe01c80a2a5232134948522380660174911532d8bb212ec849532b85160d54120532980b211ca993c0330e0e049c992c95d01414c8e28885190bab17542e88652a55f4abc118532185de45a298fc1cf01494c762d39110a6371bcc2678966a6330164965526380ae498a4b3c05312cd236648588d8a59709f496552f98de64be2149c2930dea4c5e1a98240a62b020c88c531186764c42989c6ef22914c0e38e9302a6231bb411852538dde494a987c30f16194c3627a8756a247448c1d952afa55e05ba985c71104914c261cb837318b14c1e041825aa60b1c44030812505be02842e98248a607130c8d25301827a045a97fc07f25954bf697d825b0d7a090411f83490586440c1fc838504a94bee163834f04754be625e8470a5ef1ca412c52f585860fe2168c34f05a14bce03a80bea287077c8a152f1a1a64522977c071026a032477352ed80860ce411852eb89be012c14a8398a5d301ac1b99224a5cf247449952e58dfe0902969c045091e4b4c11852e3a56e255a94ed29d01794b86190842b07294b7e32085e6a5bb1af487f52db81e6149a0abc1a702ad4b6603981dd017d4b5e14a804b00ea4b2a96ac6f5047d4b4e886895723054b4602286ef259a0ce4967c8f7107608c2966c58908c50b46168823aa1b31bbc8a290d908c54b2e38f86f5216f479412c8241216e08fa964c70104814b1e380823ea58b0b2411f52c3838220d603685c5106a23f2916c149018e00ec91652c180e6077405c522d889248b403652bf809608ea95ec70d257744fc3719116a57301d414080b8a56f443411852b580ee132c05e52b380ee47fa958d10d12ae1cba957c87111254ab602684d701794aae0be8417255319d421e51b1808a1b8c398895721c644348a4914509f60abc8d8529b8dc61cca91ec04508c608c42c1923ca5331c341358248a51720cc46383808a5b018413592208a4f149c322852ca3d3429477391db004a4a2a8bec04325353b9e38b806f214a47a412442f585ea45f2772cee50b8a3b9a8a0cfc5242d26064ab90e30a9245022d1c5a3130106860a481bf034116b6370929880db01b42d652a78d2622e44a152a5829e449a951c72704b14a86194916ca53f0aac36c47d98b8e1f6294ec62f01713b8e2d8847481971d5406582ac8e6f1cdc771492d89fa4502304c609125a117a94dc58908bd47e68fc8e44a52f1b7439651f9a3f24a5c722529991ea485a8f8c06b23e14a5e03b8f1f0a6643bc3908f26a4a3011c928529591ae2202213c42708854a4e4ab86aaa523256c355528f8dc2092a946d0e312ae44f2945c36903694a260e68f20a50f05e40ab52858dbe1cca90bc03f242d4a0e3758462a50330d493fc19d183949f60ce847aa4f725548529224a4f3169c23952778de611c293ac64b0d493f6e209843c9dcf17247ed4ee59dca170c7735267a4ce3c72939c28900ea02f2938c675041949be338926d8b6a49ae32785249fa30a0403a91888e6f17142e38fd08e6b245c47846ab8e6e1aac39a51f9a3f23c7a934c075050202f2933cf210b8a3b1a932c26918cd332e2e28ccaa4c716c4854526180ee120292fc077132d496e2a58b0ea4ab13dc067525389fe4522921c5311c89434672281231bd53f1686892309f833f147e684a11f8148fe91886e10086255c8718462a4631b84398521789fe4502901c8110f52203a8fcc5311e393f1624a848b1f8947ce071802ea38b19bc10650afa15e3f2c24a8fd4a36f19242db518985e245f639182589f8745f47e5848b1f8545f624f84931f8144c63709182a1971b74397401190e20042857c4ab09263f32849c7290909265e38e848484b709fc12d498d893a46da4c3c829226126160fc90ae930710248494461888e11824bec70d24611f6e03687da92f701bc8fc496b84d247124b4c40b2311259e227925a92a701ec92a494b808e494a4a4c071247d24fe24c9216927b) (ReplayFast.packedGroup 6 0xcc002513d84d244f2296c4b10a59494e1389330a38f00f492950d9808a436218fc043259907de02991c6829b07dc0a6421984320c7a44ec1bf113951462049450a9af189ca6b54d3881a534a990c07b264153ce09e9498a6270114989535180de4d42a34c08128d103b633080eca3bf129c8ef528380864a0a3d7c1d90f5d4d76039935ca7b7102c9ed536b88324daa9c5c673271549e602b927885a3014416852fb85164bea996c0812659468622891a09277013c49d493783f224daa78c413041d090e37d82429dc71bf477152c780b24b1a9adc29526b5424e0419092a2ff01648bf54518cce5142a77c667243a51420c3c187042553b64749124a9d719840b0840d04054676341919ca9d319b42b0869ea9cf0ff421a543b88da19d4a1d54e58cc650daa66c6672999538e0c487c90b6d538607893f8a9bf1f9c1ca54dd8cf619743494011818e00ec00854db8be242eaa6cc4ef0cbe18faa6bc6410c924eb63e493aca9ab143c34a54d38cd20812720c5c31c8153463f2880aa99f19d410854cd81b20812a65c42f0f0a20828f3c7e323cd53261ee841f298e10d21f1c41f053e10d41f194c786d60b82169c04b051a4fda121c05105a6090aa62c0390dc2263438586e1230600e44ab895521c6451c23185f528dd530e3a5877aa98300dc371898ca533018494c523da1c6443491e4ee380ae3b8aa5fc4d70e1d52f602286ef08c54a3e134928ea97701cc0a781d70369473603691cd25d139be24d84b11cdd52e61a08230a8e31be4a3854b78c32203aa5ac01321fd51ae8ac8248a6ab0dcc12552cf8dde01149418341259d451602286ef228946ce13e94a0a2cf008c8b344cf899e51aa573cae7039246cc44a52ed8dde4d52573c6ef25d92b5ea5a8ad702c22b9aa5ac16702ca2b3aa59c88d10ea068aa58c6e1268952be3709148a95b12e4a3554a180a25282a55c05527ed52a602c93f6a94f04740a251d180ae4742a52c1ad03d9528e0eb80b8a9431bec169823ea93f063c1b253f785964fdaa4ec8ef24414cae37f932a832b16c40ca52af8dda0d04957484990aa2122447c88f227d526e8539144a2bb45748a2549985e60462a4bc65103f2191c0fe810101f6014c291549584c602828a0c711094209948a054938c56185c23f54918026047239ac7352291523e36e826b0e6152363c7948b8c9a0fc441254898cd2103440c54878ad6046297bc08325ed4c9e25786e304e24c9aa42c8ad11c947460fd81f923a1520e4148d08802300440b7548191a62502a3fc7e50bc525ee24d897aa8fb07142e2935ea8cf1be402684d128cd44c62479130a8f70f04a00543182ca50c2a3cc4bf268d117e38584952281056e871882f02b6117aa12c055284951de2df946ea8eb03745885473908e0272a38c4cd0a361694236533180c64cc2a37c06308f506561ad8194a8db113c22884e6a8d71be4a33546983f617640d854678a3611c2a32c4a12281518e13381cf014551863638772a8b7516c117545f898224baa2ec05f037a0272a2dc895109a0012a2cc5bf06d247ae02f81bd23d5515e38f8258a8ab485491854538e52020c85b545181ba0812a27c7670eda1b629bbc5470cb2037410293772891513632e9390a84b0d6ca12544b889e114c29154498cb24f3a495c83f1255511e32e9436a88b1974a1b89130d25510e2a7867d28831974a1b943f92261a52433c867129950f604c8132a8771bf4931847301ee084a160c64f0c96179a15ec2c107aa0af2a1cc611282d50de20480d7040941268198db709224122a1ac48b09463632a19c4a30942373a822d0391b4a12bc82254318cc21ee440d9153285950be30a939ca85b15cc2fa8592a6db19949b693daa85705f41b1542987fa5072a13cd791fbe09ac7da54258dfe090aa11c7e50e8a203aa10c42f283f1f943428822a7f305fc8fb5397882e4fe2899c659272e44caa0ec29f057d506e2b988d6a8331e14a0a54018fe25002a0bc17f0b6950562178824a82719bc858541181e20832a03c429280d503e45882e0a81b1c9c12b540b853e25a2a04c7b9068d4f761e693dca80f103c1e18442a80b01ec12a540381ba0afa9e3d3c7131d50060d68394a7ff158c35353fd917e0d129fdc0d105714fe60be820aa7ef1bec11f53f585ce22dc29f537f88124dfc3dc888b132a4f6a9f9c29f26814fc60a987ad0b011ebe1c3807f21ed05463d78150a7df103c22153ed91a6229c15d53eb878a110a9f4c07f04a94f9e37d823ca7cb1f9c41153e3848e0b82867d0cf06894f869ed90cd040d4f7e2b0866d24194dee335937aa7bb104c221490d915e425410348c191620b9a45dc0f121b918ee1a388bb1182234c486863b0b254f6e3b1866510354f6634186a2a7af199489953d5917e22aa9e9c78523314f461eb8346a79f13bc28553cd8c5a1a9a9e5c66f27931a0c2b686a4a78f24742c953c5906e1aea9e1c76f0ed21b629e0c3ab22954efe30f939ca77b158c9b740ed880e1ee440b40e581da03929ddc62d27390396072802ea7730c841b053b78c9614a29dac6f908e54ece2008865102d10de21b93b1a16620629d7c4ef0a094eb60c185b6a71f101c9c78816a7571bf423853a98e46095a9d3c66f08794e8e20c93a2a74b222c49153a38cde4daa9d0c17d06c14e7e123837ea73b15b4353539b8d02))) (q (q (ReplayFast.packedGroup 6 0x513c8b3844f003611443bd42198cca1d8ca83414b85fa532c3f18785282a19343258641246e10bca9487430802052c31794d710221ecc3e382190542105c0be90c904260bdc3cd9525241e148423a42f78f3e157456183f70eae1b62150c2a12a4a483c3cf844f08ea1d64a27881b0cd227ea150c55d187908669ed8bfa82970c0417e94cb0fc61e14a0a86412332546c91b842f2a521d0c16b840109120d9c5fd8ac71022188c0a5821910260a841b687670eda459c8f287ef2a560fa417b8115004e00a4a2747ef8eda1d9c8b3822107e6513c17b802902290db65c88cb7199a0e9ca9842a18f3e157426d8b9118d202546b242199f263e8410c881b0cc2310210cc707298651720a5c30105fa0b5c200848909f64f6c3b180db0fde052c3cd821906be105c08085491be9086616994a1295252ac416414b9e9e3e6476b8f8f05421c1c36f872d06da1e940a5821912a91fbe18082fd05ae122418d832305421e6c67d83632a2a063c009804900ae1fbaa8ac3f307ce0844a8a801d0192479417b4cfb869a0b4ca5094a9105b344c6fc8dfd1bce37c46f782730e0e163491f42a19f3233ec7c793410e0e1b7c39682a110592b1e3a187b30f921fd49ed8c3d0aba483c3cf844f0eb2513c40d8661158d54f62108c0aaa770e9c65b553988ce483a1fbc3f307d20fdc94f5537804e087408a82f6aa6b0fcc1f4835eaa6705cc0175531833a3b2aa97c3250f6154b601a81c904e62632a95c35f06c2015411f4a7794ee29e436c5529864a1f0444b52378fca48daa93c323005d548e3e38808a383188c408434b869630ba37cc67108ca53fc2d946a9853e102c332876301b653dc45788dd279d0d2e60c86a906961be48e0550b8cea084a37cc7850df21d9c3b6855d0f320c04a0a94cb0d0a0f243ee87e30ffa459ca9280b92a4547be0c1950a8df31e14217879b0f325054a6586490c82193434287f70fc61ff490786f90ee61d44a92847523de16daa92d20f00260134a91d0ef09d1548642088e686973064354834b2381525e3238651292e14a23f7d0ef09c91fb621787ef0fda4a7aa8fcf771e3e099479a551d9c8e39141328e52aa2b10f4a8a821086971e14217834b28294a7e864929f07f10d2e200839d07721d0c3cf855d0696546c21a88e111062ea4a7d94cd190d546e20f8c24869719343208417087a08441a5804f07f20aa407f551980a24b52a8bc0952a1151b6210946caa2b013c07f5513a18a0f4aa88c2711e3d1aa63548c2e8ed3091c72346a98d521da43b7878f05961e6c3cc82fd0612523408c89652a2210b45f48e451ca609c41328d272a1e391aa88c415104243243fe92f523cd51b620f8c8ca5eb113c22884e09a03258444849658212302a3bdc0b909c91aa6244874305fa1aa4680879f290e3e7c7cb8fa51cba1c1ca2e874b12aa2594084877a9a031d0c17e83b9078e1e549d48f811f2e3d0c5f4949904ca397479681230592380a354c74305fa0ee41e386a90aba1e7c3be87811a02204c1dc83c727520f242008415073a426c5f494992a2a1f1c3e083551006459c97a83ef083a0b5421a80d112962384a3688830db2534c4fd52f587720f1c9d495150fee544432688228d530f1c3a182fd0d524bd43cf8be9290e3e3c7cc8e552a2648ac79d853904d63dac2628d64aa273e642a183c908020e74410881f07de1074320843511c2239444188632a26201c26085391ed54bd617e83b9078e1e54680d3a91ef23cec7c78be92932099472a8f2502460b246fd46a990261aa41f8864d10461fdc68046a9878e1d0c17e8401073a1224354879f290e2fa497a83ef083a10d447088e51106218ca8b87f724563e4c7d08e591e7e1c1ca2e82df298725544b294c2aa2f150c1e4881f0c82544c4038fa11cb2130429c8f6eaa2710541aa835705aa10f406894d3026602545a052f5878e4bd441087f724563cfc7c982651e511aa63a182fd0efa1e043ca86a8a5eb10541a492f48d530ee41e393a90d525264a8a87f72a260fbca8855159e7e54547be551387920f1c20a87c90f8e1f041aa880322ce0b5492884eb00a611d2a88c3b9078e4ea420a90c910461a14a8895131e7e54567c98e5904ca048c79482c91bfd544e3e387c11006459c36c90ef089e1382a88cf771e6a3df4135826506aa47e46af46a9878e10546258c690a9204247be8e4f0f8e1f041aa91670d511eb63d686d8a41f13ac90784e0aa1f01d412a550d88ca148aa85c4650c4a16e2a84c1090a9204c2a83c0db279f15249e754f78ec653da153c2a72619541685681590f6616e2a0bc625282d1e1e3c3930c92d310049eb8969132a0f64a81c8e9087554064569428a58b0144962538b882e4e2aa7fc64f0a4553f60c185b8a9f719a4a1b54f987620f4a129c6d90fd2094c1c947e98fc21fa436c54f781b60afaa7ac2bf0a16538e46e88ae8f07105c21e477f8efe1e0c36c41a180d6068299dc6fd26754bf613c92fca98b123ca6251cd8e2e4732a47c70d291d4dde2049376a8c70184a31545b807a516a8ddc4a523754c1e3949306a5a71bbc96952ff84fa4bfa947c4a5251d462e00a918aa8771bf4a1d54db8ce6538aa5cc67b29b551763839296a8931bb4a5c5401885a5002a18c407286150e62bb9438a743151ca245391806a5172998c41727414b362029390800b) (ReplayFast.packedGroup 6 0xcb408f811b192231fc33494b719760424a9f559789fa4c4aacac40b27b6461ca7b5593a11a0ae2ac8c61b101d361606b956c9afb103caa94d6f9afa35bc1378d84ab1f07d4444558d8f022082a6bc77d29ad55a6ab48d591e5e09ac7a6558b83e607a430d81b8ab13152443e55878e4e2022ac1d0c5087121f6084812e83ab21f40ea55718cc6560aaa6d571008e5532ac2c66307fe560e0b08202ab030994797557f803600b40c7557d881a5332abdc40d216955e62be87df0f8254ba1bacf4306ea3d4aabbc61b0bd155d62478da6aabb0344aae55738212396aab8c047017155be02380baaa8b55146c4556782c2559a87dc07121f602f2ab6d4d310c204a2ab5d56b04da099c78b556b9aae09846aa5569aad209a41338d62aad33ce41398d56aacf4e94a165537861a54daab2c34d07f148be038922eaa6f54dc61755498c365522ab1c8131e7d55867f68d8904da3edaaafc26f1e2d557684a94d2aab70c84aacc7e70725555e3a4829caaab025c65d55538852110aaa8d3a9281a2082aa7c07523c9553600e80fcaa6f10c4a9b487b918a21ea85dc5f52175552e332850110315526a0690ed04aa01fc2f45547812a025c63355459af609946e75543878e3d4aaa0c2e107ba0df2a9bc2fd023e046c184832d13f62fa4060811912ca54c46934b8197020ec41d38c5c97032e041d28b62aa63025404c8b8aa2c7458c3de551596820e9c5e2550b8802205aa83c11f0232259472e54d78ece4c32a63c7c903060d8aa42c62f08f950f63a184e8a82b5214a145331a43a533267dc11f19f533761ff94cc82370f2408d447d8e9220421bfc1ab08fa17a208dd4c719ba0dfca0a878506020c84998841702fa0d7437f811b003608faa0ac37f298e047c196814b02fa5052284c55308b21422a0ac41708020c043c294150c82084c068951b184a2fa4a1e83a510c6239421a543d986e2fa42a6943ca98f0dfc9e98cdd06fe0c04200951b2a62220c4708c25086a0e945f454018c5e07ba9fdc22306c54ede1109526a4cb4334a694d2b8c824eda66ec2fd06fd336e20a82370f8e0d7a646c11f063129de03880bc87c710044408883212a22c447083e281f303e4a85437f823e0dfc196814b14ee04644b287810642500423f8cda94ef302c1bf8d2b023e51b43c0832d029629dc20b817d184a3374646861b0f26203a646c965191933764b287e5191b323466e4a77823e04644b2946d0f021df43ba832d02961e543c9878f1cba393c7298e55102639643e387c114ee459c14f90ff05ce3934459849511065452695c37f0f02047c196814b1a560c84a00847f12ca046466dccdb1c9934ae695837e9cc3091c7304d2b823e04644b2832d0296392418487950f264ea47278e531c8e1534932437fa3320dfa646c8e11a5623921bfc965023e0cb40a594d7191a0dfc6124e6f84464fec109437f82fa105c1bf8821103e0fb4320835d0426088c0688c0b080239ba695c90910c634aa737cbfb186e0a7c2a682b91cd304bc42088ae86ff51b41bf8c0b0fca1f8c0be841719bb047c08c847f19ba217c4838d2b986e2fec2a68219025e30f4068950a99bb100445894c917f6336c14f8cdd11a50dfe60587e50fc6238446f88c511621f3ca3684012a0e1d1408f811908fe0dfc5fd8cdb053e3374a63883299b730dc23c8c4286ff1f3c0be84171cd2336c1bf883306364cc41ae87f5051a30dc7338e6f1a553236a6b811f2a6e323463e8bc5295219a44c187590a861e7c3a28318aa6f047c196814b29ae54dc6388c93177619a4a9fc54d130554dea3695372a7e2204a98553f880222c45d494c903ea234c14f8bfaaa6f2384441953197f653ec5d44ccd999a31f2a92c54d08f214f2a8acbd129f63212a6bc11f12ca535aa83cbe9184a2b1e46288b1048e0e9456354d7984a046472483a506122fa2a61c7b31e9f18442bb91a286ff0f7416c837e9e1719a42068f4f04051d063a087c710191fb68018f0b06e6407a3bdc743101d046e19081f9082e05f4998835d0dfe1fb411f811b00a21deaa5bc14b185d3d3e86690ac82970d2c60c814b0fde3d3c4fd54a981ae53eca07d429211b22b44434f4f9e9e1d0c3178811101e0c6405b908d03e2509412e829c9e9f25941848cfb0e8618bc40787e31e9d3e862ae87710f3d3d3e12b81191c8e394c1348be899f704644b28e48999b53ec5e24ac7a73e0f7417049fb829630641a587ef0912259408c8e490e86394c4fd825f0d5625548528ac71c7a47c472390ed04ee0a047268e451a4e070ca604ac783660d9ca5b49fb9ca639244fd8e5b101e18640d98e3d06ee2e041d88c5c93f71f8c1b382571c7a391c1b9826918b91dbe20a876f046e0b52416c07f04b120562109125053e503c46f417582ea061401747ef885a0c843a1952923321f9ca91880f226a1df43c08393072a18bc8b3915f005a06c23bdc64104250db6862843a85ef119429342a1a58e16e20a5c785085e10041a58c190e8654a491b94152996192c3f182fd06020db40a58bfb12d20a8431788110f661f1c40a875905ed0db618082fd29961f8c3c294150c9648dc21795290e8626444858bfb04320a8431794d710221f1c17b879b2a4a483c227847507ee1d9ca2791672a6d0bde3cf82f70aba2afa150c7e323321d0c1b38a3906da15743cf87670eda)) (q (ReplayFast.packedGroup 6 0x2e5ab02c47100321b62b01cc29250f2fc4a288b9e86470c8c94356018df64d620abc32302ad518635e9460a7df4fbc78c55ffa58e16d41ad85b2aa673cec7c782651e4940161f288269fd30124a9980be9fab0e7421c4fbb9c923d240918dee9f633ec47dd8df50242357a7ddc123024a344a7d9c077009602f27d8ce4f1bae049c6934d8381b6035c5d14d7780d64d526b7cd771f5a360c13282711add3eb66bb827304d235ba6c1cd7104d63eb26bbcd771b0609841368d6e9b073fa41318d909aef3eec7d982671aed35d67ea8d7504ca09c46c14d759aea09ac7d84fd59faa37041319004abfb10844fd55fb8d921602afcc9252a6d57de20b81f92a4f4324a9383f8abeb1ecc4fdc40113f6542aaf9c0f1299d57c65ec83a517fd502e57c8c2928162fc24a8c71112a157be211939e96130ec41d38b08aa6f19ec2e5536d8ec6102c9b647bf8f7e54daaf6d451218a2592af5c29f05c557a696393e72bcf464429355e5a3224da410553d5a7aa0d0a3aac755184950e6339943895cf00e457355dd8ce60842aa9c4132aa5576eacd95db0db156764098ed6a9535774ace4755a9522d5a193c025064e1d5264dcc9b18ba31541cf8c60abc719cc2da55e181ea05ec10555df802a004c08a55dd804a007c08947ada1821eb432955dba2ce00a408955d9844200ac01081b107350cae19583f8abaf0f3c0f855d5844a31820f4c2552a1e01fc0f455d383ea2ea2ae6c67502f65732859d0b3229503e620c80f8830f19cc20c80f5030d36de1328db6ab77057cadd55d1844a3cb2ab6c31d2ad9573e46f8964ab9b03dc10655cb88022062ae4c7df0afa178aae3c165285920ce14f84031065571626d9200ab4f101c40d434787460d1a85ad5a7216956a63e295a8aadb1014ab695a4ab37009c0108112a7fb1f949fe438187460e0231cc2e727ea22cc31c8832a707108c9c15409880a057cacd92cca37f1fc48df50d7880a569486b9408ab870ca41c955c1863a0d12adfcdfd1be614bc6fa55bd8eb21ecc40d55aba16a42b40ac95aaa1870c741cf90c2ab7705945ea55b9ab4a433407655b7875a560c96655b5a4b2428aad9c4ef0a9214faab6c1672ad94ff630791bc85670acc4694869a7fa21a29e7c667279d56c61f3839486630cc415c55ab8f66564a3c1c7831109496620695aaa2db1bd412042eb86521efc8b642e985d64962172c2e907b20b92ad7c7eb035a47ec97b957685ef157417b55ada876193c89b55ab9106262c85a833d215956a62348702a813059ca0455a7868242b2ad2c4050cc6059c10155a3883e10e2ad0c0490319567e1389022a5930164964559b910a22fc1a150c3886a430c1a2558781a2149aac0c627101d326eac08c9b075632c2ac0c3a1074a3272ab6d0d7068d555600b801f017154de3e286d8a96f009c00c80fca7df56047a64ccd88aa113c2d94ccb82c234ba638c013031d2e4600e801301fd0d2e0239268829718bc275411b82964f4c08d8ccd27164fbc5c8814b065a047c1e3878518e20d2c91b94cb018206cc31887fb2726358c6ae8d451ac212646654ccd87922e4208dd3ef17220e74a9b811b18fa32c4666951b17174314a73411b97224fbc08d814b065a047c1e3842f0f0a31c41a5941f104203040d987fd0ff64e4c6a28d611ac63574a54849917154fbe1e28b91aaaa4fbc196811f296e052c180811f170203045c88d58aaab4fbc08dc11b185d4fbe0a5842f27dd551e0d98eca97032e046588b8707523182a9fc3a91d9554ee1348d88aa63107c21a550788ae1432a64d2c70a4d52a60ce8c42a87b18342bb943b88ca43c2a14c7392b0d4f96317943c84a70c843e387c104a5446e2bb860d0ce211942d950978ce2446a67dcd631aae09946aa4cd5a56208c2638c11f06962e46a98954716c5052e0a58b91078e047ca9b831897230f140a5496587fa10ea3c1c87f03a11d8655f8ac3005d10ce3e4867329510f8e21693e48297425ca9f83e3082e2e4433a87830422034467d8c712a0e10cc08f9507065a052c605829f2a6e0c6412f8965023233549c5953d082e1d147298761285239549a088a711521e3c45888e123325324612476190261d8472c943b284a392c722804525a608c4726910d21fa255c723870d0e5d2e4684b953f18e2047c08d832d0296555408c896519f615bc3c78e4f23321524a9d8b90aaab047c08c89651caa1d8c61e553fa12e30ba8c3c40b057e461c40d54a98312564a84bc3e3082e554a6ffc0db0ec60af26bec55d0f3d24ee14f959487c72ea43348d7d181610841ff81f507c631c406b829f29f652a484b959b11a6221c409831b115a37fcab682b904460d8c49d81091cb135f6a9b832d2a7e35f46488c7f01ae53ec084888710c6047c09494b72aa9567603c81aeab37102444088a704024fee9fd82b8aadb10241af836104460564ab65599853e0ae2ac9c60f213d55b6ac98200a7f705649fd553fa80e30baa8ac62f0e8620421f1c3e3023e35f41968bcd02362d04a5b8bd112ca1f245ea86012a2a507c08c86311ca15456216951519f527ee859843a87c735f4a9f89fb18e20a7c06b811f12ca07d419694fb296e55b444088b12aaa10841f182e7184a1dd48cc5555aaaa2e1a638d53717f527eea9f9537065a047c6488b7318e227ec06b8c93012e2594ab6553faa6e) (q (ReplayFast.packedGroup 6 0x4b1a005c96d12e2253c42a800b01c14216041945ea0ef017c0e18eb6a0cf1aac90a8eb6a0c700e4496424386b6090a820c6e10952478280fc0510592402609b91729ffb1b744c6419580b206527eec033024e028223dc70d00c225544ad90a5228e21348ed847b033a3ada7e9c70d25093c0e28191489d6f12a49974dd58bb24d826e4c1cd0c093696372858709fa117239ac4fd0dce1cd42ac4d8980ea012c13d80bc9aa71a742ea4c458dfa427a52dc3c5084d292637a828f059608f249ec74b056e1d92467c67124d616ea466c70d28d51fb667d827104d63c5a3f4c1610f0655c23efc42910451c6e01c86e708c51ac613091cc8b7b01cc02485bc87670dcc1d988cd0d62429449e46b1919e23344b790a52cd500463a280108bbf0adc16f8a5a8a43177c9c942ab8d621ef2079d13b23b50046244873d0fe61c6c3fc80110036004c00c80f300ae0134290965304b247943d087e90f2e1e44155930d0eae58c404645218ff259bc00880f300ae01343f987fb00b2004c38d82a10f3a14841b184890f4211dc4bc848503de1fac5ac8b5b203e59842568dd5067635ea3d0c7a10fbe416424b906e8fbf126c25690508f4337246df84931b6514862908dc9039a350a290c1cf03923b0a150d56104ce09846bd40f38022004c38d84890ff21e7487f82a120a240bc24f905880231fe400880f30f3a14846d28dc9093e36fa290c521095a129c81c4521a082128c83740f38ff21fcc39e966f002203cc244847308e219c42908dc9210a416498a897920123c4413381c306e61e643d085430fbe59c47ee803726ad148624487f92cde00440798521095a073c3d0c73d08e611c4338966f0ff61fcc3ce879920a241dc3ef8979262a59c43f690032c8a3c7c13393568a431cf423984710ce259bc3f98dd51b664c544bc8d891aa6071c03583730f3a1e643c987df1ba659c43888d7b067609841d99139244903ce079849309361e746df40f39b92125cb3e40118ff20044079879d05430a84820848b20dd0a8623b84932cd908b6078852681e700443fc80f3205e416424f879d2cd903ce38d84890905004639e848908e611c4338967b01e600442b2830f045a1e643ef422d8fe6419c39e871b08e200442b28473089e59bc9ad8fd3045a09847fe80752cf108b619d86ed1c4e00f433885832622224c4b987bd0f4208b4a6380bf0042459ca2784f50a5108b65228c45289e0adc83140118e7a11c4239966f0fe64ad493992ad018229dc7fe8e7320ce389c02d807303763c0c1b9801126b63f4c01e826126ad0046b378373042e389c338873d0fe61fe43b8801104c23f4c8b6879d2ced00460dd9067002209047e9803d26ad00460dd8583065a10540c193991d6e29240a4801081e759ec07996711fa503ce244967b2cfe1cf423885212cde1fcc15082af01e64ad493992ad01823ff4833906300e606ec372833b1e0608b41b9912285431224b3d967f26361cf4239966f0fe61fe409f92b50182419c82882a1067615345835681948e292c1cf8a44acff59bc09f967e9fa752fc7e9567fa56a49cc7fe82612ce23f4ab3dc7f92cf61e7483787930a5e420ab3ec79d20dd59ee249879d1f0159e618292a2acef14a432793acaceb0a6c06056738e8a4ab23efc73d0e3614a49c9910709ea1f7c8b35519851e5462a4ac037292959c616492c6aa330b24a8c566f8ff63d4a8b2c71722c959b681c848d20a159ae3de86b125d159a622c8590accf3c6479782631ab1599615b8d6486db0db484756638cda4f62b30d05912f247f478883732011597e33585b2acbb09846c0565b8c9e19142d95659acb235e46c982611b0d5966b2c826d04ce3ed2b2ccfbd04c63faab2bc2471e85595633885b2a03f3c7c83b833b203d594e84987eb23f9491e2c392469fb33f644098fdc98e3007c638565192261a42b27d2290d21427e335860b213d59361e69514a7330c841db9398ac9710bc41056498e3a11fa9e3c0ed0f724f1a101c4050405591e03d9456aab70ee4aad5485879e52123f7c3b90fdd505e3399416a98309c4a60518b83f2462a1a5c13f06951e1e1558786a8930104a24544d880a5132b22c0371e3d4d2e135934aa69b09ac9a6489980de22620adc44702b547a603c91e8a45b01a49165643946617e44de417387fe05cab20c35f24c60d72b1fc40b102d58f620482048543060c3e482a1298d58ee1f28394ac7318bc30d8484a98f0f24a634173ab0608120abc17302ad433686693d6ac6f17c4615563580a611c2b0ac4af16192cbeb0a8adb0bf22cba7ffc27104c63ffab19cd8b091e363280dd0150922406ab0cd61d1b3658646e056318c9e19142db562f87da0f941af562d82fa07cab15c50f07a558a6012801701fd589e0a9818eac4b18bc274562389ca113c23386d8ac2b180cb0a43238af60c8ab10c1cf16bd54467bb95111abd587e1ff8204ac3b585c81d849120a5586eb0b8d9b2c33123c6d45617893a12a481356158bee2b820abc57f02ad584e9eb8af0ac23444c23691110dfa0d8a378c6f10dea0d7a660c6f308e52e165c28b830bf233025c2c5ff0be22e12b07d0df102d53be20494eea76f2b442ff8afe830b105c0c28053041505d620b93b706c20d7c10d8174ac1b086c10e829cac17357c7bb8f6524a63c7ab04caf115c6514457e560781b2) (ReplayFast.packedGroup 6 0x6c0118375136924a6244801b004626d405e8143136a113c6cd813f0f261e646da82b71251370629c8e749b6b38a42458e1a9b3711442278fc31e3d34266849031091e41a2684c495091640ea666d06d091640fa566c19d146d2b26b0e849b0962129c8144a5b891a12646ce49d98d0a52224dac44f13b2296c24d848d136a12643ce8d9c957b12946d54a5b93b226d452d8451089e12c4253879d2051296e228844f13b226d46cb84a50f3a36aa4ecc9d914b6113c228879d2c392a5e7ac8f670922358252dc451089e586c6e0879d13b3114422789d91b3636a42458db493b3114422789d9092e128c81349d988a2113c8188491208d1836228844f0e8618bc05984e68ab714bc7d144458cda512a006c55b001a493c2288f7314b612343068f8c801b156c24484510046006c2278abd001a11147aa8f571eb612746ad8375089e11142288f550ab62af40068f5b0932276434b8943110655ec24e8d5b1eb212247ab898b215a2a5c0f38f4503be3b3444e82811e612a5e011801b15992766222844f08a23d542ad8abd001a3d6c24e8d5b1eae27640a18a9693b3111422784511eaa156c55e800d1eb612647ac849d1ab607fc19695b9159233344ec8e90999b00b400d81e3031927660af862713b111162ad8445091e2af40068f96959b050c05d444588a23dca1bac143017900362288f73249e12242228023003612442468f811f1a35b400887ff100a3eac7d48f530dd61e8c1ba87910f2e02f405f83991f4a3e7c09d81bb1dbe397403283770b9200321bacf5304be0a541448f2d1e860dd402291db214e4c4255eca5b0ab52ade228844f156e3d5424a8f5a956f122c2508f6894b711442278f6309163dca4dcc1611d2d26d64da8451089e26e24e8c4a92ae926e64dc8d97092636624dcc49f091a369a4dac4a71b891d8686694508c3b4e04abe45c1881e296a2adca2513a2493c55e85c10ab62b24adc9683152e1d8430e8ac903fe1144016801b089e138c05989d9031e058475c47618b822af42ad89d1144a07fc30e87611d2a18bcabf47619592058431789d88c3b2af42ad85c1159256e454b856b1449156e4e8855b0c1b34247c0455b944a156c2b486a68ab728942ad85c1249e27440ff801b005203f47c69683156e26d406c85671be9170651285c10c3a597a2e0ca250c462af430686410b825224566460d889e1154b4645c18ec2183455e920f0b811d86227845521e25a2c66645c1937219a40ff81f508a200b4011801b00521d8407e957d01b213bc4408e330b82389a907ca250ad616fc51286cb089e1d0c90745c18b82235a306cabd0cf21834b2f926b2913114422a947e8c1b2af4512860d0c3a49ae33f8acc957b2744334843f24d62af4512844f1286220c4c594d3291203443ac855d0a4d49ae927926b1286220c4c594d30a065222935c9d10cd210fa55ec9d10cd249ac34a8679157949ae9278a25089e250cb47926b156d2af622884550d2e1a542f7867b28fe2af29c0c0d9270133363388ccca4d7188ca824ac382b255ea2adc55b2d252746512840d0cd249ac56189d10bde1864314862f0c462b344ec8ac90ae655c40b092db910a24742c849d1a4d617bc33489d12a9649924e8d26b0bde19a44e8926592865a5a4e8c543089e220ca6980d1131652243ac852724d65a64a75862f13a12b0e512926b24ca150c96d9687158619a4b4a894313165224227888329a603443ac85272d33188c55b56958bde5a5ab43d26b0a861874b498ab695872b2456186712d0d4b6e9328a2524d617bc2a1840d0cd207fc3618451005a006c22785832b725a3c4a196950c5e5a5c0c78ac3152e276408f957102c2222c4ca94890eb24b6c39a8743008a139405a823f1d155a5e33e8692ad2b18a493556938cda5a1a54bc9b902362a5aaa5c40d1106262caa594d2aa0b220c4c595052af549ae2a1926aad23153c4cf568dad1a16ca932c4ff09fa4992b47c883131655ec2c690acacbf113c22a866b2cbe5a362da968b8f660564785565f889e1154b2f56898d064302684cd090d361a74860568788a6113ca2585250eb25a160689265a4ca5222b41c5870b123c2a927c44f1ec53716228844f095a126c8124c53a2ce045a4b7cdc51b5214e4696492988a241ac83f852f20a923d625486e112511c2690b84a111e90e1638484a5249d0e0e1c283828d6b255c4af896f0eca1ad43de4baf82ca057c5d74b5998a62eb40b08b58acff01d48d7567d82420272b3dc05d024a12bc050567980be59e293ed0a5228e49f4912515d80c600dc8ae5679806e070c13680a2a1cb1634941833d21c93c0e3738f02aac355847c18f75092a3d9ab3bce511c9e1a3472e566dacda3b3c2e38f70acdb17142e18edcacd759ac74885871d3959ae2c585891ebd59862988e5aa29f05248a756538c4e16e2ab0d5611eee12647b255618956124c7b454a3881a2194a44546ba2e621e26d2cda521c6255c94b532f80e6528a98bc26b00c22332946c2d7253117ae94685eaa5eb13140a18fb2a5cf23d478145ad8e1616b2781c03f1e054ab62b992e7285949ae3a192f4838f071c41a521586d216fca5d492992ae25544ad90e3228e2134385803923c241dca3791490ae619fc277865f1251479603180350392028a8b9c055262d44ee26d81e32273050c0604971861e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5a3d6c01723591b5e6618cc50bea2e1a367c94d11d2250c44186cf172a36d45cf46cfa8a2569461c46cbab4a2fda361c6412161183610a86ef008a4f12229c65b13b10fc606c8de686eb0ffc32e912880370fec1d68438801b26b4006837500361b5c36786cb0d86114c3418825103e0fc43d687f90d3a1832006c00d147a27bc3148a2494831f3c51bc683103d28c62978f7e945709b457349e39c9e3dec29c8f6493bf3d047d182df1cb526c64338690935b003451e499f881255c22d6d54504c609c480645039cd63cb2228c27304de35ea227cdfd1e4e0adc7cc44459be63c7415b8f6a87870f0ca15422788522082089cdbf04c6400a081c495095e365a014c5331ed9006e0068a3d14f2006c0068a3d0ac21e3c2224023a43642ea00dc1130a061b0c011801b089e00a43c78793062a0c3c8c4823f020616b44cf82270a0213f470e8e0f04ca381a113c01b061e1b0c18a823f004646243c9800d147a15b408f89ef08a2113c53782271f822ab430984e50e6b04e48fc4227801a11442278227056e26b41328e0f0e6a38424d6c00d08a2113c70e8e230e6b122c39a45ad803600a408186c3047e003451e8cfd2d1219ac4d689b11f1e114422782651fe23fec70a848b0b5926c6228844f1f823f7c7e38fcf0b5a382a4d6c01b0052040c361823f08a2113c52989e314b229049bf80dd1c6a387c70592d31c49140e0068a3d0ada1b0c011801b00521e3c3c98315061e462411f81031e3e140c80090711c5a099452989e301ba2902281c01b0d8608fc78f844f133e26b415b8a6f0a063fbc1329032935b384c1328e2a933f294c3b18a408227003451e801b005203f40898a31133e28ac06c89de822726b42a18029003603f40068a3d13de008c4d887850c52044c05d8fb09363003451e862d13dd26b60068a3d13de26c42a28629135928c64f78df50d3a1a6c66890c0942f13fc27e8dfa941b108421d4a07a86641124ecc4012251270632e8ebe8c1b2adc228844f1eae3d942478f76865710a49ee40ef893a3662016c41f130d003607789d9146e0034b48899f0052008c08a80ef13b200b4306832b233206e2195c00d0052008c08a899f2d221834228832b1d9e38f429c8ed886570cac0068029004604544cf96910c1a03bc22889c1140e20a47b94a078b8a11e429c8a250c5e3e1a4e0c4511c9a171423c8e510c5e2892306c785141a042422ac7951c9d03be006832b005a008c014845503620454077860d133e5a444e08a07141a04247278e3d033a1e548cc8a16940f1e14a6591990ffa285c1d38acd1d95183622a8a3681df0cac22a89c1146e17e44148f8c801b03bc00689de83ab55c40b081d4801b0cac414800c81df0cac077860d13b3186c4ec460da07618348348451089e28945158a37146211e422c8829205d06d6485894681df115483481f9065600b401180ef07c643040da86550ce619f45158a37142e28c427788290ae627042fc8acd19da4a9a077c67920d20cac227865b145628dc4e0854709de17e420088290d2244cc4a08943129a281c873898b11d203bc40c908b1f52285c2b59199144a1dd4927c4790a7538a632d88292a15287e487868e9403143c21c49a78cfa260e2a386948657493c4d380230052267c9358115143e28043678023003600a41868303055a281c50681090da60cac05c89c1012a349a369c65d13050cae214802d0da6277c71481f908260f0c1dd832aa6ef098c78f526b8626287a932c1092b653afe348891328992a8e3dc8ebe934f1b5c36786cb08a2008c00d86d3089e150c551924f134e153c2a589ad0e861384b11862f062602e2927c317143d269e2a789a695472a8c2a3854f062e26c2907c3a9044a0c74a044aa38a8e2a8a8c2c7f50c3206c41cb516f8f92189ca7e503b82fe189c81d50cd87ae2192853c4210869428ead293a50b251156228802d0046115489a86850fca06bc2f6507ba71e26541eb90a2a0db1ee474e506988a6113c33a856501e2149281fc67501e2084a81dc44f08aa578a81cc675282140c6190842d29bd409eb19849d095240427e1c4911ac52196203886501d93ea681c85031c5d3e7e44192649d7319f42a391329cd735b41318f429c6755acb334e29aaa6277a6e2c76326ed37064a1898b01d936d61d583d29b3710b4aad4ccd816658b2540c295048129ae32686a293df0dd4353856d0ac2159c55689ad199a2a0406c80db13de42645354a818d4e0dd42b68567135a1584556854308a21e545408a6b1b3627bc53cc1f914f1366e33389831be614e46fe4a81935a008c01482fd022e2a04684c1091bad333635385610ada006c014916f01fa29e63379688936b1f3440845e58d02179224fc30901fd0dd624f83750f3a26d42288a79094a3da253cc451089e3d524dac44f091a12647ad449f86ea26d4228848d093e3d924dac451089e0dd47ab84931ea90dd62278a79136a34243a28374936b0dd43a28d9b136a39e453c87951999366e53c848f089e26d473587950a7240fa666c53920f526d601189b502760dd4014918494f311447b3437580361b0c1ba823f004626d42448929861e02f21bac4511ece006c0118489136a02f42278375028634221bac01b004612244da80bd089e24a41ba8139027e1e4c3cc830f273a149c6668a7914de15446e043758912) (ReplayFast.packedGroup 6 0x35543cc9664a4931e4c8cc523f84be047c00c802104360874ab580bd01a2009c91f825f023e0064010821b043a55ac05e802704c209bc79c84dd1e6a048c08a8e46a47f3c5c1348f2309ba3c7c08a90d09f77097c068811f043a0064010821b004e4fbcb3380bd09ba04547dd4a3f947e035c4f052299376035c4e24381863a0e0290fc39f2ad93bbe1d584349d4f1e144134e899d4e352c77781c91d113a9e90f8d3903863a9a90fc1bf037a363a90dc54715f947ce08d8b309b2f296c6cb40fd803a004c07e51e7a2de444ca63436186420edc1b0483f884257b22a0c67f0a9a11e42a047898fc61e24b25412b89de1524431890b107e04ac283853d010e115c23b84e6a38f18b485d51b790ce04c28d6c5f90d25467633d8ed8a2d717e4a6e515f88024ec421d51278be215cc34892290b251f7e34187dea23b220c4c595aaa22b0564879c8832af54306342881ea17719bc9ec50a38cc6059c85150a1894623ba834c3872a1d40ee01b826300c2526c9125033a3b64d4c9a84ab786722ada057c0af015600ba4bec7eb035a55da4b5c70b0dc2123c39644638dc2389478d403f807e118a2f0c2690dba25ac4be824b1d8e3cac1b48073029e52ec44c85e11e3940be064804f00194026253931e9ff701c409a92009fe34b1cb0085269fdf544ca1b4fe98fce46727e7c0410e6248fc4ab8165256d3f1e03e84809f830174019967c90c33dfc72d81251ad504a6094886104093ea6293917f1e3d3db63a1880690e71f9c4394ed98cae1a4a75fc5730cf61732735c68124ad158e33685630d4938b69be861f236d355e39182f10706095a006c00d21412c3e006960482eb00340ba4ad3801a549a4b1c00d2bed1efe00687be84a700341294879801a4a7a1fbc00d07ed216600691e690af00349e1477f801a1dfa428c00d289d20ae00690f281cb003407247c3801a45aa36cc00d22bd1ade00686d8805f003401746518946565a28bc70d00c21b8c13680370a2e489432880a307464b8c9a246518dc6257228bc70d0dc609b48ac42cf859e402228ad0ff0d8e13e2191d10900264be20bcc061269a2ab2014c6850fca207a005d11309ee144428a851709f64b1c1579329259200a42d285a70016470c191911d00b601d403b80711e663d946f98f6b1ede3a4c7678e4d042e1b9401d8149018e048c070885110b220ac4b186b70ec9002e014800b2226144428b92c71d7e05e47b28df31aba3da409384af261d05e6994911309ee144428b92c91baa0c8c88e807d028a3ec457740298c9e444c99492c9005205e4855818306aa21e20bcc70102f23f047b380291aba194488985171be614447b28127095a2d7c56d8e6b028a44b479946518396073c74991731e8d05e6014911309ee144428b865100b24ca496487010f8645cc0c18179223a215c7b38d5d2ac23db4b108f4690af192c99491130a22487c28b865128a601f4ab481451f622b4c5868b0f0c06496c7ba47c3a652444c32792c90f9221e2014c00d222613d427b85110a2a145c32793290b064b2419680590e02086c0148857017e00bc7f481bb028e0c8c0ab887926c21f0c6f98f6b2ac23da474986d900761c14926929690af01d40398e2d00ee3ccc7678f6b2ac225ac7b44029a226193c994867100b24b2476c94bf0a223d9403880288017444c27b85110a2a145c27d93290b064b1c15792c9065a16942d3800b23860c8c88e805b00ea01dc0388f331eca37cc7b58f6f1d263b3c72682170dca00ec0a480c7024603844288857105625cc35c87bc8017003499485a70b4a444c27a84f70a22145428b86510c9e13ec2c192c7055e4b2419680590e02086c75f8f6d2342514c6ea952f06461b6488e87050e4201f47d88fa91ac6344c6b28d2f1ad235ac6ab8d670dba00ec3d1800a9f533ea41358f911ca614cc7bb4fa99e7a3cd42998e469edb3d946f98d5d1ed209cc093826b095e3d1c79992fd00f6051457d4ebf801a4ca42d2911309ea144428a85170c9e13ec2c192c7055e4b24196870104363f043fc8f651be63dac6ae8f6f1ee254bc01981270dca1e8c36c87050e321c7c7b68f3300171d2c10b800b0f7939ae12291130a22193c02c932925921c0475f8fa91cd63f046ae82671e8e0a4c99588789f83003488984f525921c0410d871d0db255e423f4fa98ce23b6403b80711eca3da4014ce4d0f2600a276cd3ad017d3afe006824509ee193c10d872b04d239ac71680bf005e0c8c0ab81dd26c23d1a735d569265651aa716c0771e8e030ca354a77827629da712c07724910aae36f82ab2509387e0ed85d9010245e270ac0552595384613b94529c1f0a3497a4a8180962a02705d49d267d381e7038d5d091a356a703c4a709363d526fec5a703b64a926fdc5a7224d366633093c69af701342374ceda5460e5412a4cd1806e017c0514cc591d22592661c14f03ae012491e4baf8e0e44548654b858dba23325acc6e311992b9e4748acd873e568a17cc2f905f602f2144c0750512484255bc1bf169123be8e388ef1fb92ab6030949494f31b8c12548cd85be019c4664a6f827e475252cc83311c1294e38692b0947b079c512c297227110fe2a7843e8b6715dc30585b293df103406e93e087e70fcc1f4835c857b089415e40eb801a03ac8f949d99d9635640de8e8e935b2ebc5ac46d7970a)) (q (ReplayFast.packedGroup 6 0x3da2033c70d0d56255485291db244a019c72640a786d2034c0448115076e10ac08f8749231e21e405b84892b36097c00c8027014e1c343558955214a48940338dd71c9603fc27d90d4814f0064015821b1e9a3e0c7918e531eb608ac033923d1136029c7ca87eb2c8628e2231c48912c6019c23184e10f361cbc2f04963843a0064015821b1e2e3ce4798923d2525118e366821b0e1a489485289550e624a6c2314879843a086caab47f1843a006401080270176083c0eb80fb1bd237b46f78df71be201ac947829b1bf11cbe0338a788bc3087410d8f191e2e3c8c7228f2500ce1782243c339141d0eee19c913f039a448a1dbc21d022a0884aac422b9e9a3e0c7918f5b25a23a620efc11f01120da4180821d1e7e086c794825f2b3639643a280671f261b8c386927b0e5d04561df8089940608741108089022a077c52584252ab1077e044811f043a088421883190856556208ac08901a6047c00c8027024603ec0fc83bb0032009c07f821d0042088410d8319085645ec0ef8f192ad6494405e81ad0aba04548fc41df8032009c07d821d0042086c11281df2ad6098413780bd0e863ce20efc21d0032087c010821b004e4fbcb3389630f3a49440ef8f490d4e3d4c7a5868d1529048e10e821b1bd637b41308dee8113034c08f821d0032086c0918deb1bda022413282631bf2344c95a879d0f2656fa104c683283102261dc821d01a6048c6f6821b1bd6047c00c802106d2291411583c10172270c68980970112293412587431bf1048e091811f0032009c07d83b707ca082420b8487148629143f8822b0782291408f80190042086c05c887923261fdca654879938608741b480970112293443c897903963a3412587431d3125e679b824b0e863e0a43cc21d0c321ff4aec47f1948a047c00c802104363a2c1e080b9138635540b280970396295452686231e41121e010821b090e21e43f88d5490f3086c10e8f1704d63c8c3cc88011e4a3cb44098f28890f087443c848704c63ce43cc88011e76558c7a14879843a008410d872b0fda1fc61e0894a890f047c00c8021078202e49248d62876f047c00c802701f60ef40fc86cd0d8a1b541108319085621e2091c3bd023e0b5c18c40d3823e0edc50180db27a6034c51f8a5108260c62069d3d31412034c9e98a0301ae036c08f821b2b36121c08480d102460a5c7bd4487885a034410e8021005608841c983911c921fc409081b11ab2276c7dd8a2688c3042472441239c8a0adc72a40d394060e741db80d1043a006410f802b0442086c06d80d71efa2e141c9839101a6121c4bc89f1056e0fe4091855d1e3e149c09384651aaa11840c784d524524a2474549f181a2006410f802b04420fe4091855d1ef2149c09384651aca11840c784d524523a6c0e68f8492f3086c068811f0032008405d8979088a27c415b8d65024e3de43ce8a8c93e3086c6aa81271e3e1e74b0689f11e452a36b068f8f13e31274526448799e20adc67e4461803200ac33a8984824727c44e7841708262a341d68a9e81a70da41db8f7d0246121c08f8019004202e405d86d10d9a1b1436a821b004e1d1c180846101a6314c7224461823e008401381171ca5034e24480d3023e1b8c355895721c644342308231262244fc19686d10d8a006401586d50ee62d640c987cd1d392d66010802708ca045c7254487876e3df41ce8b85043a08841c88b59024e0e4c36680210f1e359c29784871ab92d661ce821d04362d6472b879b1e6a3c7c3cc960d1eee270c04b85169caf1e6c6af4b5981a6036c08f8019004202ec05c8489043a0084015821b0e8e1e6c79a8f1f1eee1b8c38692f11eae226425f8f648247034408f80190042086c08381230242395c3ac8f7b017602e45ac924d8f363c7a7bdc79b1f61395e00c80210436395c05c96651aa9395e10e80190042086c72b82b71e2e355478f806701760a6c26d84d11e463c849478f1a9caf087400c80211aca3cec7bc80bb0536019c26d84d11f1e3e149478f5c970b036c1db811f07ca395c091812114a2087400c802104363dec78b8d551e3e0a6c05d879b0f2a3c8c2448f25170a3c9a7bdc2b71ef529460688a3f299e29427bdc21d0032008410d8b590176493414e4b59843a12243a38b591e763e3c7bc86e3119a1e547cc4b598f361e3c79a8f7716b23dea72bc42b2b36109410e80190042086c7228e47056e395418c92570f361e3cb068e531c9e395c05d91410a5e392c25f8e4ca4af10acacd87991ca93df67be80d713b549363cc8d649efb0e741db8f7d01a24fe49cb839d0376034c06d811f0042086c013836926ae48fc7dd8d5502420454722523f951a1ee455a4fbb843a088433a92710422075c1f283909efb03449cb86c50daa4fe43e686d1043a088410d8f29056e3e6c3b9867524e21e6c1088f7d07ca049c1c881d71ad10ede91f83b68777109420990c8876f280c7dd80d701b6097c068811f043a086c92b83b707760c64215925b249a049c935879d0f361fb47c782b71e4549ae10e821b26ee3cd292dc25f023e006410f8021044202f40f081e724d6157492d83f9291a525a935c6c500321b5410d89f1151a4fe411287cd156a11d4b358f20a4b749c420d5257823e097c00c80210172036c10e821b249a049c04c8095139a273c2ae87432a3d493610e821b19f6) (q (ReplayFast.packedGroup 6 0x3fe2fb94dc80cf08ac30a843101fe1a7c4d4806707ca26da34fca45135208ac21880ff07721a04010802b035e179c2f486430d3d29163f2822a939719a41ff843b148a27ea4d4c22b0c2e1a0435386a310f2190ca3f493b88f23c723f9c2210436481a323c64714d508ae21880ff136e0f94115862d14a908ae5289663296e276c4db80210d9a43bc8c786cd2cc61b5436886c5161e0064010822b017627c44e589a884571b34b3186d50da21b1458783e5041200ac010868307c606e421880ff0cd20ffc10e80190442086c1e4962f14e20d740f887b3103e056405e87f32af6097c184888b0456265449d881b24ce0adc50149b78d0610c407f8823104a292c538493b94ea26dc541893b157129c63ca86a694970064015821b0c5a292a528c43114a203fa525c61f031e292a52ac067003200ac110821b0c3e200ca4f4a51a7761a0c00c802b0442086c9be939d031e292c41183e506ca200c1ae4a4b8ffa1fd41b14a458f66238488a8362947f107c5c594fa945b196c21f4a27933210ea4fac39f13a7107c9d949cd901e1e4c40f49c98be244a24e3c7451021271630986a69387196c4cc49bb884253ba4d1c5ff1db1268632d89fa9333239c490843e8ee71084894472f94c627141d38a608bc30c7414f958e8ad31574a8643b7848e3baa1c8c4a125e105d6362801900561b544d180ff271a1f340c98569231e0c4c2398175270a0edc2f08a89062e0e421dbc0ff003200ac4d1938d03264e1436286d50f9a15a48c7831302ea11cc5478a55155e27d404d815f231e35046a183b7102617bc69f879b0d4d17860b2872f0bc218041db80970136128c4d0856d15450ede3668021043634ec30a8485076d178610e821b149a1ee42f08d408e5f1ee475641758d8a0064239802b03261b543e6821d0436271c4e989cd13861ee40ba89cf08b236847f982631f9105d64e686cd004219b42b08fdb21fe05d40b389ba8bc33a8c1318ea48ad3006401085e1017e15a405c45e1803200841e58311017618a423e45698ad2463207fc9a30da21b1400c802b0daa086c2f0866f141e4e343e68193087a106407f90390ee61cbc4cc89c90ec627140b28a709393273c0b28ab493333c941a08f9a8e5f3a6c74e87b9247e1d8c53840ff934617844e480ff133117864d186c5003200ac36a818d271a1f342f08a270e5e2a3a513ca2702ca057c4fa4a279d3a1ee451649b3804200ac0d840ff8cde006401589a3147e187c0c9843d083218a430a8a03141e19bc21e841900421b3424286c5003211cc0158985004e289c4d980bb135203fc0b2856102e9289e81c8a2d144e28cc3b19430947f4e744cd49c9a31e1b1400c89a313e2187c239802b03261b543e6811f004202ec51f8a45012e178434189c8948b086c6ad8d2f232635a42c68a8e947f006401581930d8a1b543e689cd15122abc0b2906c93e3047c00c8021231e02ec36886cd0d8a087436a821b0d4e158443c8b0f13962aac4f889e5149927c608f8021004e0c243cd830114ce045c53f8763021239524e5ce07152d2726337938703f2268c00c802b0daa4df43528193130a160421e841921d6194a2f0c9a30bc2274a4d1c62d0d4e272c4e489a3023e0064010918f017a1e7410e821b0fd927963ce87ed8fda33ec79c82631e45278610e821b1e5a3d0c132879d1f2d272e4e4862d139642ec4f049cb9392272c52581ff0c5a1a9c4d1811f0d8a00640108027231e0c342b088790f3a02f452680fb147e11c45648d129397272452284310d063fa49be8a472d021fc452a49c9879e18b436286d50e8a20444bc87cc93474eec4cd49798cd64f624b1c40708691a7e34f88798d9a00842b390fe8fe30c7486b4749877e1d2440647378cd6187c34f472f93b6283c3dc8fe91426487c50d45e1938e26ec4e587b9243e3fa44e444878da2009c34d93bc876f34dc69a8d31091e34f440287ff1a660cec6a043919346279404b8cca82eb05d41c88eb109463aa21c8c491092e3aaa0bacd371a6a122c69c4115acda3d9c7c585c91da503ce77287371f95034e0d691fa814f1014adb40898d0a4ff2033c0190056088410d835f06ba1f240c74001823e087400c80210442086c013836901a6022408a80670f66029c079842d07220edc0ba836301f6075c6f58ded01761224376825f0e8e37e4355824b12ae000495b43b7941e03ce08a806701e60c0404440f38436047cacd80f303bf042450440f39c920cec72240a7822a022410d821d014d019e08a8089043a086c03380a78e8a0a72033c06706d2034c044811503be0edc08f83e504be1b34362821d0032008436a80270176029c079839703da47ec3f99263090a1fc411580fb02fa1f32115cded1bde37dc6f98de91bf237c425291cc81e7019c08f8019004202ec0dd836901a6022408a83b707ca097c36682210436075c0d6835d090a08ac2318def1bce37cc6f5833901e5118e00c802701f64aa407f422b843a086c7978f17090e3a32053c21d00321fd48a1839680cf022408a81df043a00840158879016e461408f83b708560454044836901a61d2443c80b72b36097c10e80190436009c0338f2f1e2e37b479b8f391c8e0eec07f8e8d0aba118c79a84bf0a623cca033c11f076e10ac08a808906d21d2443c84892b36097c05384d1097e019c7298f770a62) (ReplayFast.packedGroup 6 0x21ba14ac2b51e56016414a8f8b09a64ca42d28fa7051e4fdc179cf9d10263eaa14acd05056a3cac88c8f7126323d0402c8e9f052a35ac01a81cb09360a3c9fb951925aa3e7470082af1dce211c429879d1efe049c29785011f46038417980c502393b9ea8c8e0100c23b9604f81271aed0a562f78059052a135c05f86f526520f243e4880a856b0ad48968f40927b20047a842b583ee35ac1318ee51ee212f49a393031f463dfc15a81371c0224f45264ee592a235de3ce8f7e98db3c647a8495183ee35ac13182b5092e047c09b8aad0a5e38044238fa3221a1e2c1178f9c906307dc6b58263006e1bcc009807900fa3b747b8947d1f16134c8ec91d308e63a7c7d38583037a052495742b582f23e540fb8d6b04c60ad414c8f511062122424b84ad1ee23e2c4cb934723b217642df8fa31d3e254476e483182f23e540fb8d6b056a0a647a8883104c600dc03080a3108e211488693111f4e35dc74f9263097a3dc477380c918d935de0bc8f95056a0a647a881f71ad600dc03082631062028c423910d067208c43748a4d8f323e72451d1191ee120c60e781c91f16476474f42b582f23e540fb8d6b04c6018415a8831097a3dc452685bf22ca2404451884f26a23f7416b91691c0129360bc8f9503ee35ac1318037106212f47b884d31f1651f476e82b5149a3a7c0308d77108a028c0dd91789aef05e47ca81f71ad6098c01b8831097a3dc42698f8b28fa3b7415a8ee723d203240dd8c6d8a5e38047d1945b1dc929360bc8f9503ee35ac13180371f1651f476e806102b248840e58847108a4d7c88685bf289247a47d3880103e520c60bc8f9503ee35ac13182b5161a29340938e0100a60324418802e856b122424b84ad1ee23e2c9a38997235247644028fa30b7e3b7474f89511ea107de03881392ce505e60bc8e0100a604dc0fb8d6b00e20ad424484ab017a3e2c14b915122863fec79a8f50856b01c409b805304ca1c34371873112ae255488690a525de3dc425f80bd01760a5c7a8913f25d23cca0fbc1791c0204dc06481f71f3a099437181071a0600dc257948f262e255c4aa82d7221a42940458231056a0ac49a5852f1ee201f48ba4179820e340c6368d6b00c212bc093932702f131b6132870d0dc601c409c804d1aee3dc424a8f3b09aa3e2c63689491ea21ac495d8edd1d3e053c44c4c6d9f1609947b884950a8602dc7978f5103ba17a4b368fab0d4e1a346364f3b809a02f405d82971ea23cbc7c591512286480479acfa71dba227474f4f2f84ca1c3435892bb1e6535de026813900e2099438686e328f212fc7d180bd017624f414b8f9d1ea24ed47978f8b09564aec6bb8f339d3e075c76e4f2f897e18447e34f27894e3c664028f8a9e2f1ffc7d34ee58f163e7209dc52f0a723dfc09d8e5a99874b3c9688fa70ffe3e2a037c71700de330c44d88fb244a48548b24ed984e635aa755cfd11f463d447558ebf8992136c5188f709d5709bc79582d31f3a12247e88fa3050220d42689671258e51747bf8e01055e255c280895f18a520d67c5825f0e5612247b08eab1ee2138438581431d5a3d047e88fa3106a3d441378f2b05a63e74a2e895712aa438c8a388eb00da3a7c5ac8edc906b3f447d1870b106a012474f88eb11da451c03685391dba396c1779068906b4ae496081bb03c23b7441a85891d3d3ab6385825f04ca09a47958f5100960b4c06192c11f3a3e9c76e858700da20d447d81c121c63a7c78183531c020b2495f4eab891213147bf8eab1e821c3413282691e563d4416980c31f3a36947d34eab9fa21ca47d1924b1d4f14cc72d4ea584de3caa751c1391d1b3a3474ec70b226248d44aa8e9f228e2d640368edc9d1b1b8414b828d05023d447958f41152e4b4489e8edd1d3e330c4ab4e6b91de28ac7008e59a05e3a7a72bc07900fa59b2703c1cb038a3a7c8178edc8ea71f8419483948a27004c24040cd819a144c3a94deb83f21a142bb851f2871004640580111021368623884730a3214442cbc5970ca50d561aa92e49aff194c2ea869b0c61359e01c84a72425340602592f2927b1404374822f1a0224f26a1c0ed17493506a26891322d534d63c0919897171a145c54d338f662624a854d318c4e46641e087e70efa1e043df880a845b15941164aab87f62aaa54bc06b152d094e1dc8252958f108c56346d38a9e1b4a2b4c6710ad133ee2f88ebe93df199c4f74a5b8936296a665c27320ed314e36e91ec93a312844e84b8b835a46fa5c2c7072195034e1e080d296b301249974b0f8c1639aa540c42f1d4d16ce33585b28513137c144476b877240c2142c2852cfd0fde1f783f68deb1bd454042a78ed60a9a55cc4c524812abe030934c82b7010c0ad432783f60c9a555c41f21852a8e20290b4952f09a49aa42538856094a54ac67f2a492a3e20594f6951b09b49764a898962585a541c39d1f59245619487b081f305fc07c46358852507a319c4210c6618d429f93f5122a0f54a814a7fa98e4b1c8b74a0194021a4a53cd0c71e8129d64418943087d29c62a7841f14d719f48974a5587fe0db243ec54f10f91b4e08486d293cf279c06b8a6094a31014a664a4b8b024dba220c4411c91278e01086cd21de278a522c37b1c8d26de10e821b1e7a3c9c1328f90935335fc1328daa8d3f0f04ad7422b881a196c1b6834113f5)))) (q (q (ReplayFast.packedGroup 6 0x3e5474f952d1ad60a348e1424580163d4401a80851f2a3a7c68284bb048a3cac70893291e8216947d3889d0b43375476e4245822e002c7a880851f2a3a7c371913f04de4ac208bc00b1ea200d40428f951d3e3414385870d0e0e3dc47a08fa30976384499690931fa20bc47958edd0b7e35ac876913f00be06f40a483692965002e0428f95001600ee38586b51ee1002e682800b1e8209fc01d8f2b00b21c0497d8e1125fa08fc7b8807b0586396c02dcd57013900ee0058f4104fe00d402d8d6b010a3e54138803a80b7013426a81e725e500ee01a803b10063e9a01dc00b1e8209fc01a80851f2a3a7ca24888d10ea00ec02d8d6b009a2ae202dc48904fe12747b890e123fa424ca2c8edc80773a7ca24910d12ae021494d8f94801702147ca8e9f042e002c79582650076016c6b58061048a005400980531c0216847d39449111a2254852884d04922ab491182d7023e045c72d45a1900600d2122c21700163cac0428f9504ca00ec02d8d6b00c200d468182451c0216847d386fd0b4a11cc25d84cd1ee23dfc2978531155e3f722d0c0851f2a099437185a11d3d09160058f2b010a3e54132803b0dc63a7c1228fa70b43445ca244245810a3e5401a86fd0b4a11d4239851d09763dfc7b8806582f2598202dce9f008200d402684d522a20a5c92281e7238602fc5378a4f1f4e396c76e805b1c025124063914e8077002c7958035010a3e5401d8d6b009a0a5c55c403b891202147ca8265048a00d4030849d095e3dc47bf803b002a004c029945f1c02019444690a504920b5c98089de80cb00d474f9449045e3e9ca388f9c807700d468294ad1f3a00ec15782b71c02259c28e81410d7a4cd45c890eb0b421754242403ba95a3e740428f9504ca3a7c02082450116223444890a512c209243ca8fa313be314c77384fb0d7a11c2005c035010a3e5474f8d0500b21c0414592c5047e3804157803b00ca122499491130b4213ec55c8d6b04d612747b8800b0baa3f1c72d8dd50242031c76e93911092038255cc48903ce02fc89c895f80ee3dfc24a8f7080cb01641458035010a3e54032826b1ad6135492281e7017e0eee89c8e5b017b01dc372406580b21c04145823f258a38049958fa7006a02147ca8e9f00ca35ac26a830f23a9019636f806100761ccc125895512b60da4852884d0492028c050922305ae06ec0de811f1cb652a476e4035810a3e5474f8d051f1601946b584b1017a3dc41dd8f510d6a00d47958059265638447d38f410dbe09ac9134035810a3e5405e8f7107763d4435a8f8b00ca35ac2588e9f0dc609c401a92271e8100d60428f9500ca35ac13886e3017a3dc41dd8f510d6a3a7c7c581cb096200d4870827f1dba07ac5af92f700be12e417788d190c24c9235ac70d0e0e3d047d180830a5b09fc8c443bb817a3dc40428f951f1601946b584b11d3e09cc2968f2b0a2e4aec1dd8f410e0e0da47d182f121d914b60428f951f1601946b58273017a3dc42588e9f1a0a38447a092910a5902f674f8f8b00ca35ac0428f95096202f47a883b584e64a448f240bd810a3e543858e9f1f1601946b581cb096200d468280bd1e5601649958fa70dbe162c4c692c304d63b747a0807f25f902f60e594c080cb3e2c1da8f2b00ca3dc40428f950e161ad43718e9f017a1b747a891cb010a3e54385804d00da3b7496c92c109a204e43b2d6611efd1b7613792ba817b097c14b92bb1ea101967c583b51e561ad40428f951d3e019412f8281052e3d0495e8f5080cb3e2c1da8f2b1d3e02147ca804d0d6a12fc0328f5104de4aec3828e2480cb01dc05e813f1c0204e472d80c7017e1b8c020821525b23b740a480650dba09943a6d0fd1e811b7652783c1105e47f44ab93451e811ad602680851f2a3a7c244849909563dc47bf807728ce050c55c8f9d017a3e8c12f82971ea22ebc89f43b59f1602147ca83b5093212ac7b88e0f1efd0ed67c583b51ee2383c25f8f34876b0b4c7ce8701051a4b147008f2f009a0904196823f055e02147ca86dd1d3e1c2c7998f7f076a3d440618fa70b161ad491c43b58e161b7468181cd0e5a255c4aa895912be4294468876523da14c43a68fa31cb60bd47a0826923b60ed41b5840120653cd6169804d0e020a3412092c52652444c33885290f9258c2799c0851f2a1c2c380828d258a38040268e9f09a2050c53b8d89017a396c7a08073042e48b476e4f2f89f6140488984d11efd3c6617a855a9dcf12e48d24e578b4a4ca2437d0fd1ee102160428fab0f321ffc7ce88131f4d0a3e2988f70810b0a3c72d808510de35aa451ce5b10df52fc4374085851e02143ce8e5b1efe14c44514085851e396c0428edd010221ba570c2b503431e4404ec5391f45021674f8f8b039600d41478e5b00ba021c0cc81eb010a097c14c82831ea23d040d08fc1013a380498d8860810b021c7c582951e562b847a0808504c612f45af879d095a3dfa570ce5b010621be3ce86e59ee20ad62988f7e852b004c0438f8b1cb654647008121052a17a4b368ae10f3a051214ad51927ee11dc25e92f90f3a4ca4005912a851f3a7c14a807900e201f403d8edd1ad63dc47a081bd029200d44188f2b051e3e2c72b849b1dce455c8b2428f80260a3c8b6832d25aa0abc9fb8f9d09a6474c99491130f263e9c2c184fb1f461b940b791ed12c2) (ReplayFast.packedGroup 6 0x3d0401e8f71022f14c472d807b024d041601a84890016133428e851b1f1638047ce81171e5609c4a2d81bb038a041476e41178a32147401a84cd08ce11940528f41010e002c02b81270276007c03f81f1130a063a052c035032a119c052800b022e060c7954117822e21344ad826b0e1a00d4244929a832b045c426895b04d600d4244800b1dc63f4c7d3411780c209ac01a8489010e002c08b8f2b0dc600dc55680a30376065426684b91f163dc40e28edd029e04147718fa7127e255444c90a500f255cc94c4105829e015c232851d0a32261408241959efe05e44304117814a045c0054183851645ca052c26b006a12240058f510a2e3cac10d819503063804164917f284a3e9c36f8a971dba40bc052851d02824ccc9c58100814b396c24480871efe218429880a51ee2073c25d8f8a832b1c3401a84890016211442690a512b647c49428edd1f4e053c7719425213606520c1c03300c212247ee9463030500f6041803c83073dfc2668f8a827709e48b941278016015c682812704e609c47a892fd1e55049e01e8f71006a060c7d182f1231214b413b8f511e5604ec7c584cd1efe14c472d9253023e049c8ba8e00830700f47b8870b006a122400580571a0a060c7c5813b1ea24bf479582451dba0714036915719a109163d7800a848314e472d4183806a1334518413b8016073ca608f2b0e0209dc96294ab1c023e740198ffc807b087401a84890016341425d84b91f163dfc01e8fa30e0e38447958271006e4a6c4ad884d2cf6396c17792f704fe3d440e79679000a3b74032d02f1c0100f601e825f231100f601e852d1ea100f601a84bb1f160874244800b1a0a073c70882f11e5643b4371803706d24d5c7d3878f1f3a516c3558e0112ae256c886884d046259e41968edd029e4cea01ac00b00ae498c7d386df006a019409d803d1ad6060c7958037262244344ab8241276a3e745c28fa3048a460c7b88083125d0916258849d095e3e2c7b890851efd09060c18f2b00ca002c9318fa7006a00f46b58037262244344ab889312e60cec2c185a7055612c47c541838016498c032839d0e564ca42d3880c807b04ec005805700ea00f47958701265209ec1208183017d00f61228f8b0276019401a800b24c63e9c125800b24c63e9c988803d06963802125d10d12ae24fc4374245827648cc005413b8016498c7d380650dbe3d0412585a726523cac1228a970a2e3b746b581d702750916005824b0b4e4ca47958f4100ca00d49318fa7048a35ac24e80371ee24c4470f888d1dba42948f842459e82002c12585a726523cac02b93b51f3a019401a81e302763b748f8889b221a08bc1228e01027e030209dc05708e61b140a78073027600ba122c00b0496078c2d393291e56015c9da8f9d2222019401a92631f4e08bc1228e01017614744af424b80ca0e74395800b24c62032122c28d027e3cac700803d262101960058f5100ca3cac08bc28b010901967a88065022e09fc7a0413b80ae44448c58104822f3d4408b8065006a002c9318fa70dbe340c38682971ad600dc030813b1f164d14125895712aa256c88690a5109a022c118824901460ccc19f8423053e0714945413b80ca0a5c6b580610e1a045c01a800b00ae34140f285a722224ed47ce82c702761474288851902a6053c7008d7f1dba08bca2d8f7124fa223208bc0650016341414b8d6b096212742578f8b1ee23dfc0f285a7027644440a985110a3235fa032c0651e82045c6b5800b24c63e9c02b82f9048a169c9da82f2848b00d40058f8b048a1ebc76e42f9837653041e091fd1ee1019608b8d6b006e00d400592631f4e1b7c0308065037607947c584b1236a4d12032c00b24c61cac4038065022e35ac00580571a0a169c88884730d7a0be424e84af1ee23dfc991848485f3002c02b85a7276a3e7488881171ad6018438680351a0a2d7c163813b0a3a144428c81531c0235fc1178f71111a49f40a78edc858f35ac030870d006e00d400592631f4e1b7c7bf817911a1019608b8d6b006a002c02b801f00ca3dc403e80811dba09147c585a71bf604ec888818f06a23dfc43095f32c29091625881c516bd04ee02b85a71bf644440c783510a3a14641084065803e01843868037006a002c9318fa70dbe12745af80651efe04ec72d80791dba071493e8f8b111a4d0c6fd413b8a721e547d14117801646bc0f08071077500d6005825f006a3d440428f2b04e209946b582851e8102163809172806b097c005805704e609bc1348d6b1e563d0468087012652060c120400b810a3e5401a800b1ea20ed408b825f04e609bc1348d6b1e563d0402691511a021c04994823f048201d416382f92732543a08bc2451ee20ed408b8edd10ea002c7a880851f2a3a7c2d28fa72a5a22746b58f41009a3f44934813b1f4516961da82451ee2002c7a88035010a3e5474f91510b4a35ac994849d23ca223c79543b5848a3dc40058f51006a02147ca8e9f091213541da8d6a822f002c7a880851f2a21d42ea8ea5022d21d601a80851f2a1b8c36f8f2b1cae3e9a08bc2451ee2002c7a88035010a3e5474f85d51e5644fc44a884d022e3e9c8a88d6b093a479208bc00b1ea202147ca8e9f0baa3cac89f910d12ae09147b88117006a54b49428d6b092a01348a1884982863dfa2eac2451ee2002c7a88035010a)) (q (ReplayFast.packedGroup 6 0x2c7b084471a0615cc22d865f126620f42e7831f1d3e041402a882f018a042c0068e5a80cb001c7a0826700c2002c7b080391a061bbc0328a2b1d3e027c423884521c644348529147262652f48a282312622197c1978337014a3dfc08b93031ee24d448ed9165053e0dc42b9867f09de46aa08bc2af00163d8498984fb297a451c85280071e821bbc10b84471a06396c06f878d1f3a3c0c158875d1c0205045c891091ee21c5c9a89165129e0b6c2b988db0f4d04162ba814d29b1037e7a08fa313be4c2a052c00b1ec24c4c27d80071e82018401c88ef0ca238047ce804f0f160b3c7d193051cb5027e0038f4100c2002c7b0806514563a7c1338039010e518cb3c80a301423e2c76e81bb029e46a47b8879d1efe21847358019136648f42df88fb22c901960038f4104ce002c7b080390922129c7b88f8b23523b743ff81c306e64d5c7d3400785061e7400340358c5e07ca003c0351d3e002c7b080651ad63dfc2518105000e3d445468f2b014a010c89695191cb6380402e80c709fe027c42390e310a6452406f86af02b504168968860800f01946b580071dba017c0058f610946029401a8e9f0086027c42390e3250605e2052c0651ad600d474f81c9037a3d440038edc80cb44b472d807500ca47fc7b840658a7200f67e88fa2806b00d42df803d1ad60a2492f8f8b26ba59b201ec0651efe002c7b08d05010e00e425180a51dba017c01e8f2b0526385499c8f5100f63e9c0e188610dd6027c42390e3229213f427f8f9d2366380201ec0a51dba01947bf803d024e3d4201ec00b1ec2128cb3c884721c619447ce878b1f4614cc01e40a5806a16fc38f807f014a43bc7b840a59a0a01fc70a8f2b000e3d4438f882d020a053c0058f6100ca3dfc2518039010e087423b8063214239ac7008e5b10c2013c05280a109c6211c0ed923c80cb00d403284d909863e2c7b8966d00fe44b48eb809d813a396a032c0651f161ffc7d3879705e5019609d8d6b00163d8401a85bf21263dc4248871f0f2e3e7410e8d052cda001c03f882d1ea2385408b8105039e3cac72d945b00c904ee01a85bf0512137492f8f8b0b7a59b201ac0350276060c6b584dd0509060e0058f61000e3b740c188f3220220144008f8b1f4e129c0e285870c09060e0058f61100a20047c591df1f4d04ee7bf8035027635ac14284cb1ee23c64b30417990023e9a09dc03505263cac7bf812780163d842518045000e3b744028fab10023e2c3468fa7038a491a052cf7f024a002c7b084a302f100d60058f611ea200d46b580a5225a396c0938f7f10c2128c09d810502f30c14586413ba5ee0a3a093d12d1cb6029408bc1a110dd029601a8d6b1ea212240528f71098e130c97b8f8b020a44b40058f611ad6073c7bf88612012212c8808fab0d1a181a052c0351ad63d4438f8477014a591c4168e5b1dba070c15a84d903e217a45aa40a5a25a029472d41059a0a09b4795805525aa45b4176834d0545029629c82f11f4500d610e80750092515c01a85bd029e2d6426e84cb005e043c03ccf7f2cc23dc201ac07528ae1c7caa792e1006a13742658f7f020a3dc201ed12d1cb500d6024807528ae341496b8f2b05123e2c0058f6124e60bec4378477091a17a46328ca3044a320a005c00b1f2a00f46b581f71145002e01a80791ee20294795800b11fe256c37184890e161cb2005c117007a35ac01a84d11efe13547c5848900f23dc4385800b00da14c476e8e5b02722d6208bc0a51e5600f46b5803509a23dfc03c8f710a62396c0bc82811e81029601a803d1ad6002c0528fa70b623b8ca12835b2672426c05b8190814b00d424480791ee21c2c01e8d6b09aa3e2c0528edd00da23fc4ad9238814b00f46b5803509a23dfc03c8f711a0a01cc0528f4104f642dc391855a814b00f46b580350016053c0eb80a51f4e1b7c039848900f23dc444c825f04d202147a840a58b62441203cc03d1ad652fc25f80351f2900f601e8f95022e3b7403c8f710102446203cc00b007a3e540528f2b05263d446828057022e3b7497f8f4104ce053c8ec8f8b039e086c24d81271cb601e48178e01006600149af88450b7e42948ed83690371049e01e8ae11f29045e005803d1f2a47647c580a51e560a4c7a881cf010e34140cc81f1022e3dc44bd8f411c2a09f403d8294822f002c01e8f9523b202947958293010e06640f88f8b1ea2073c3798057097a446498a92f924c611cc00f8f411f4e160c13383b3065a45fc84d818c814b00f47ca80a51ee212f498a8f41022e20c488341179cb600f47ca8d77001600f47ca80a51ee24c547a08263006e47647c584ad260a1e4c7d140a5807a3e540528263022d029601e8f95014a045e7a0912d15c2396a082d12d2cc10296005803d1f2a47647c5849b006e015ca3e87171dba02947bf931b099e38047ce86e9045e0adca2d888d207645740dd90a506d2047c09093511cb60b5ca5440a5806e002c01e8f9523b23e2ca3e8edd0a62396c03c8950807b002c01a8489014a3d0401e8f710e1604147718fa7022e13347c581271e5609c4a60893f039e07144aa8f511dba451c03f838728ee4482093c00b020a00d408b84cd1f1602947a0803d1ee21c2c2448701024e04ec999807f1ea2160c0e38edc822f060c7bf4105814a3d0401e8f71020a045c7bf4183814a) (q (ReplayFast.packedGroup 6 0x3c0c90b8f9d0f363dfa038c06d00163d840048d6b0072001c7ca8063298a44c47c5895b109a02844c08f7f10063eac7d388130f363e72036cf5100163d840048d6b000e3e54681806f12b601b47b8884d19963b746ea880e80df002c7b080071f2a1b848c1873300ca3dc2036d4c511e901960038f950e1a1d3201dc0071f2a097c13894a11e55008e030805f1e82438476e400d800e00ec7ca400980ca00347b880091e820a041a58e0100463e2c0038f9500163d8474e845f1091008e0038f9500123d040068f7100463cac140870b00ea484474f806d0dba3d42036c0091e820a04006806f1ee101960068f71000e3e5412f80651e5609bc7a8806d1f1601be0f3924522721d92036c0091e82001c7ca80651e5609bc7a882851d3e3f447d1800d1ee21c2c0058f6111d623b48a3806d0a723b7472d81dd223d01960068f7100123d04011cd890096254c032400d8e9a00260038f9500163d8438680091e56012c006825f04d23d4406182d31f4e3e740118f7100ee383c05f8f7f03ce36947c5402380163d840048f2b000e3e5400682d31f3a008c7008f0311da451c12f804b04d23d4496c8edd0e1a01b47c591d5248a01960a187648047002479580071f2a00341348f5104be002c7b0802314de04fc7b88ead1f1500360068f9d001200fe1698f2a801b002479580071f2a1c340058f610dc21cc44ab90e31e0638040068f71051a008e09f8fb2801b002c7b080071f2a1c34370873112ae438c7818e0112aa42940048f2b26a24bbc72d8109051a04fc5864009800e3e54132800d12ae0022006c0071f2a09940058f61008a443404590e3295e00343b18f9c801b001c7ca82650e1a002c7b086e10f1e1e6c7d18f7f2282233470091b11cb5002600594b11ec1001e0068d6b00ca00fc74f8049000e07844a48e5b001246bc89c80bc801300346b5803f1d3e012400381e11292396c26e84cb0dc9001e01f8e9f00123cac011800d1ad6001c7a0800b1ec23d44130809d1f1601c42658f710d6201bc76e407180123cac0038f411ea2098401f8e9f004601940068d6b0b7a01c204ec0091e56001c7a08f5104c200346b5803f1d3e0124011806509be0e64038d3091db900fe0038f4100123cac011800b1ec200fc7a88261198500fe4008fab1f4e204c526400980123e2c402800d1ad600247c592eb1dba00fc74f814900163d8402180231ea206fc8728f16807f00346b580091f164bac76e84df26b6008c03280071e820a4c0f18f51072e03041b98b7f18b20ec41858caa801300346b5806525663dc437a832d26b60abc0258023000e3d040058f61013a13747bf803f0526030c74f8fa700864a0c47688f111e6451c42a891710e24594298966d1cb64b0409a811f1c0213fc0708009241217e42ac403f813a01c42f7800d1ad601949598f7126b6086c01180071e82002c7b08f51013e16fc2f4916511f623f48719101014a3a7c99c814f16b23e9c07286eb0b0e00fc70040a58b12372204fc00d1ad6137404f8e9f1ea207347bf800b1ec21624021800d1ad6008ca8c82d3142e18243468faa813f3d440038f41001a35ac03292b31ee21c5c011800b1ec24ce47d38587038e4d7476e4071801a35ac26e8f7f25663dc40389660813b17bc0038f41001a35ac9598f710e2e1bd4196802300163d8404e80731dba59b42f4806d11f621b49058e9f05263d441cb8373196502760068d6b26b6012c0328928804701940068d6b00163d8424480231f1612343878f7080cb003414d8d6a804712240068d6b00463cac02580651ee201dc38e9639017d01960068d6b00463cac025848900163d842458f7f0f2229dc04e4023900a3d44244800d1ad6001c7a0800b1ec2088c13080231ee2122c7bf87ff227244ec7d383630c4e3a7c19d92048047002c7b08045000e3d04130800d1ad601dc8d492110ffe3b7474f8fa7037e05242c692ae801b002c7b0800d1ea23c9c3c98fa30f323e743a5800b1ec21b9c0038f410e22008c0068f5100c200e410b84471a0601941498f2b04c6027c7d3858723be359c86c88ed11ee0714852894f1076092491287a504620b7441988c70701027e006893c80cb001c7a0802300163d843cc8f9d0dce3a7c99f80611c16098c79588f7109e546470080071e8201840058f610072008c0e58ee4804731b4006c0071e8201840058f610072340c13380651e56027c006889b1142438c42688ff28c6028c7c581bb0392070c74f8edd029e46a42d48f711f4e4594375867f22924784277865f0b0a008a04fc00b1ec2128c6bb400d800e3d04133806100163d8401c800d11da23dc8a3884f28c6028c0508f8b0376070c08f809f1dba46a47b891650b7e47a2006c0651e56002c7b08039001a3dc40528edd235202047c5910923be3dfc7d380c50dce3e74524835b1d3e45f4a8c84ff1c0103160058f6122920c7c27e84ff1d3e3e741218e00814b019479580071e82099c0058f6125d21c447d1878b1f3a3c0ca8c8e00801b001c7a0826700c2002c7b0803912724d448ed8edd05ae0da40068901109e028c05081bb023e52a404fc0071e82099c030879301bd00360038f4104ce476c1b59351127201947959165149a19fc030800b1ec200e410b8d030dce1c6c8a485730cbe13bc0068933108e20f4a3185ce801b13bc33f8edd0436) (ReplayFast.packedGroup 6 0x20a4796803706120bf401c89db008a290c21089fb04560db43d98a0f02b21fca022c03f1052266c4f080438a9e3e0201cc8292906100432d8419219210745134037807e20a4200865b1336000401b804314e2086c796821d003200845238a61044a140c54280390171010e4148019004e276c07d8e0301ae280a01bc99b0002086c01f88291e5a08747a18019004e010c4ed80fb1c06279c20f822b141e00dc1ce89ca80870c044cd8001043600fc4148f2d043a3d0c68394830802196c0218045006e0e740258a7b150a108414f912506d64532025c019043e0084110821b004e105c569835f083a57d201bc25f1ea60a5c14c8d6d1f2e00dc38686e319a9011652e80390e5e550a021c3011336000410d803f10523cb432d8043073e0cecafe8a7c808700fc414899b0cb626641e9403f9472266c01f89f1007e266c36680190042463c30a80bb090a26f45198a21012e11e46ae403f82ea504c03389e913361b1400c821b0c5a531c8c786a7154a11cc54d85610f3a21e454f94b708b2036470d8e1d0932386201ec1550ca500ee66b90c88073105c0be8463272d008e10e821b0a05003632d882922bd00263df800880174b1c02a85b8801319cc4159592800f4ea4a06881e800b002c7b080071f2a0014244848f094212a47b88f7f1ad6002487e8e0f14f100260038f9500163d8400284a91ad612847bf848f1ee200247078f2a801300247a880050912002c7b080071f2a12847bf848f1ee201942548d6b00ee12947c590fd02863d049008e9f227e223485292e90b4100260038f9500163d8400284a91ad612847bf84a51f16122451e4005800e3e5401d9291000e002c01e8009000a13ac2728f7f1ec235ac01c803b1f2a59ec72d807d001a01847a08729007d00360038009001600f400284e509d635ac0068f511ec23e546658edd0bb200e401d8f7f2cf6396c0518fdd0376072470089b31cb100360038009001600f400284e51efe3d846b5803900763e5400680230086255c4ad90e3109a52bc8319217014213ec7ce8e01013e2182021c007001600347b0803b24623e52002c00b1ec200ec0038f950dc200147b8870b21a600f46b580051ee2018c01d800b1ec200e402180a30142001c7ca94c50e16002427385430dc2340c82094af0cbe1ccc4aa88f509de451c7a8946f0ae619fc46b8933128220f434885cf08f606f47a092ad04fe18a408d87b918a9010e0038f95000a3dc4385800b1ec200eca2a400580163d8401e8d6b007600240038f9509823e2c00287070d6a3e8c7a881cf29e6396c02e9066800b002c7b0803b000e3e543709159001213047c580071f2a00ec01e8d6b0086396c09e807d008a012c7008005039e07147a88edd21c23d0494c82d70231012e01e8d6b000e3e549909169251a3d02022c00b1ec200ec00394551f29010e00484c11f16001c7ca803b00163d8401e8d6b007217ac7d386e1008641042c1895d007a35ac01d80071f2a002c7b0805d23763a7c9118eb71c0206ec0e781c5009e3d448e78edc808700ec0038f9500163f147b0403f80be43bc2ec8edc807b00ec0058f61000e3e54370804b1f3a00fc7bf84fd007a1cc41c8946512ae25540188043008a380487190a51d3e3cac09f82c908ba509414692bf1f4e2d641a985871dba3d447c591f103c64ae47a0403d800e3e543868707007a3d0201fc03b0012001c7ca800b007e3d82025c04b0f1e3e8a025c00b1ec20b4c795803b000e3e54383804b1efe519470091b11d4d012e01d8009000e3e540058f6109b613147c58f711d46090201fc4db028613147c58e8d1ee100ee01d8f9d007e012c6b5403f807e3d0412f80071f2a341413982711ea201bc795404b80763e74004804b1f46001c7ca800b1d7e20d201fc007007e3e52025c0071f2a012c7a0803f84d6099401f8d6a8097097c0038f951a0a016c0378fd11e5609c46b5403b8012002c0038f9500763d04135826504d235ac7958f51106a012c0f384c909b6252403c403b8012002c7b080071f2a1b8402d803b001a3cac1388d6b106a01d40f3894b09b638043848f7e8077002402d825f00163d840038f950dc2341401d91891f461c1c97e805125ce380202dc0071f2a3d447558ed88077097c0038f951a0a0074009807b00ea020c72d8d6b1ee209cc7a892fb00760b0c02d403ba5f608ec11f83490d7a1afc8818257055a0e0a004c00b1ec2001c7ca86e11a0a00246b5803900da097c139826b04e23d447a08f2b001a00ec7bf806f1f3a1cb44ab90e3295e3c0c27d8e0100a20b240a08b9125f901be37d82cb27ee08f400a8013069e0d2412d91030d8e0ab41c18254807701bc7b880071f2a09cc7a8800d00163d8401c86e10e1225ac70089570076438c4968f9c80df001c7ca82731ea200341388f2b04d63d0412f800b1ec21b84682930705a21c24700406d80de01c47b8806d00163d840048d6b0072001c7ca895712b6438c42694af09f6022c700809d1efe24b4b3d8f9d1cb64d1c7d18707013f002c7b080071f2a1b84011901f059e3adc795804f1f9e3a7a04ec0091ad601c47b880071f2a002c7b0803912ae438ca5784fb011638040a0895b109a01b40118eb7013a2554852879521fa037a04ecd0500fa469406486cd090215bc28a8e071aa63e2a045c0071f2a002c7b0895721c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71a09ec197027a1e549e6413d93aa08ac8c78ab1034208fc4fb866903ea2b147f48a99033a19fc09e423f88261f7c21490bb0ffa110a117c69b0cde3f6c9b281f9032e03342d1422b8c2a18d43408123045e18d434086a30cca048c8c78a9d0cde27ac9ce89a50aa608aa117d4e915410476223844d089607d406c811c8457111c225861c84430dec8d3421f89ea016210ed57b0cd24a5209ec44d089204f210dcdeb27f1048e09193df145107de23f848103bf1af4009847082eb11c42d9412382ea463c0ef939d0245077e0ba90ba8343068430085fb158906864ea85f313ad053623f93930341048e0a6899d024627720a6c9ab029a27b20ebc46f08da004c96e41cf888e113407687b922a90656409858e82eb18b430f81950bde05d20e3c0df266d05d64ee8175137d048e2a9812283431e0451b41958c5a1a0c2f783e327961a0ca0c918f137e288c4ce8a0b0aa610842008195086a0e9c50a41958cca463c223844b11c2239448489050a0a141c3b180d1032a42645344195888e112404b84b2831f0f9441241838a2611ba0bcc3ff075a48749664175945e111c226815b8cc6058496d9584829b152409140bf88ca02fc3d986f92cb61d64b429136827b037c49385cc82774f5c3b181359322242c28641278f6620643ac86f88247111c2258cdd0cce4e0208ec8d90a0d045e05981ea82274e24499410b8e4a3892082c1090842153c33e8633225e10fc1ea88c1128103ae8118dcf04ce4032072cd431735038621193e281bf112c22688b88193560c100407b88ca1894338817f282e009c936857b0af20194074807b018b1cec27540bf8ce23c2c85681591326557493640bd8e86157427540bb8bfe03b46cc89930c6e24844d140b981b60a7c7348a8e815f47cc65240a5805e06340c980e72bb9028e20c8210813f027c0518b3d02ce2e22051c15f02ca2f3a050c3a1075e2dfa04fcbbd16f20584650408b8682022a04ec7a30fb1022e8b1823080131bdc3a7805880030004004407d800234c203dc001015d01e600080ea80e300043df406f8002094a036c00110b101ae000885680cf00043bf40658002214202dc0011055016600086b6805f0004017405580d6477201fc05906a900ee217842d04ad00ae2778a94804f15a4327943a8033159c353400180020c5400c89fc8043152c897401980020c140108027023a00ec00c879b0055006600c803e80a3509c028900b04c6372a028c27104ca361a01fc21d043654ca01dc001060a0084013811d00321e643ce87931caa3de42998f9880571e3c01540238046547a015c21d0436547c4db80238a66547200cc0190046087410d8e33100a1fb2011c001273a006410e821b13ca008c00c8001060a0084013811d0d9a0874015821b1c661fb43fd87930e8620e401490ff0372278c01d868d2cda2b2a01dc021043608743f6879300020c14013811d1e4225bc1318f368033008c000821d0436050c09f803b003200fc35387431472547c037868d056e37da01fc023007e000418b8064807f00040a187590032137c09f84d50a4e02cc18b830f043a086c343806d00ce016c01f8df109fa547a00cc001062a006401080bf277600840008315003202fc011803b00a2079c000813f1472048c15b806e80a30004011813900421b343ac805121de04fc0a1821b00aa1e4c51c967700de111429c844e80df000418b830f1052298a02ac6cd004243bc02a4065943620a451c4055aac22882028c001062a1b3400c80210d0a1f9402890ff017e186cabb92d91399014600086cd00520c5c18a814300a2507c1f287e5226a1a143c9813f043a0084015821b016618640d789cd100e17a404485e707a20d5c71286430426149c4ed80652a3e28e450b868d156a26e44e7403b800204e40a18317062a1b34010821b23f200ec01487930d0a44d43f2805521fe38940598619139a201c1e88357000a3c8c0328f21070a3a2a02ac21b1e39014600c80210d4e185c30980be809f137c353403b8002050c09c821b24863c7a011c02300761e4c027403b8eb20004187821b1fc600ec0a18139027e41d47428e37056e140453685310a4e0154832402380020c3c182821d0046050c09c813f00a201bc73b8e2f0bbe400a037c001028604e409f8759061e086c2998de500de1404536852f0a4e0154739405184363c7c2998e5e8047087410d80390f3a01c402885330046397a028c21b043a00e4028879d00e201e43ce8001061e1b3401090ff100a1e8453385330a5e0adc71381371ce501e610d821d0e8600e203ac4172be501c610e821b02263c7a037ce83056e397a036c66f03f21a0c000801900561a9485d8141090e47142cc898480cb087410d8f1b1e6209947ad406381ba503ca28405da08a281c83984a91b7d016e54f8067157d01563668e2480a30a847f68fbf04c63652027c21d04363cb47cb82651e85012e130900c808b408c7f682651f7d00fe53189e901ba2a7a01dc21d0436403c7f182631ba500e62d695451f6e09ac7f04023800204e401140378d021854a744001806e0c34181899b0032009c01f803b01f6000410e8a031412276c01c8a128077266c01b86d50d8a1b4418186cd2bb600fc20981df043a086c7238e4500760984220403f862627f201cc0d7048e37b201bca1b007e196c4cd821b0802) (ReplayFast.packedGroup 6 0x250c34a8543225628b418b89ae84b7091c7fa42538482006c32e844d089604740fa8276830b061412042338dfa11b208ec2410cfa08cc00d82410cba07d4226844b11ae250412d811d0e86006c120865d146a0a14511854b0d21047600d81f50482197406f89110896113446b8941110228d450e8317133a153c08e94470d22094c5148a050bee1dd47d08a228503202439e891500b109ee03888090e7a0bac02c42339052090210ec627079245bca6387c90e02202ca8a881100da479c3a2877d054e4b1a0c6c01b03ea1134225821c826b11ac0c641238f660d8200dc123003628ea089c9711add03de23280bc8037006c4ee40e981d203dc017401b822604d400d4185830a17fc2fc8635158906164ea86350be2275a00dc01b137e17fc517401b803620a40c28a1c8037006c0c2c9bf0bf218d451a401b82da006c30189be82db26fc2fc8a3480374e2c2c1865b0d721acc2df87e5000a1f544bf8935126225643028a230cfa111c35986ad1422287400d898314521cb423287431eb5006e226844b1282253446b88e907b6006a0b5c8290802196c83d8e288277143c845413582d6044c09a938b02fa105c0c28361153204ec27d81bb0cb605b499983c306c62a9c1ce84011052568c4738921134d05b619686b9088e003c00186ad1d223d7c0b6821b8b5625d43de4185822605ac09a939701a24e2c0be8417065a04ec27d81bb088e003c00186ad0f6609ec67a8e9102da16ac44a818527b629cc11982c91e35061632d8447089a112c4c4899111ae242c3448506826b04ec27d8447026a1ecc10d832b154e20a47b18ee30309086e32d8447089643d4a7893f901a2086c4c8890b0a1a1d8c140421b9c524f6c5324135827617bc10d90f529e205fc9fc85b901a245fc50e865b105204d43b1919514bd086e27d844708922a441958aa710523d8c7b99333232a05ec88892f9290a12fc4398a5723fa140a0b5c1130b0605ac10d427b80a645c20b5c1130be217f409d84fb0cb617bc223882902d605640be827b15262a2c3f287431ec63b8c403427b888e11343dc80ed22a616520b5c113027620a420085f10bfa160c27d81bb0cb6111c0078003089a0a0c4c4898f1322265448e890b11d20a2c2ca827b02d606147af93331e520ce41e94185851a1bf40c284750f52014c105820d07ca1904411428d888e3d8a13dc6b9088e1acc356886b10da25dc4ab87d50e5a001413d87a91ec6061637e8475030a1f3213dc44708923dbc7af827b1f250a2e2fe865b088e1134224844b0f661ee42c5966b19c23a4c46b86890a0e3a5406884b9272e2a2a141c58309f6000c35986ad08924f5c40b80ed0f66162cb358e9326663a2c119910d12ae1cb474c827b897a023209dc13b04f628ba13ec77d00d909ee09d821b105217f432d85ef0cfa10c4223844d0892112c5148a2325562844076898911ae33dc67a84bf04f5086e12d832b04f904eea7893f902762a846f58aa90bee01ec54e413ba7f20344a7890f50cb60a0c10d813a850719f4414817f0cb617bc1418a2908ca28d4142c5f714450a0e223844d089633d42dc88d71a650a0687a8a0480f7157403d427f946a17c4517427d955217c4553415782fa055c9cb8079035602a40f5427b888e11341ed8a11143a03b43dc898f123a16540ac81f3073a219213cc54b0d29068618a83d08227277408981a1146a096e31a8a1c8343048c12d8a3b0cb620a413c8a350892112c01487750cfa151c0d04279946a2674514941f07ca57ca12dc24104b628d213bc67d254d096e414941f005210bc3ba81051415094e224844b0cfa14ea125c7e50d0a2a0450541cfa1664f5a0d4c921145904f63c080288227277409e8113065609040d48a1d0cf611342258401039d04d6223844b026a572a121c62f0ef506a6091865b0cca2b020d2c1a5035201e209dc447089628745028a29105204ea089c13d024619d408994e1117642c481c8a3b02b22874414844d145e36645084113827a044ca7882410cf628742008242822726740898a2e8487196c226844b039f20a495383db2251044e120867b0cea426c95595cd039e196c22384490486044c3dc8cf519f233dc67f86fd2679090e223844d150e3f6c0ac85910a9e593a0e7c65b089a112c4148243039e4a9c4a68a5f07b63312089c447089a112c33087b9022504f609e89be8493104c9ca41a1943e14ea09ec5bf048219ec124813d143a111c226844b0cb620a420092a70496068467a8cf9037e169c670424b889a112c50083db254d09261208249027b196c09e424984821124226867b0b9a20f44a28243143909163b1850c8487196c41486928483048c51d422b80b647da0e3c29f01c106860918447089233e467b8cf5097618c209ec123147619ec2268449062e26742a7813d0d22282c4a094cb124a1f3ca9b413d8892112c2a781090d22243c29e4123824608ac51a4123a31e288c09e81a1024617cc0cb81c70fbd068609e86610456463c1208ab30a861a9c2f781230fbe48343e7866f13da07d433f81a08483150c906866f0cda09042a186a70bde048c121867f0fbe1f3c0d042438456151455d424183ea15144f941c78eea1f3c0e341238246287209ec123027a2a9c30f813d024625e4553413da71a04f20e3c44d0892112c33f853b1256172a0d0c44d0892)) (q (ReplayFast.packedGroup 6 0x19f427785470a79028e02e806b0145080e57a806b80860174035825107022e7c32e843f1286220c528820302b250f4614438180d601745cf865d087e0dce4a18883049d0946607806b8a9e010c30c805d00d60dcc32e843f1286253444188e919ba423cad2944d069205641c0943d16a2094460f438196a60944610437fa2365a2ca1e43738cb619f430c8695128625344c588e92a160d243d98b9d0fd61d241b8cdb5172901ae021805d1736197421f8943129a220c4c588e919ba423c609865d02b250f460a8619224a542c5fe858b0b1a3dd47ac86850fca10bc413846709725724033404380ba1a1c021865b00d62c9c58e8ae90a9619f434a894311065694a268b2b15b2184444195a51656080c0ac898b080a2a8c40b911d0f6619c42dc856f22263c7a035c04300d60b562a58afa80d701740218af515c6196c33e86951286253444188e9211e51341a4815900d62b4457b825187825292035c60f0c3601aa127cc2b181e56945cf40898c1e15dc34287e50112430485c85e28473197432b8bc8830f179c2f181ab125d039e2008a6a81a7034c073848f1f85039e7b484a91ab9034e7aa8f5b093a356a052c39f0fe1028e5718af52b722bfa035cad715d62b7c0af8b2080bb1064052805d0ce6061c0bf821301ce0ccc044405d814a01744be81ad01a6028c128824f25ed0176052868700d60dc402e406b8c361f9420c837f0e86028c40781a703b20dca02ed41f07de00a43be813d014a0bf408c861b0fca010c342806b2aee179c05180770afa004c8b3873d101e201c1ce87b32136196c57c846f00ba274c592406b8c3610640d581a701ea24bc8fa95c9019e01ac02c833304720b52052c0a507010e167c98f291ede494c6b443818086426c9db86871f1a186457d8afd0ade15447c0417785be3cda052c0890c1e1f9434285770bc602043398433030e10641c0817701490e0620c843c86e703d41054371a13615ba051c61b0fca1a141ad85e70afe028a021c0430fca1e54860429d853a4ccc273436d95f617f457f436b8a8e2cca1afc54715b9028e07a80a286a70d4ca1c435b8c864b7a1abc75700b10d4e9d58f4e86a30bf408c434f89ee016a168c2d101d503be82489d101de409205dc16501750d362349654869715f43d84025804a15fc9b7434987f62b32199c1ab066503d607380f4867f370434a433d8f7230e219cc39f0f72274a19bc24706f90cce0d3802e86631ee40ac831d073e4e3a197c0e7019e1914051431f803e004c0c9430b80da1e04113430780da592a17dc5ff22510be645483fb08420a7c198883281eb03d401740df8af6037a16dc095075e074a155c94d07f62b9a146c40504090a169e6824b8f2a065a066c24b0412092c0668285160218b4b3182db055630ea142c24b019a471c5d3424b9886092c580828d18860a1412542f3883257820c0c18107e50a161428b008497092c1818c2c858f0b1c16542f18cb61a5486f93d68497092c61642ef8c4a02fa125cc43019a2c04186824b06562e9a176c2570d921af43e6942885bb18f49a442db82123022168c2732a7503360668b54859f036415342a186020302066c0cd0412094a066c0cd27be094a066c25305420332001c0030c190b2e00186ba858f000c41b42c3800620ba150cc3b080230245808fe9231e09fc6118c35074e025c21a95212a1109fe2108c08819b2d5406682a1060609fc12982a3174e2c041868c09186a2fe408480971b0909fe1298ba7060630ec580957d110223145808c090d521f7c3e7868307c62fe4183827f1812308c5f38c1708460e8c18e939e856b19843dc95a685430334150825285630a7c54742a197962c041048c8f05420ab608482ab81b21524153d09129a5033612980cd18590a8e314966285434f7c65e429b88ca188c05e42978cd24b3214ac3ad2c550a4e2118380851f034422b850685170c74af742539886094c580828b185a0a3633e88290802196c3c2854f225e107c8cc8c22824f049c40b428b960230b4142cc091052270c89242838aaa1a42129cc430606094a13fc41104ef10a49f5425396aa046418684291602094c2098443062630245fc8be70d52153c08480951876393c693855d1449094e1868b01174e092e60486d317f108be11283a11f7d03369c293650cde07e434181970fbe483485d80cd045e4fc43294241a6e64e8211ac7e3146d086e3b18062831b151c897416f8cb605ba0c2c73d0f3d05be9eb90df130505b608c8e5c801708ec9b8800a823b19644c140df82ee50ea00dc8c51162107c1239540801f15f402c40038036090432e81f5089a112c0078a350cf6000c46b88de80070904129800f146a17dc511827f02da006c0018a1d07fe047406f8a152b460e7c1d28a1113fe531c3e4823523de28143b08a2881bf0904129800f04fe01f40b6400f801e006c0018a1d07fe0474506824a801f006c120865d03ea113422588e90cfa18fa001c11d0036090432e81f5089a112c13b8635146a17bc00d80df03760474120865d03ea1ae40078003089a1ab4225867b0be2063446a8993215a1ecc1e68811101659bc19e821b02dd037e08e801b048219740fa867d01be250c4c1811d00361034120865d03ea112c226867d11aa264c40c875904a6061431f888b29a603440c681590bde42b43d9963101be) (ReplayFast.packedGroup 6 0x39c2ca85a50b521a1c14781b3062e15fc2fc867b0cb213bc2a386911282250c4928909031211e4613856b19d63c1446b86230ae630aa0c4c67b082e196467d85cd031230aa2d4c317185916960738317185a169418283170afe17e433d8659181e306c6008547063a1a444a088c5066e0c545ef45a5862e30b429dc5f90cf619643f391990eea1df43c08c0f09de151c34889411286439c48d853b09b611e46158c2700e2188c7b645a380e215c22cac31701ce30b42fc867b0cb2151c348894311060c3c943457f833a306a2b8c623100d13ae2fc86590cf61a444a18883061a13aa147c321085a1f9c8cc87ef0772532c3be878104f618c41ac41898ae21f240c4828e8ab70a7c31d43b787520eda29fc317019913fe2aa965089b71ee4ae343db87b6156221cc87f0ab10e5618784be823b1f248e0411181ce0e5426d84ff0cb2047433d85f90a26250c4c58401211638a408887b30fce46641f1854729961df43c086490a7e0a042108fd4823b19f4845811d0f0a151c8cc82f118f5047684584010cfa09fc6118439073a0472289c67b2359047632c87e707c64664324877d0f020a043d9950b023a264a27fc67d0ab5136e07384db0cb219ec1ca85f90d26253447482fd061213fa286c421140113fe1e9912507622f6226dc30f01990a4e0ce8292872b14342bf84db023e0e542fc85550cf613fa286c57f09b60bf408f839889b7047c07380cd0bf2155433d830d09b6104c18985130f0a532c213919906ce1ff42ca850c8a2719642fc85550cf61a444a388630a7e545c28944db823e040426d45a18ab230322cccbd90ab22ffa2cac19d1e2116260ce8af68b0f19f40b7457f8b1215fc2c3867b0bf2151c27f45898afe161c0738c2c8b0f039c18b8b010cb219ec2fc86931286262cb0945858ffa3e3219bc423066d15fe186830f15f10a3e3398213051e16ea2bdc5f9140115d61d683d280d701ac34945698cf617e4b1586928ab7239c08ec92102390cde1d483368ab30674296453f85e22faa1cac0e701990d66407839507261d1439c882c85f719f417d42a985520d6229ec41f183d14b604a83a903a5146e5d192cd182514665b48add28822cfa155c67d05560472073d42101cd145e2aa921a8a270bc45eb450f95c60374578450d85e22fba088ceb917dd043e0878111005d141622c93ae8a0305649dc44ffa2662fc2275d2cd28a22fb2271c9211169137e21182472bd509069eb876301ba0902073c63501cd117e2aa867d08bd13762a389c08597443c16544db9c06136606d960689ab19f4489811c89a32d1c3018c02899f1c8c41641779ca205dc7c344cb8996036406d8bb2899751d457244c78cfa0472226c54f08990cbe043832e819f1f0c067401b874a006a262c829134112ee33d84ba876704f41d94347880a0d1a1acc3592ac90c2e363830a89870f3c87444c18be2467225fc043019909de2078276897b103488e44bb8cae449a25cc66b1c5912260dd89ac83431974348413b88423012073c13b01ce06842a58c308343039c2a781a0888f196c22341a181ce486c3a186190d0a1f9440f8807101e44d409e877d08960682243c65d07fe28021a5c34b005111ee171853305c104ee2a380e781ce20a409d447788960f1c404446b875a258a22dc67d0d2104ee09d8b4c869704f43be83b28277507c1f680290eea1f9489a865b1852306c09e877d0cfa0ecc2778c2b0bfe1a444a0894321ce22f4484853f01462be409d834b00b21cf44038619184e11649d7876308b504ee3d9844b181e101c0b283a3217d039e23b80e716a2196c89a867d08d6307a073c4770cb2039c5a391350cfa260c09d8bfe81cf039c23b400d8842003223bcc0108ee010ca0544778cfa30a4178845a88eb1d8c205945101ba221c456941c88d7535484544678cb2195c5c6400d8ec60032073c4210cb2039a22fc69110ce117a231c42112c9117e06d958888bb0ff48a541cf8802073a22dc30f17e1115612a8d6e889f1ee41d1831d02ca18ea16cc2d906f911362a38b28889755e43e380588893101c6394205881a0812223c401140111161d08e6086530ca402c44438d3e5522220c1911d41105657a95a515c510463be805887b721fc4a2869087ab11446e743c38c8247221dac1f31dc6139a168cf1f05a2363c1318fe485a309b4b2e404ba7de012c134955e80973c8c1308f38808b0114025826904de3eda075c0eb05a236541358fec8097012c7f041cd838634ba0dbc1b71a5e35640e68d6080870c34021432fa04e406a07ad2031369033e01780f5019d0a96152832e80870ed4021882915f10eee86795a6868f0c740af8346876b00a4342941902320ed4051854f08a90ed64148042876701c411b404385fa010c57c8043073304640518e5c8723268c48994ea8193046472780a38212300202ec64329fd010e02e8043014603221c0c7c70e7a2042064c0c915c50d363e5834c86cb15dc2f18081237908de30787e5100e1d0c044420394ea587a051c0a300860326abc83ff082a1f94a0f90c1027a0fb41f7841d0efa016411b87c70ede336c1b280d1073a056406440a380ba0bf432d843f173201aea76894c808701ac57c806b0cb6010c051820307020e444a1894d110623a4a26834915a22e2c57b43918cfa260c1bf8afc870301740358ae284a3))) (q (q (ReplayFast.packedGroup 6 0x11fc5f4823b02720d5c8fc423b85a259640c7823b056e38341318d1884771514643418f9ae2125c7dc404b860a0c54187804b0ad61e540a191990052063a025c305062a0c3c11d81df00120bd418a879f1fa2012a17ac31500120bd43cf41df83be49240ef855b0c1b1e548cc455b860a0c54187855b047708ec95f80150026529a2adc1df062a0c3c8cc913505ea04e424291f886af30641128bfa85eb051417a85de84ab089478f8c37013634a42988d7283bf0c1418a830f07a2077c3c987810f2a095405980a903ce43fc1ab448597f6175460c4357aac230da12ac145047a08ec00a9490847b4ea42ef41df80120c54182830f005200ec2b5879d0286063e61b818f0bbe45fc11e80d30d7a11fa0c7d2f704ae09540ef80d280771e7c40087fb0e721cf4410881f07da0fbc324864b0f620d5a004c30f062a0024a30878f060a00ec0c781bb23320f4201dc03b245620820c7c0630f321e6c182878f28c200241e080290c1a02cc05481e103ce1214106820b0c82063a242c4852ba655842ad460d8f320c549f385df8fda2fa22d7d0af1e3d167e41288210c9219043fb85b68ab732146528cb51926133c65d4009861e00220a8c3af07623272004d461062a1e3c182879927ce00248cc80291702095c0d987551dd63b84779826517d1002618a93e70f320c14a30800900fa095c025c04b17d1002600483050f1e0c54a30919904ae156c1f2820b0cee05422adc315060a51843c7919904ae0024412864102a30c549f38799041a012c30640098f1e522c3cc8305062a51842ad817f083601f4313880f1022480c0a885af00e2167c00487510ca620741fc455ba7ce51842ef88210ab61bdc3fa80f48ab746644088c9b04ae078c2ad8d6f2a3631822efd3e728c21074216803b1936156c40886f701e9156e0ac85ef03c635bc6238c5518d2312c63585df0f72102c332855a8c1b311c62a8c6917624dfc635414f829e4582304d4052a1e0512303d17f2bcd181695f87348bd723840c445e9875a31522efcc55063a31722eac22517d1173e8bf93e70a550be6059855f0289080644182f9040116f62fa87e88b632374a8345ad844a329a0d6c1ad0c3607c20d2c62727f205fc0d281ec8b572fa41d28c248b5302a401745a5816618bcb164035816600d22ccc2c328e514ee0848b468a1b1d8c9eb9501132113ae33f941a872719fc2778545249d018e031830d00c62d5c181831707262da45b7850d15b90e4e18b823f02020e4c0cb8795231e37d42758ad08a1b08fc59f840901ae0a7c0cb87750cd253ec0848881110e04a445888ad05ca0ae4131831316c1018e03182fd0a19146e28d83a52215146e5ad83ab16e914365a8850d1699145e3dc90a28a1b2d5c031850d168e0c242008ad108422d0c3418fe9023204245a580070a920e9412384351cc6237c3ca8a41158d1436187806289ff0e9421a406396ae082403144eb8aa62d3a031c06316a22d1c5a286a915a1137627781090a9219fc9fa42358f0208d2031cb5716a22d1c5a693cb168a1d8c0318b36899f10841cf831d14b2062222fc3931c050f6eb0c8ac91b2d0e4e1c980db01b22ce21c9cacf01ba2b5216cc7e5146d0446088827b05b204440738317019a0e4c189865b0bf219f460f8afd17c6153c1ed425384a609ec08882d9905230a2129c27705b21a1c073831704a617e40888393076e196c22f84391745117e0888c1285b3044434380e7062e094c1c983b70bf2196c1898c9918b62f041d782d888730e8c16cc2d92599109e21c894481171bb4045427b84f6039c0d9811118763b7c1dbc19d183d0a0e32d95ca84f70a0c08880e704f630ec32d85f90cf61f9ca658c13180a30a420383ad0a1909ee1db80e70d0e0c5c20983bd084e09ea1dbc65b01ce044461d85131286220c28d828381ce0a0a1b3c87b0a5906261fe90a682230444414818885b746646cd84cf0ed50b660af87828333103c9ca418981ce06240cc80cd0bf219ec343865905b21e14a65844d0f9e1a444a0892523320d9c2bf8ed31da252e42b7862318550b660738189033203342fc868705b60b649c58283036615fc7698af90c6215547689487014638f216cc0cd0bf219ec32c853b036615fc6728c0f1836300457c831d080e108c1d185550d22250487388c511a6028c16c95b285b706240cc80e7019a17e433d8659173e2be427f957c85071a1c14741998312039c06682db060617e433d84290cb21a1c0cc828f078a0c4c0d99551076e0a0c18985f9128e2514431887f08be16621dbcaf715e60edc57742db860606242d284dd0d0e039c06685f90cf6196413d84eb062617e44a08947128a2314431887f0a2e117c5fe82db17b1117e189865908be545c1868bd68a2f2bdc57a8af315de0c7419b427b882610a418987e723320ef41868517233e1df43c0832704f61eb40d881931722084a2d2c0e7019a0c0c0ccc19d033217e433d86590d0e0c4c28b8bff17ba2bdc2a389b12a2d145e21487e723320f8c1de877d0f021e4c3ca8649072e1d4c407827b05024bdc7e886d90c621bf427244eb8a2e1a4226ec277061a040407380cd09ba0e4c0d98de909b22b8c90d84ea872710a43f39199272a0ef42ca94cb0f020f9c1c98313105913762fc867b033206742ca8b9d09ba30322cac4290fce4e541de95b08313) (ReplayFast.packedGroup 6 0x14cc29890830e4241620e8c53b15a1058e2149529078a089c3be87810f26548c02c411d84ee0744414816303a2055c33d837f0d0e0a3c5a581d316a61f2416585ef0bee2d3c3a1811d100e0f1c915965716850b2e200865b0ee5074e200865b084219ec4e441d1969a058e0ab837f0a2620a408885130bf216fc343828f036615fc0b18c2b27161f245cf8edb1da6204c3118ed7184e1dc45f886d30a962be42b28ed082c71a1c2898111051e15fc2df81b30cb6058c5f8877121362e7c76b94eb1026559a0b1c687051e306c211857f0b7e06cc2fc829f0816058c5cf8ce529d61fa4440892511a60dbca5c41638ae61a1c088828f1836108c2bf865b0bf219ec0b1869103a222cc49385cd0a5e14c48c041d18a86044433a84170ae61a1c1478c1b0afe16fc0d9865b0bf219ec48d81d101e240fc0ac859108ae0c542928bdf09da192c12388b9000e33a20e8c54f15f1058e20b85730cb6286427d85f90cf625044a18945124a246c4c5887f297217343e787d10fa611e4613874302c61ecc404839d078e07440e98bdf02b2025481f8af882c7102c2b9942d0b1e206c0b186e722921d6c16545138cb6144c4a688e9224a1a1c2df828f0a7f06cc2bf8ede88ef2fc4615899f173d055e0ab84770a7d155e39c87930f324c3402c44878aae0b5223bc63502ad0aee39c806482af0dfc15d80cd185a055c006830f17f1055e0ab8c3b0577055c24380e683df1d0c31780b32c4a203c14381ee82af0dfc0ab82bb072b20a461642bba26a55e43f2813d0052112c3ba877d0bde186432d80590e7a11dc1ca8829046f19f460d8c2717be2fc42a582bb09bd055e1bf8157019a30b489288df1162108432d915f0eb210042b2867d225e152c61a83150fde1d0c5f38c230f3e0c3c12387752bd62fe20abc1570f9208da2eacbf70bfa2fca0abc37f02ae17542f7844baaf21f9409e80290efa112c02c873d100d055e615867d0bd2055c5cf8391090e2d320abc157169a268c4a088b1226a00a41878c1b0eea2fc418a84df17bd17a61cc8af88bab10841e944538cba195c5d243d38cfa114a1bfcbfd024709dc1bf8433024610cc6008401043a121c6038c0909822534474830905b62ffcaf895a282470dfc60081230baa121c60484c1129a23a418a82db2be20f4a091cbeb18022bcc24380cd0246175610e8c06824719ec200865b0be21304a22912912862e6420f898b082e05f45ff81231c51173e3a1818e890f0f2409e8487005216be3be844a89a3186ca1144878c3653420abc61b02ad0dfe5fe827706fe10ce4148c0086ff2d1c219827b18022e6424385f909a217fc604837f180d121e343828f17fe107c1d3867d090d10ce6008687051e2ffc133908b1812239c49084330cfa268c603428fa26a0a3a17bc46505ee56f446745ad9226511a213c42704d112f62a58695097a250a2bdc479208d156e21182e089d30f7419b44e38e7e54e2241c0950711116e2a58bc687f317c42fb8cb88713153c08491b704d102fe2ae80be824f188c0934385879245bca638627215602c4963435792421a42016c54f00590c6e4a084792bf10bae3f082ea85a3153c4c342bb89c61a4215bc3cf06310ace4e18a0c84e7195c21f42698a9e116a133c67b083e1004414865b074e15ea01dc065007509863f3919910121df43c0807084ab15ac0a5421f8cd2573ca5182b302e5063e2b5962482871594af44009862e002209bd1910b9d032e78f93e71f51002660c831517d20024617403b8a4e44ac234821e801304dc065830f00762fec89a842d0012159418a830f0c0e0eac20082251f7e18140a1845d11c222a4acc80d11a56208c41283890f2600e201dc13707560c3c0658315009600242b28315061e181c1828fbf07a200ec3c98781275200e4059848303ce16bc61b413787560c3c3ac818f0285032e065831517d1032e06583ab185d032e617813710260c3c3ac83050196302a0a8cd2b07c5032e5fd8421061e10040048305044a0a7c0a8842d0aca46641f1864d1a5603c4065841b2ba60fe418d886882a30a7c1128421061e10040048565062a181c1828c25048e0c744348d0d1a164ea401d4137860a00242b28315061e09541ce8c9b02a20eac8cc8b8718fe1e4c3c782250c0e04da12acc2f02860c3c0c7cbfb080e089414f82bb115217aa0a1c305181504de12f818f026e110c0a1423d802e004c0dc4009862e00220c7c18f04de0984805418f9fbe09a47da4141856e050413482731b0d050680582671b9504de09b814104da09bc6e541419b2609c481041379f7a3f7c1398d78801304dc0048315061e4644182813f028208f43c987430e7246640148c371936095c5f482d108fe2fec2a285ad031d08f609b8009062a0c3c8c8813f232e2fa209bc009062a0c3c8c88305027e050409b823d00c60f443f391990f260da408f80050bbe2fa460c8c3d25ee0e1cb05854506ae0e1440184e904aa32121abc7d70f463b543ed8f68847b002418a830f23220c1409f814107820d5c01d879304790d5e3cc946104ae177a0a1c139028647e217acf851aca072c74d42b7a042364c1358fea838b3a5c74381c51a5d08ee02b847083bf370c83c826b200d05460a885e918c1012e2ea8bfa8013012c3c9830f062a4d9c3ce81df060a00243a18739233200a464d8c3704ae)) (q (ReplayFast.packedGroup 6 0x23a45cc830106e1087e19a821e840302dc14d41d397e2510c57c40c5818a2e7c32e8067181e080433e830503a615941778c270a961a544a183151106262c0a18aa31e3d074e5f88c0103a630a2120cbf1048230a2062c305018a080429d842b08cf019c233883f17da131c2abc94d11d20d2403e8bee88cf09045f5442b818a0c141008c0517ea119c5fa8c0508c6237c458829f027610ac33e869508f60c545f1824700fa307a29dcb971746110e5cc81d388ce131a062c20100ce1124182856501ee196c01081f50c4e022403e867d018a074c11385f704fe2fe417c8c22844f07d45f98c8b05f230720e9ce7f20de089c0e9847e818b019c1bf844306e900865cc8ba1084219f401040278aca02cc2328625018a29540ac80270a7650ea229c54b0af5110e60885f7182d10ae32e865917450806100837380ce2e7c60795b918550be61ff842a84730c1497b4201840208e417c857906e6131c5fa43738af20dcc2638c3886e75694441830511c2131c2318c0485f3019c5f68373182508e61008ba300ce2e6c2ad84c6840308e42ab845300720fec22181f50af256e45fb867d0d2a152c6198305180e118c470820101a20be22afc55f18111696210827f0abf44d45ff444388a62e942f88ba7226a1ee44fa8b9c8073019c60a85f10bfa305c60880b30e8602f48bf831517b6508422180388aaf114c2af85572d2e15e64a185a511061b2a2adcb97062a1b3a1b9c83f0ab508e62f780670af208e433e83730d250e6e216839a8af315e42f784530aae16b45fb8f9f2b4916b62f796970b4b250c4a6888311d256946da846317ca0c04603455788a619f4349894d11d2155a2bcc5ef0abf019c5cd867d06ea156e182837e819708940654557862a0dc229acb9f2b4a30aa295c62702fe19cc8d185b50f8a58d21eac65b0cf617dc00883d50d1d0dd6210837481ef189c05980f688570c741cf821e87ef370426043d3844a566211bcbb3044a2eaa0f7c3f70ead048e1e485a480cf196c19680d30792019c0ab867b024610ac13b83d3046e17bc2fb85f10a5630cc66681ee8a57087406941ef985630cc5d2840b0842295489781590a8607ba11bc3d304ee0cb4033812308560a7c06983c902ae19ec349894112862534458898b11d2118cb1f93d70f6630a4955821d173e0c54615951503ea13ac16d8bdf046e306c12385370ab5119e4a1894d110623a4231960287a709dc215832d01a60f2403381570cf6048c23385f70be208746158c3308420f4a233c29f01a61a4c4a1894d1152262c474846315f2102cb1f93d7288a1ecc6148b9f285619d420b817d1cdd10ae196806702ae19ec09180d304ee2fc42108401225217c410e8bf687a727ec3d9951486db501c0694361972e53c45f8406781a6019c1808a7e80cf034c03386c3283101be0be841703f20c84215806f06c1019e1e98067060a2b8a033c30503ea019c1e9865b15fe1e1433e869328422504a658fa5160224943e7857309d614d4a9b406787a6019c1828afe80cf0c142f885ef01a60db458083c900cd0f4e08f846707a6034c1e494430bde2e942f885fd019a019c5d0446787a617bc06983c917ee17542f880cd00cf55e43f28067246d0f4e23385c1173e4f4c5ce841f07a5119e2e084670cfa5112233c30108cd019e3a0806688cf2fc406983c917ae4f4c5f783a51ea5117e856963f172d114626c8d8317e90f563d9960e837306e41ea8d94837306e4acf8fbe837309b42288fe081f74e5c9559629172206e2069c0d3065a0bf408e40d381a6044407d832d023a17041a6c829169903ee069832d023a0d3407d85ef28321924a6d830508bd03ee06981110cb603ea1a6c0d30222119c33e80fb069a17c45c6816f16d50d36073867d171e05bc5b640fb8cfa1a4c4a1898b0af1034e07d85ef065a0474069842f284254a4a0c94cb0c921f8c032878700da0d340c542a996aa17dc5a7418b96a617c45aa40fb865a0474343818b085e1e14014952929961f8c032878700da1cf43e3879f0aba0aa407d863085533e244098f8483170cb408e80fb065a0474343818b085e1e142d6418b865a508408e40d3865a047406985f9031503ee9c580fa83171e1401485cc81a7034c196811d0d0e4e2c33a8417085e1e1414780292832532ca9481b30fc601943c3830100da1cf43cf855d0a4244e431882111da635847c1851d15124a0207dc7c90ce210bc3c294192996522ca9486490c961f8c032878700da1cf423485bb0a561c0c182818b055203ea23bc73d0aad034e196811d0b82157c32d842f0f0a5064a6595290cfa192432087e300ca1e1c18083070e7a1f1c3cf85430aba148489c86911286220c23b84690b76034c0ac8c27211e2e8223bc82908ed157e2af85f90bde0cb408e844b0b9b0c14066455f8abe0cb408e86870cb61734147867d0d2625344748301211653e45ee45cda8420a3c29f8c2c8b5b532c7c695290fc618c43fc80651af915e65a893d7168906862d681a08abf0cb42e0811c8a4719c4b2a965b0a4614ee2bc806487b758641ed8ac914b62af2299c4650abe138222fc0e7019a19ec13d845e8a5f371c6a685c91b5101be8ad806e8a331ffc1b14513827e3fc2276c6f12a5507360df81cc88bf0d7c080845f0a310d7e2a7835e86df217412642279cfe4164298906e83a7) (q (ReplayFast.packedGroup 6 0x2fb45cb8af109aa2942008c0ab17ea00440a280e501562fcc2ae82ee8023039409d81450cba19c400880cd0cfa12f2008c00d079a039431381450cba03fc4a1898b081a205c3d98010828b039400680ab08620d82055c00d0626003407294f1027605ac0a280670c4a002c0b7865b079a59343a182430f66117c4c99095288e2bbc02281b90e4e02ac181825882df2e541e68743048608bc02281b9173a0e3c0558303084a0e34676416b8276003407294f1028a05bc201800d01ca0f34313863502d603320b7cba128862bea0b5c48707a9051600680e529e20512072c0e517ee03940338bed001a0f340b5841306064e541898beb17de57945eb824707423fb4a8782570e7206e20b5c00d062e2bc40338bed0cae2e5c53a95a481cb00340b58413079a03940338c1506264e54af28be5045e30820b5c0e502762bfca218ba482a308940108dff183d05160338af508562e6a072c0e50be2003409d863501990396006832b02760394066861b1f19039609d80670cf613044a1888301ca5114ad28af481cb13044a1898b00ce039209dc3170019045e3dc8763044a0eea087cba70be22e92016c2471f6d00360068bf10b0e00b2076c0b301c71d0c12a40c5862a02cc3a1818f0c5e03b2058c67b185901ee6078c2d0f7217c49a7402d801a00b4614402188060894062400d8cfa00340168bf500422bc42aa806717da0fec32c8695129a23a41a48a0d17de4f4c5f5402180420034033802d17ea02c45fc807b016615ac3a1825522fe0c542a3951117ad01ee0338bed005a2fd40108bf300f617542a88bf71b821a5a058c06717da19641fb8bf702fe043c5f7815113e900362c3800c80f705fc2bb852b23ed0036016802100ce003432d8c1301622bf403d8f4f0f662e2c4fa8c1e80f701ec0d48992816302c40bf8611287247dc02980e306a60ccc08b40b19826196c61c807b131e22fc09d80b117c504ee3dc83fd044a0eac86683448163186c1e780b1035a07cc1988c1e801b0084006817f005a04ec0668c3b23ee03442868305181104ee33d816f00420034016865b02fe019c6098145027627ec0a8c7b32ca645fc8ca4145805a0c1457e93d30a7a0b42006c02d00ce05140a880cd182e01ec0068995181223a417f8db517cd05462a3867b05e1051661d8c1307ee30e2087c3c1034903b611c8d7480f74f5c714833d182500e6059856b0e86063c90c8144805b00e45f8807b145a00e40168af880f700e401080671286262c03d8c0f080603b432d8817298630aa03dc02d019a00844a1898b0072019c607840307ee196c40c881718561ecc3da817f00f6189c2dc8c2722fe17dc7ec8ec3044a08a4045403982a228b401c810f00ce155c5f64151805a00e4578410f8072043c0a8827317ed054601c89431316019c5f680ed17ed043e01c802d00ce2c4c58b8657021e1304066913506722c52087c0671b822c4a01cc02d004200e42a78067004200b401c810f02a219f432d83fd0d2a44bc4a68421083e23a46da816b180e01f45ff416ba7a60c045ee410f8cb6043a0a8c54f00ce195c08786570cfa0cfa087c3fd0cfa153c8978421083e0dfc083d3d3181900e6033867d15ea196c0838aff00f60b5434a80391299041e0768995007323a42318db500722bca062c3a12b8100b60168bf1005a019c18a8143181e57445ef402d804257cc1f283e729c2019c32d802d17da2fdc3dc80ed13ea264c5f7892128f613045fc402d8042538432d95f307d240e40b881592b9a03c40338565062a00b40a18107021e054406287b92ba22f92062c9fb02d61084062415186fe2f6c231881511c2091c4c58129981a0a0c3ac8150818b0dfc1d58bd8805b49542d48144804300840168241004219f4016865d00ce303c5f881d306e610142b282ef184e152c34a89431106262cb1e8819154603443ac8fa8805b00845cf40278162575a010c0270042080c01380c50232009c010865d005a2bc44cc802d00ce2fb41808db517ad00b601380210cba019c01688e111ce220c490908f2c3e50dc20a815901a22bfc33e86930d2a17bc2a195ad05a900b60138021018a041c033802d1b6a510c01cc30115dd00b61ff865d15ea035ca1b89651fde04a444383d9115a0ae4136830117b5009e0108027060a00b401c8bf52b72119c5fb402d8042009c182803903ea00b410f807d084220fc17c8c1e843f1d84602403980ce2fb4609883f06fd009e0108305004e2fac210806717da0ffc32e867d2b722fdc03e80f717de089c044839f17f217dc5004027804e1974016867d00fa03dc113803911ce248413c40398692118c5ff402d805a23844a1834908c6157c2608c06805b0ffc0fa888324b2423cad28c070842087c262402786fe10841ff865d00ce19f41ba912f0bde152c01c802718210086010802d02020cd4571402d80422e5c5d183050885008601080c502322b8c9e99421173a00b40664021860a2e5c5cc846311c2262c2b283fd00ce196c072812700410cd62288e0284071974101867d243650fcb04420388a2080a062c0c5066a074c5cf4371a842033219ac335018a0dc4263842b0cba510c2ab843e898f10ac32e8579087d10ae033944317d90dc60338af515e256e457f81f500fa2bdc20f82f8866b10040628ae30cb6153c33e8067173610fc897894d0842) (ReplayFast.packedGroup 6 0x91c211882918522be40518c2718561d0c0bf86730426034409588c92bde171c1be4027804a033401382fd2832192409a80f701960e8433d80250cb6032c3488943129a22a445e88e9007600d431391a317e22be43d981508077196c18e80cb006a30a45f8803b185500d61fd9530804f0094066803502ee10cc07b80e501960cb40128687074203c401387cf04ae0bb439c9580806b009409a803482ef009409ac8290899045e0128829164503de4148c1a81e319ec145865b06ae232a01ac4330196009408c80f1065a1a1c20c80f70c5e0794402856f041600d4164951e81ef3dd43ca879d006a05da078c0250631039612380cb90522f7a055d19126d20832054c78903de0c1a013cfe5004e3f9a01ac41921ea095c003940d0d921af432087cd087a079440340278c5e15ba012c317060a00d408980cb004a009c89a8029283e0c3c3be841d076620a403cc65b169a30045f88c2b18360a7c2ff80aa804f00d41ca4025806a044c0658829004a00d461691350052507c3be841d07660c3c2038c0117e2306c5cf85e10a6900964148035004a57cc1f2941f1859009601a811301e2186c34287e5027a00a4a0f80e506b61df41f295770bce009c9b5802504224bdc2be95e500f20164054873d0fda2f7a078c03518590396a0f83e50d0a069c0d580790422082c32181d9044e061a071c225053e108c18e83a127da204c43440c587ce58ea01ac317006902f61178b45044a2d0a01ccb97044a2e5201ac829006a00e42fc834c807300e401a8b9f060a047405e80cb0cba19ec0718565061e106c1a689c1018a152c60d8c270c4604d2071c039006a03941a640bd806a00e45cf865d023a02f406592cd110a24740b78c2a818b067421c40bd8b7e1a1c36b8b83045e01c62b98516806b20a41878039006a0c14600856500e2309c059862f01ee02f461585f1062a2f7c96380c480e32fc414f8b9f03ea103432d867b0bee152c23c86911282250c441820501a201c460d842d00fa0f8c69a824f1a5654a40324071924a19ec21188d3063a032c10e8c2b0ae633ec1bc85ca806b0c141878039006a056403883c100fa038a038c0390cb601c41c28449019620a45cf8c291802306c5f881f501ba0c74211829f1112081a038c03900e2032c1e480e39052196c5cf8c2918562fc406e840d13de17c42b982070f662214a8a891d2cd2309a01ac039006a032c071807d00e100d601c83c9043a00d4414865b173e30a46158bf1184e07d43b185510371038e22480cb10522e7c6148c0118362fc40fa80dd063a108c3b193f2819720a4607407190522e7c6148c2b26fe2fc201dc403022d00e641480e30aca03c411c8039062e038c01d830500e102d63a1856501e20a6c2328623226e14cc03b834f24dd01c62df81b3023a0c3c1a68c0f18022fc460d85f90afe196c14f8423074602ac615829b0c4602d41e88ef0807700e407185650cea03c418285bf0d0e00ec8cc83e30fce34d4121864b1a5618c4292878b00ca4ed440788070f56004c3d683bf04b20e6a01dc0e30aca03c406595f307ce0f941f4814329ae01c444b803a819716fc34380390c620c5c36b80e303660c1408e85652be640e41f2831f028643bc1a681ad24fe3b4a01cc0e30aca19d407883170b7e0c54955936b2be60f940a180391052032a0a1c7e32b19032e6078c2717be2fc42a580ca81c7038c18b81110699038e41483170cb60c140a180b3024618bc2e7874301c621cc876831517be4b243f64143862e30a433d8c270bee154434889411286439c484891b07261dd40ca8c2b041e050c1f28649104906562b98459032a4eba116c225127506e627784eb120e14120a1c52b27f104ee1d68421088d04a6120812702760c5c607818d028603c412081270bf219ec32d86931286262c09d856504ce04a20a1c241024e04ec0a18241024e17e433d865b0d26250c441813b031a15941338b9b181a0e44a698c1501a2090a0a1c317181d049e12085f9031a159433d85bf03a60cb432d8407024e03c418b8693128625344c588e91032205c3ac822d1a560c3c18a83e322fe0f440d985750afe3ba419d8ef4824f0c5c203865b048217e433d86931286262c40b87b3129a23a46a0832d031a15940e98305062a0c3c7c08143232a3cb40c88237024e06e422d4241862e090418281d3045d09060e98b4d031a0c3c182856507f60fdc1204243a3320f8c3f38d350efa34ac03892a100c9090632d867b0b7e06340e98b4716a62d14210846311c244a44c58127055104d6338842d23320f8c69a877d064e19240388523026a16da11cd19907c61e3c695418d862e074c07f818d060a2d1a0c6c1d301fe039c5aa8b510cb2034c5a48b4d07f6108433d818c845f04745a4422981665002113c2272a29087e4a688e906922ffc210821e844f02cc0718ee30069087e20289432b6a2532101c0c70b31074e187800c830f1f9430d8187005106e65ca8b9b07f64f020d6c5f708a506a62a7836a834b57fc005418f9fd20a3a0a1c30f028505be33084da82d70d7c0314111837604420abc6bd061505161bf8c88827706ec069411d865a0472089c32d02ad03fe0dd827a81cb06ec12940c9823e0322055c407089d00960fd80248117097c0894041899a3682008c0410115003605580e5001a53c409d801100ce))))) (q (q (q (ReplayFast.packedGroup 6 0x30ac61383f90ae60c6c08740cb81e2009457c854f01e2000c6078113023a087461585f10cf6196c01280cb01d230a4348821d185625048738af90232028c277802b09d6309c3178cde81d303c40018c0f023a05f420b8113043a30ac2f8837f0cb6009457c867502ee084a065c0f10006303c089811d043a30ac2f883c90cf60dfc32d802515f22e7c34880e912862fc4441957b02b20c2416d81e90196306c12381190146391a0c2d4190c96532c3ee8785030a02a20b1c42d23320b6c6cd95290efa1d14a9186d881e30db4001802501e2058c5a4865b0c6a0c4c0668bdb0bf202541348389128a0dfc43f93d30b41058e001802515e903c61958277061a000c5f6800306060dfc07886d3173503c6012800301e2034c57a40f1804a0c3457880250c6a03340d0865b0626055c31a8429000600940d2854315ea486c16a81632a5201943a180f104fa1e7a0d2c67b0006009457a8aef15fe17040b185f10ae60dfc16d87cf0d220a7c57b89410846091c458892505c20b8c29c85ca83430094001821d15e9067e1d688e910864f442354195a1ce4e0c31e8a94831719649d081b504d1061e3b18f2481eb0e7c01a40e98cf603d206fc7430aba0a6c232862301be138403b80e9226e0d3cad6417781a221f4433826882d7089404a8d55018248bc2ae91f8822346449b48212821f17dc13440f7916e150207ac5f1034103960848c0681c74244146402195e2089457740038042000c18980e48043000c1818025000603d4186802115ee2bcc5788ae3080e07d4071831315dd03d601280030c6a0334010842906560c4c0d99551061a2bdc5798ad115de2bc42038247033a33a4071402180060c4c01080e58006055c9e980398fce0ef42148595272a20b484e402180060c0c001802500720c3431a81b3019a10a401083cb022100e600183cd0043000c31a831301ca196c001830d004a0464214955100722e645f58bff17b250dc06b8887110a22b445f802110260af201cc65b0cfa0cb4203810901ea03dc36985ef021e2e745ca80390016091c68580e281ef0a7c084854f04d2250445881a1173a03845ca40f597de11145eb40e580060c0c001832b0c6a03d407b81b3004a0334214831301ca0446aa8811102a32d1c5ec8bff0bf2196c2134111804a046408885f9022e2f74095c65b0905045e2fc831d0846067408b865b17ae101c0848269053e334ca40411786ce0cda088c11903a22d0c5a58b45080e091c66c80e2817304440b581d101722d1a07bd199077a1e4c13040f580060c0c01280030c6a033419580f501ee17e42f88b7081ef196c0018635004a0334134894312362d1c0b78c0681eb039400186350cfa0094066841306260cac07a8675272a03dc2fc818a81ef153c32d86911286251c4a2891b10c621fc07b857310fa034410981590f72164a07bcb53184215645f240f5822205ac0e880b996a202e45a240e5861a000a064c109053e0b7431c4003804a20a457c8829004a000c064942127a603340d9832d069a306c2bf83a31d960c041e840c99052000c2a780c90cb60d3421981110aba309c30180970711009e1fd8eee8007009c180800281ab1d141e7862f016e130c40781f102fe097414380f501e20a72001c027079e1d14001807b8fca5642001c829004a03340019199026a196c3ba85ef0c5e045a001c829004a033401380030bee309c2198025004e20a4001868d019a17c405b8af91856028c14d8c2901720c245f84003804a03343a283cf01aa04ac313865b004a0334219867b065a03dc57c8c271856101c051854f01ca09a423c85730f7212ec3bc87771282250c0ae90e7124a22f448d8a9519f6172c03d84f3033e0ddc3e880032b8104ae01280cd101e4e4c08c8af9184e028c0a840d5879e06ec31780b7004a097c3a2867b08fa1ecc08c8af90cb6028c2a786911cea39e469689411286251c2ae90e7131630a4ad38251025603543af898c82a311e47364027804a009c02194210631003e014877d027a1a143a1873d001e061a013c025019a009c9e99199026a1dd42f7862f1052196c08bcaf901cb19ec051854f0d2225048738541184d009e013882901c903c635e855d0c5e138a072c025019a0cb407282fd29961e14a0c87890fba190407840e5804a033407b80cb004a039434685f7184e15740648af881e3192c032813701521cf43cf855d2726032c613822d17e10396012843315f2028c33d82470cb6153c3488389128202644588c2705ca071c3a187751f422fc2013c117004e009406680e501e20bf44148b9f185237145f840f18d1a00944148b9f18522be406c80a3054d039632d867b01ca0bf40128829173e2be45f8844d0341039633d8025019610cc07b83a102ee108c07280f1063a1a444a0894d21ce2314474837d007617246148af90146094208bc025019a04d42f78116826b46643be8d3507821f9c21693d310e60d6439e8328822f46643ba865b27a619ec01280cb086605dc3488941129a439c474803b1852499457c403b87f60eac8534027804a033401385f10d1a17bc01d82fd085e1e14a0c86490c8204d408b8829195a32bc63c91a301b613bc3d9936c826b032c1d08829185230ac5f8817f034a1d8c112859f249a3ef201dc0f7004a0c6420c831d0d1617c42fb85ef0cf6009406584330742) (ReplayFast.packedGroup 6 0x30f409b8065030a02a42ae85210e7a56a461b8c410be611e47dc87fd1f9501ae10c94e31bfd019e0008c2480b70f3c4e34043a7a6003201cc4070cca1d8caca83dd077500b617e800da38e0032015c00102350036000800d0042046c013c001160500860008c18801b471c000800d080e16fca9e8c0b16060084339817f0c4e01f4612831d073e43d45fd829f004e30f406f8c370232042423c854d032a032442f8775041e42f41f293610b3e3992013c29f0cca1d8c06d959505624d043d988af0c7a16c4b2940218002302c0068b032a7a10c4203832d18821ee4330802117f60a7caca8c3d0cea04640848027184a0e7c0158319000216fc1e780d51cce17cc61b402b80020a7c0138c25063a04242b985bf0bde18bc31d8c3702b206542a6843d041a217c48c80c907ca03442c7877502862084096845708fe1fe43fe832e804f00040849199026a1dd431782e701ee30da010c001001a2c0c0008c410cc21ee42b98c0b2a7a0cb40dd909b187a00ac01380f517d2309401081351222246c01c402b80021ee42b988df11c2239447488b121ce262c43182b5005a3094555867f02125624a6c950900560f84070945a807300042f7862f0b1e116461b402da3320f8c3ba867924c900860008c0b0b7e46643ba80d50212150461b400da38e0cac001cc2f0003000c006806705fa000c006806701a6074c25f800106fe008421082d1001a000c03380d303a60084000837f097e19ec10e82cb0be22bfa012c7e702c500860108003001a034c0e985e8801b00341828003001a04a40e9800106fe0094210822f182e196c200834b05f63052006c02d06e200040068b49004a00b41338106805b0004010800306fe009401c8c73056600b2006c003001a0bf4001800d007312fc000837f004a1084168802d80022bd2012c0010042303a000c003004a010c1d68001060a5084a6580cd1ea617e42c2400180860094001865b00023504053841f0b4900060018025017600046838043007200b41878ba7226a0d2c5e18bb9099e2ed2016c001019a00a41a58775005a2baa021c003004a06ec0108043060a50849e9853f0199010e01281bb004202c418780b9283e44d41a580788073000c33d85f902762e62016c003020a2ee2012c003005a00940e98127060a0c3c6838039168e2d5426791351695009601680010006010c012942105fa196c0668ad107ee01ac0658b3716a6188c05f40438002000c00684bf05fa19f408c8e5d0cb60fdc021805b0112189c03e8f8d043e17dc34a854305de0b540848c028113039457f405b8002000c00682fd02323974021865b0cfa12fc051807d043e1a542a7921a80872b8c0848b98805b0084001802d03a62d32016c0210002000c2f482fd001a2d9459d944315b10006001802d031a016c093830501120eb40218001016a19f413f84470c0630d2021c003011202ec32d805b075a00b4196830f060a049c0e9802100861f9489a8c2117ee301c4e984cf0cfa04ec3d98d0f0bde201c14c83d08113000c016818d024e074c044800116a9022602d8003005a074c182865b16a62d1c3dc95fc8087196c1d683fb000619f413f8a010bfe30fa016c02d00b6000c32d8043017a032c06f8089019a01ac1d6856880d719f4001800d05522d3c0358479168e3dcc3c4847e8197000c00680ff16a225a401c40bd8006010c006802d00b62b4407f80df01122cbc33e80cd0276099c57993d315ed010e32d802d00b60fec001909b05fa12fc07f867b0086153c34a894d11d20d245068bff00fa2d1a021c003005a426c07f805b15a22bf403e82ab15ed00b61968003017a1a143f28043005a003433a8029283e0f9449b843d063e45dc0c981530bce17b430c892e817b033402d8003017a003432d83f715fe2d4c14a843e817b016c066909b01470bf433d83fb0006196c1fb81a90d2a25344748a0d180d016e00180a3031a02f406580018fca1a140fc8577212e183c2f184f509ee0d94000805b0e42401481f40cb817a000c05181d30042508489a941f061e01e620e8078817b028c05cc0030042049c61640a383f202e405186850fca00b42bb90970c1e0d9427b805b0456147c87840a38042000c06680a3019602c601080030bd1028e05c8003001a05fc07c82fd004202c4001844d0cb61a544a1898b065a1a1c08c8af9014639dc71d8407102e15bc3d98341290a594c9648e5e8173008405c8043226a507c20e94210006003403c40b98042000c06680b9017a032e9e9853f169902f601080bd00060e6205cc0b90006426c00640bd80060fdc59540b98006008401680cd07ee30aa01cc003001a2d12016c00301ce010c0064025800607440b64021861a0c0c01c83170c6a03342098429062600941b68003017203fc2fc867502224e54aa8802106fe2bd40958bda804300840a881b3000603fc08c811717ba05ac5f7402195e6000c0108aef005a2bda05cc039062e0db401281d10232104c189800315a202e433a8111017a397a01cc317004a18d40ab836d000603341898303007204640d98e5d1dbe07440ce8c0d1a822e72012c003061a0032001c82901e2032c17e8bf101d230a43b1802515f2036ca1080cd0006303c069818b043a58da074c0f101960094a1080cd29961f743e787890cb62be40018c0f00ca034c0c2821d0aba)) (q (ReplayFast.packedGroup 6 0xc4c10e920f18c502ee05788871216187c9ce80b917422bec06c93ce816b0a14057c0b917420c5c05d80b529f6221c45680d7015e102418980cf07a6084a05ac30d016902e60b180bd0cea3f6c0ac90db01a2073484d80b5117602bc209830306264e5405c80cf183a0e8418e820682c705dc0b181cda7be02f60bb8c27047e05dc0b1821302ee058c05e81cd01760c3435480b4839b05dc18b816282ef09d413481771fd2307464581cd17420ffc13b827900c60e9c136861f0c2a03340e88b2d2662331a136c17704ea0734134826c84f305dc134862d04d909de9ef8176839b05dc9ef8177238e0734031427582ee4e3413481771fd2322c60e93bb27962e845a783a7014e30ca139c615089509a61048176841b066460e81b32a7d07460ce83a70b790736337826927b105f623f86c90d8e05f20e0c4510a1e2bf20bec481003a007c52541678382018a09dc9d9039a0832054c0a9161504de1d48c96822304441d883af0255044607d83ad022104a609b81290276059c0be413783a204dc073426dacc62e846188afb055a300a134c66f27921a0ca0c86151fd24a042f78401183a0e9c20f8c3115f6300c21a88e111c622a443f82b10a5a2fcc1848be084cf11c4622846e813f07fc04f957a844b00ac01341938802102c08b416982d204ac1ff80e682d30fec20280f882bb04240d0415786120402070c11f01c104b608f810101c237ba07fc457029503de3ba829f09b903c608480be81c31364070811a81cb036c0b6406f843a055a034c02b14a204aa01ccecf037a3a4a005c0210072047c021819300de099c06a82251bfe047c021819300de099c06a8225080622ac45788a90016229445f890311ba210447080e500d203fc1a140698f6e1eec32f80d5044a03c427d82af023e040406d816902ba16342c5826901ee02642a98509096609d4283812d0eba1c5c03484f1058d00e608f8043032601bc13380d5044a00e207fc3d729cd002e45488e1115e425408f8043032601bc13380d5044a100c27d82af0202036c313800b1c0a0f0411380fe84d316342c5862f1c124b1c70d426799ba53bc44383d9115a2a3a037c11f008603e4333806f115e4254a1b406f855e01bc6ff4193832600ac9e981b483270abc64640e184ce064c06e80e084cf036c06b80e882eb05d42d98057213d098e47c86a284bb404c80c84911b1d04de0b0813681ff09740c640df82d605441cf818a806b03ec07f80d50222037cad290c50069097666e818a84b3035406c80d284ab10845ec425384a63fe41318fcc84a709c41358fae84a33c7c7ff8db71b01093e3e485708487091c21188b1118a13a423d4241899249820a7c5a7029d08be28d8b7d16ed040e2e185c51e2903be11780ef13a2040a11cced704723592105d469041508e60de8e9a846f3b540de8e9883970edc61d41c5838a0ec41d48cac838b317c1d38c5a838307140e081bd03963b4a0e0cd6103823512117c0ef045e128c2458daa845f367424b9028835706ac001422d8c8a49d2115c7c90971089e20f84fe843f18b4408421d823a2e5c10e85ef0c2a187c5fc807117ed08768c78bf3172e057c19681bb273a1a9c5788561020211446f38df7032217ec9bd8bf884330cb4004421386060682108c409121a0afa0d2ce3328ae465a0a2c0c9034a043c0ca8095005605140af83af1d1e3564aaa95a0841f132c06b8bb6841b27646a281c91d0d082e6718ccf037a339a103c403053e08949ea82b8840b042408741f586c60344a6441ef836606e476a82651d9107b6200843683cb1f743e09529064a20241f2874509d902960bf80a50041076626b804d08e5074e7c185c51ed10006000953c83a30004add41c7800216aa031c00100c502be00080ae837300043aa41b58002326a0d6c001170106ae000951a83530004a3641a780022d5a0d2c001163506860008c0a832b00045b9419380022cd20c6c0011789062e0008cb6830b0004658417f800231020bec001172505ee0008c4282ef000461b417180022ea20b6c001187905ae0008cbe82c7000465d4157800231da0a8c001194d04ee0008b7a826f0004654412b80023272094c0011681049e0008c7c823b00045fd411b8002321a08bc00118fd044e0008b628223000462a410f8002312a083c001188d04160008be881ff000462e40fb8002318207cc001179903de0008bd081e300044fc40e980022f4a073c001177d03960008bd481c3000457640df800231aa06ac0011761034e0008c68819f000463340cb80023252064c001177502fe0008c90817b000466440bb80022cc205cc001192502d60008c8481634fec10340a996120ea459140a787fe4874ac2400980020022051c00127760022021c02d019a010ca10800f056e01ea041c00118fe32fc3548c9080f3147499a406f800231fcaea8c9c80d700042424047a82a0622021c2fd005a03343f28119005a0334179861b054a0ccc1ad9387005a033430d82f3054a0ccc160841906b610f40219577010601dc0f883cf001e201c1aa80010bbd010e0bd8171019d00b60168043272e4aacb148b9107920034037817d0b7e03ecac581ed008e0c0494e4043a38e010a025c7e1122900663158018808700840068303001a010c013802d00021e14a0c830129961e245fd86410c96326c02587dd00d6) (q (ReplayFast.packedGroup 6 0x961e4802481a700241878317022e0c5408383c9060a006c1b483a5048e07a47f640bd81aa55c4089408b80ea0022032c315001e0024182806500db0ee40124065861e006c004817f14fe06e40d98ede803700241878315003629fc0bf801b061e047403280ed00da05b43b180b101161e6c7ae408b80da019400d80ed02da02c413f8f5680db0194187800900360f240f2816280cb022c1878009062a0c140f3801b0792079453f92c7017a15940bb806529ae01b435e87c70702095c1b181e31506041205ec315061e002400d8a7f079202f2045c30f00120c5400d8a7f0792034c04580bd82465842045c315061e4b1c004801b0792079453f81e7060a15940bb806529ae01b435e87c70702095c1b181e301160412036c3c903ca01640368143101e0fb41f2862f017901961f7953502861f1c03280590efa1e7a0bbc3c90e861cf423b818108e5034e187800900360f240f280d302c715940b18793057611dc1e1817682c7159400d80ed001e058c3cf852724ba04fc05c41638aca0c3c0048315060a006c08e8661079207943ac878f00ca1f8c40f88090c82192c3d9852501a204fca509187039a35bc14f810e81a7006c0768009079205b40588f448037006c0bd817f03ce003c0d981b9060a0c5418b8009061e4e2c3e48edb1da2204c76b87991daa034c3b3876d00da093c0ec82631a8a498476740d3836606e476a81ad28c2034c12b81631d920b4c1358d4482f7079c00781b3037200243cd817f0f92567476d401b83ce019c18a8105044e0c5c18a8305061e064c0f38661001e06840dc81a9035a069c21a824911be231400d83370a6e05ec1ef84ea844f0c5c001421182c208420f3c009062a0c1416d40d3820e035407d80d31376043a0f0c0dd0ec6142a0eec0ef04ee39b208ac22703ba079c0f0939d2cc6463c08a41d3852e3da47c1821d1eb5045614a9261019a04543fb87fb0972074c6bd8297852e09b41428f54852f3d9c1158f58852b4e6c321835b26ea1792149c0ef1c99074e0e98ed4844f0f041138293004d089e08f8227079a000a113c067020a07840218401004e0e74015822711c2220c4c58171004228fc33494cd2b4a534c08e816d02fe034417e80c32a1e43ec0d0815d0ed10a4e1e48008813f12d404f428f896e027a048c091013d0a36253809e851712a404f4285894a027a04cc099013d024e049809e8507154c04f427f8a8a027a13ec4a3013d09ee250809e811f023c04f4279895a027a13bc5fb013d09d624e809e84e7126c04f426d8932027a134c497013d098e24a809e84bb124c04f422f8922027a115c48f013d0876246809e841f122c04f41db8962027a0ecc4af013d06c6255809e833f0fec0cf41038206083a05dc321017501a666e80688357047c0d84191801e0532021c4310085053e0ed814e801b0b5c006413d823e010a094c6f303b1030e2ae82f681030ec41d683a7189901ee28d822f16b900d633791c500922612014c6f30475003e00782d90c2a1f949c3820706b602048c7892e801f0d2c0d5800f0fca001401380290d0a04f4a0c83e3283e04640ae83e500ce00d418f90f721f2291471e4035806a10f471c867500c600840b2817e806b06440948e38801f06ac01380290d0a18d43f2861b008650641f1821d001e04640ae8007036a01ec4038e531c8e00d4135951d0186349a10ec3cf09a106ae00480298d0a18d4139821d073a0f1c1dc822b283200a43ba830f0326000c0d58249886a237c458811d020a019c26f81a0845709cc112421da83e0f941f680292af21f9410e8809027a16ba10ec7190de2104210cc601013d048e18780b30012048c3a180ed0b9e0c1497b808b020e043c069847501a9040e0818f0d0b9241f2107cf0120a6171c82f420d82122f62103c68104c5025e04b809e83df153404f41b1841e1364637407380e606c20f5c1f3036e018a0b3c1eb02cd0736394871f0171033e067809e8333444c9948511212d05de1f7882482c707bc76340ef88f2027a072c02b0041033e12e94351b16125c80840bda58e590205dc3b92c81026e04d809e81731394077809e816b0f6c04f40b188b2027a057c8a9110602c2050c11d08160a7c209832d0492019c189806b2bca086401380a12b32229c67793828143034486e80e4813f027c0bb8c26813f02ec05080af016a02e45d080cf013e187ca6980d102c631d40cc957d193e02f405d80b917420284abe8c9f0ac202ba0ccc0bb015e4e7458f4163814202bc05c8ba101ae514458f93ff193d033e06780a101720a5c5d040cf817602d45bc80b5062e2b6c05c8ba1014256945c48063015e1584a6994fb01a22d9c05ec7711a561cda05dc3170176028405c8ba1017a53ac59694fb061a320205ec0b91742028405a8b8915b653941868b66817702e45d080a1158608ac05740a1816a2d3c0508c1101760c4c1e285bf016a2f840cc927f041902ee0508635016a328c066840f078a0c449ca8c6525020832050c0a11fd202ba050c0bb015e221445f80a11866187cb318c308143307418e80b501722e843dc90d7068e02841898b5e817702e45d08669183a0c74057832d110a22fc44088c5016a13ec031815f07460d1c86b80bb1026110405a80630c3e4e743ef82090c6a1f3c0668293180502ee05a84fb00c602e45d080bb061a) (ReplayFast.packedGroup 6 0xc240138301010602dc03180f700dd02de05b94850c5e0f3c40781f1050e0ed2087c5670aba15ac01383090626043c1808082821f15742b3856b004e0c24189813d023a03de00780cd004e04248cc93d30342000407b816c821306e40d98301004e04640ae8e3c820f041c08485c70b9239b2084ce411c7d041e7388e7d0b8a390a07dcf471e9209a46ac40ed8f620162075c07b01d6315c1d18c4e81d72df409b40e5850a356a016c02d019903766d1820f1b61036e81b904f045e36f206bcf7705163d5a057c0af1ab6358c1158d5c81a73d7c7b7822b1f2502fe1e78114817b3514059c5c91ab902be0578f5b045e3da2057c27505163d52056c14900be048410140a18d02425a045c61b0305022602a837b237101d6009847280cb07bc098401b81ba0842006c317001a009c18683030626013c00d8b051622065c3ba879500ea019458c4075862e00349ef80268037013c18b800d004e0c349ef801a80cb09fc3b18317001a009c18993cd0182018c04d8dbb0f1e36e200dc02715fa2bc4332876304fe13bc205829f00362b8c9b280d129e9006e3b186650036538c0f0404f862e00348c78026808f06740848bfe801b00349ef801981ca0c34023830d023a03940448407042600640b840478142084a00cc0d72b324234a7d400d861a003403a831702020c0c189804f008e022c0328019015e136410680ad1bb20b4c9ad879e815f011c03280190116013c186800d00ea136418b810106060c4c3ce8567041a03046ec93590dfe02f2032c08b008e0c34006807509b20c5c08083030626046410680651a21022e023830d001a01d426c83170202022c6898313061a02bc023935b26b21bfc05980bd8626045410f40b386260c5c8c780c0815f011c045804f061a003403a84d9062e040468a80af00330c0c1898317245e006487d40af809e0c3403a83170202011c868824b1e3d013e186831700ea040400683030626013c08c80ad032e0412056c20d09b21e542a48dde80cb083408c84d9020215246ef879d0ace378c04b856f03b609d414580631bc237746ed86210c2e060a027c30d001a01d426c831702020c0c18980890116019402780af018202b4690879504ca04646928d171a2214e497b8d1c815f003418b830d00ea040426c80890116019402785670a92347c715826504de384c70b923b0fbd013e045830d001a01d426c831702020c4c3ce8799015a013c68f8d2309fa346c26986a6815b03041418d1e80cb00340448075061a1364186831702020192045c095013200640314089861a0c4c015806a80eb08fc023c213001a0c34354811c801b0c5c18180890232011c084800d00c60c341898be3012a05b403a936481130c3422883170606046418681011a12011a006c16d061a0c5c023800d020200641818119038204240f7824b1bbd0036337800d0111011e1818213008e08fc5db4089a736033203ad19b1a4d011e0ff807500c60c3418181ab062e04041098313008e159c4e286a71bea018c04480951a2648bc1208dd70a6237ca044c549189101d6186830303560c5c080821300cb00641e693cd0c5a1e746fb880f1bf209b40ed8df326ea344a023c1bb0182025c68940458432026c0ea4025808a30ac1898024808b05fc032804516a6008c57f817f00ea2fdc06d876304123fa46038c21074e011a03ac30900490116218802315fe05fc09e8ba5008a01969ef8c38808b008c57f8cdd110e218c06c817f04125624603402580ca30e40118aff0a920114615817f0412301c210808917ca00942008435059e23945d28863027a542404a8b5280cb4f7c0bf404580462bfc0228c3906060c3460386a917ed01165f2830d00462bfc0bf8561279a2d4c04a8bf7008a08fc0bf4045974a36140118303011100960bf83a51fd23082011c30f17ee008c18b8c2a804705fc1048c0727962e942b68fe9046a003c9dd8c21187e2d4c0d9819d074e086c0c48c3911be0c541518be508fe090c0778efc80371024a014009860a002400d80250036063c004401b862e000c00d8315038d006e187802300360c140b6811d039e0682011c3170006019400d830f062e064c0048315060a15940228075084210ec4708883011602f4330915f0eb202b4011852701a205cc0b84023861e019418b801b0326108421d88e111060c5405e80ad0cc2457c3ac83050b06002496380af027204fc094818f084209243048022815f140c7a983b926f24ea43cf40ad8762069a03ac10f017e06541d880ad00ea0322056d5132b09011618281a1001201140ac92ab061e0c5c0c9801b044e108421d88e121e605c2022c009061e006c0328661062e0c5418280d3008a009414f92ab032615940c6818508420f24057404581a60c3c18b831500ca006c0048107062a0c5c07d800906d20c3c2b2830500360f2402292c7015a02cc28980ea81671e64a8c8526815b4bdc9bc80ec808b0c3c18a830500120f24059856500ca160c1f983630f8211dc05690a9008a4bdc076d50f0171011600d8044815b004c0568454816702cc07682290e864b1c9f48d6e820f108c95581930aca198408380d5074a07b49d9845d07921d643d988e106c622a411192c72b0e5662083c5650cc20f24211829f032602be8af843b13f61d6447087b303ea02ba069c009061e0c1401280d3024d)))) (q (q (ReplayFast.packedGroup 6 0x45c2cb415f9d323a4c1158e9080db01b40af828b03b63d620b5ced102d63b3a076c7ff0e7a03b20b5c20f1d9905a6105806282cb352c6a3827b1a9d057e0af806c82c71eb40b3415f9f060a347ad406f80de076c13a8f6682bb07bc13f8afc82b7498c0f94157a0163a0416f908682a30b0c44d824c829b046c2cd4001a71a000207cc0f9000102860508000806b00d40004037806e00020a5c8c30001051632380008287081c000413f84ce000209ec175000104e60c88000826f08b40004135829a0002099cfe9000104c65878000825f427c000412da9260002095d3630001049e9ef800082474df40004121a746000208fd1c5000104768c7800082371a0400041178d36000208ac60b0001044e31080008217185c00041098c2a0002082c66b000103ae2b0800081cf1a9c00040c38d4a000205ac6a30001026634e8000812b19bc00040818cda000203ec62d000101ee350800080d7187c00040678d7a11ca032c6290001016e000856100c501669d380008087020403d402b89ce02d200cc7e12b85002e0778efe800300040354003841e3522000c0190006002c08f800100560bac03e87e727a6466469a804f023205743be8059020a025439e8d270b460302015c02b001606d4007811f00b605c402183d10372551a02dc00b0802016c01581b5086a0004033810511ca218c470898b110619a451f8cdd2af6534c08e816d02b2034417e80c302ba0264032405b8842107c0d093d300cd002e3a2800100160efc130400b801e047c08487450002189c1e7805b101e1ecc3e4813d02e205a400587590cd2206c4c990952af60564261830101cd002e0008627027a1d141e7880f0602002c3cf803b01cf047c08c815d1ca63944142826d03b6392c726810b1a4d002e08f817100021e54a4c815d1ca6393c72881b10402002a064c5730bea056a05bcc712401029676780219daa08ac7664001800e003c0068021005a0004001822502e202940334021801a000c0038225001e03340d38025004219843dc95c702ca067c49140a9961202a2040c08101d5008e3ce80ae80130024011401b80363d5a044c7150111008e01190348147176c9c94023a09608bc6dc401b9abe08bc7b240098012083c1348d9e801340ac13e8dac800f00249df8009279603940048629062a0c3c00d80a3016e001c0738ba7004603245f3411184761674055c6bd0156007487f410f9f0a35940ed828d04e63e3c7ae83231ed504066ad827b1ac503fe69e82631a6d03f674a8e9903b234ba074c0fd01d209f413d8d9081fb404c6c7828b203903a66c581d92029029e13e8f5a80e33c1c13e8efa808b02c47ab4007808a002418283150ada463c07e8b95173203bc34193df07c606445d18007173a09fc12d40458202039c00d83ff01fe0c1407480230bea0744053804500e210845ff87ef17f90406073801b01fe0c1418a8255014e03a401140ff8036039c18a800907620e9c7f48bdc81fb4f2c004401b862e0c3c5f8830518020a7c004856d27962e7c0048683062e0c3c5f880e70d4a158c32a866b1852008c3b1801a81eb03d46e140f9a31a11fa07bc8050a3103d6134905481e308bc77e40e9a71a0022073c00901ca18b402740e5a73a0022071d07104fa372a070c27b051636e206fc5d31f81035e06b80df04da09d46e140df9b5a076c82a40d79b9641e4139905a81ab03546e18d9f050a372a06ac0d5207a076c82140d585160a3483c40cb819636b46e1821d1b3d032e065903d04e640aa065c28d045e4152064c3b1008902dea17800881571afc23484f881470ffc1fe8b968107035c6af406f9ac209b46ae406d9ac603946b0406980d201b47ad820f1ed101b613d82631ea9009e7a38f4504563d32000c00f000234d49e9813500da18bc051847f004e033408c815d052500069e9804f02e201b400180010cd205e4010406b8012009a034cf651eae08ac7bb404f834e4f7c031400b8076002c027802701b215240ab8df4809f009c112815102d6002c027806900c60eb41df8309025901a6013800b044a01bc027c16b01be062c51f83090235002e0b6804f004e01ac01d8743044a05a4005854900d101be317813480d313bc33380d9299a221c431890b0266141c04380fe8017013c03582250c5e009c07c80e900162e5c09a80d501ce15240c680f511ca218c03780872a1201a2037c74300764f940a591fd25920942035c04f00761d0c112810500d65534aaa95a1004e0894031802102e205b40af83f080d7018c0138225022202546ac83d100d6344c7d8835101c101ae07b81008077013c041806f0ace15ac112855d00760bf43cd94190c8202ac0b6811d00d6061a041c06f0ace15ac112855d0076009c09e80630222057408c80831c9100ee2ae856702da15ac2b3855d00de02dc2a18171044a009c005816901b253344438863025e032401d820481930bf408e406985fa032201dc225004e00ec0b5812b01e2199c071403b844a009c01d886302ba04ba01dc88711ca01a40a8803b019502de2b3856b044a01bc013855d00c6044405b812d05fa043c6f7954d01fa0b248b481a5040a3922087c14500c6009c12c80951ab248bc23040f7812a333c16482cd058a0e0c3f640b780de159c2b58225010718341e8406f8ad6159c112856b0ace15743a38313021e) (ReplayFast.packedGroup 6 0x1c066402380fa018c006806500d617bc0248025173e05840114049801a04246164035803a009e01e806500d1008e0128b9f185215cc33094eb01624b6a00fc1330395007600d807d00c600f4032879d015e009c00e815f037e029200ec00700ca01f4060806b2b8a02dc024801d003e127c01a401b807a019400d8023000e01ce032810900fa450c00b8072810b01f403280072ce9006e03e803d00ca006c00380c10e8a01a200dc065000e0574032803d003501563a281c5050602a2021c0851a9100fe02a8f0103b23bf201ec08f00ca042403e806b007e00dc01e80eb00c635ec09d403d8132045c3d6847308de1b04288803c807f0224032806b2652003403e8137007e1ffc3fc8129198202348ec80f70e8a03ec02980810086030c2948649122a0aea01fc06700fa02240328091009a015c01f804e81230194035812708dd023e032806b2652042403e91d1026606cc1f583f506ba339c6718cf1156e33ca045c48900b50226084806b00ca01d2001c0031df203c46a54003800609a413e8ef68023163400840719a7634f41368d36807f01c401f8e89037a07241348eec810b353c1318d4a807f01c401f8e89037e353c1318d4880e303fc0388eb504d23aea03dd329029e37f420b80ba80e303fc0ba81d91d61019e099810900fa06ca030c16500e20a2c0ec8ef88007000c6a3405f81060764053405584d209d478340519ac6098c6ae404180a205cc02082691b9d0146839905104ea36fa020c26302e500fe6c78d8d04c63642019c5c91b4d00260208033007e0024028808d01023304029805480a300fc028805f04d209cc035906a80bf0144019803f209609e403580f480a300cc6d6803f1b72097407a804100120144029806b198101460288081007e015669580c280a300cc01f8009008236b46dc825d01ea01ac0464041807e00cc0208dad1b72098c6e5404180820764134905a808341c413a904a807f00cc01f879d00a100de04c8117263a015c2d3851d0a22010432986c1006e054c085858080a33dac13a8f8e807f001c0198dad007e032c06b8dc300a220043fd8dd11f3a01543d187130b864ca46608d7900ae1bb469f858b06821ef44b689770fa901567ce81310b860332028c03f0066032c06b80eb005207aa01fc007006636b408480ef019900de02b8153130a589a019ccfd0066115c01b80d5007e045c04c80eb0212048c0be403f806e00cc07080e2806f592408d8037007e02d4040810e807f0424b244037ac92042407340338112017c03d90fd006e019c805821700c200cc12f809300a20504994803f010a59c40978ec51c6a11fc9b08fc724ba4e4c3828f131d02055c7ce837b0292031c0a84033a1fa402c67e808b022637548d08f131f3a0dec02a889b113e443443b808f0b7e046c2e8811523d6147c9948ec51c6a3f7c93c80330db61af411890ff065a0c7a047c08b23423e7487e900b1baa3c4c02a88a1109a33f40b6907100ea3f1c2d38e811d8a04949c8408ba1fa402c0408cfd01ca41e413c90710a2202447ce808b26c203342e38f1281171c5467e85bf0236194c2ee8f1306f6015444f8877126a47ac04e8ec524c64222033c03700ce022201bc08900be410c01b9648811333f47ae801583ee046c045813f002a004c87f85150d7a11b42cd813c80f7017c6cf8dcb0de61c7403394b508e1019e3798cfd2c92441c00984730142144403d405f99fa1cac02f8d9f00ce03946e181b11b7202246e892631a7e026c0408511012243f47ce8d87011e16fc08d81990ca601442ee82211aa1026e37e823308e2005400981f70a2a0532044c0671b8606c46dc8cfd01123e7429080910e4a4e4c04590ff002604fa048c0810a22028a044c0671b8606c46dc80e50e5633f43d180890102144487e8d87011e16fc08d81990ca601442ee81711aa1023e06693610b8e3542044c72b19fa444c6bc81d70b0643f402880111a7e07dc08d808a80cf0424096405f83b23d7402f8067011207dc67e816d00ea169c75e81bd1baa3c22044c05f03b233f42ec808902da3de2044d31d0471019e7ae81db00be025c047809103b241ac033811b19fa43f4803808905ea022e08891108113046c2df81db03b241ac04d8cfd0102144432985db0bba3e747878089037a1e8c76092632101019e84990070e1a4d840fb8fc724ba3c3c28e8e7b20fe38c416f80c70219017e0ec81db0e56017c83580672126077c849900726c24e4c0fb8fc71e1e3e7428e8e7b00aa037c718406783b6076402f906b19fa046c0cc8fd704e2019c08285770ca614440558471002a004c28a406783ae43f480380791c62046c2df8cfd0102144432985db0bba3e74787837b00aa227c4508877109a47ac7e08ec11cf6015c03391a480bf076467e808b02da044c09685bf022a175c2ec93291f3a3c2478f964521fa017c371827120020dec02a889b113e443443b823123d6068c1968ebd028e37ea096c06b00eb120403a847e8227042c089812d090201d635e80748117018c089808a82db026408b851102da194c2e8848108fe007cafd40ff81fe34e20bbc00723a9037606e8db104da373206ec27303b6417a06dc0db01ba09f4134902c82eb09d41318d3882e741840ec8db2801709dc00541718f460222086c10d03360dba086c2170586216c086416d820a)) (q (ReplayFast.packedGroup 5 0x6ca002c00d0006201403280410ffa001408480cd10061724409904c80370034001880500ca03f400680030ffa2014032810900d6001c066806700ea001400881bd00650066041805f0201004601f8042801b0194084807d00d6045c04c800d048203ac240801302fa07f40fc81fb02d231c4017400d800e000c402806500fa003400880af23a200da008c00300ca01f403580c1078e0072006c0030ffa00140038803100a0194084807d00d6003400c80c104be0a4406680eb1af6034c0af87a30022172401040119e3a00447aa4019801a000c3fe8005000e2014032810900fa033405e805b007209d411b400d821201f40d980070212033403580650006201403980af00f2047c994807d07720efc1c387ed01de022c7494003801a03ac03e804f0212000c03e81b300361d14001801900fe00f400d87f90ffe0034a2b879905d201740258476803300f400d80030ff21ffc006806b003e00640aa80810e720aec34c8280803f00f400d87f90ffe003403583ed003e055400d87f9001a020401e873905761a64076401f922a1e6402e401d863e4802001c01b010a001c032803d0212006cb2480cf0006070c3fc80db0166033200dc03d00ca006c05c8dd500c2009403e804e8037006c03b8026803701f4032801b000e55ba00dc00d007a04dc0a5400d807a0194084807d00c6006c00f801d004602640068241004b03a40e181011abd008e00d81090482008c08b801f003a006c03e806300ca0424035817d19e6070c6674023803e00740328109003601f4031803d00d64e4c84983970396001c0668589004a0a0c022401f80ca375400d400d80ca042400d90930ff20e5c4cb925f00fa018c006806b012a0264638800713b20154744401d8212007403296490035007600d803d00ca0424035801d00c2045c04c8ce702f9007600d81090481006e032801d003600f40b5807d00c604240118035003e0124035819d004a03240998b9c803f01f40318065021201ac00f8024806b01f40318065021201ac0128035003f02c400f4035806a0074035807d00c6042402480250ff2006c01e806500d2072c330805880d300f43fc8109009201a40ac806b004a15cc39580650bde197c2c8891f120a023c043827f051d01a603485c9202206fc7544069a02e06fc75740598ae61cac2f78397018a01a42c8891f120a023c1448058811f033c06d81c30b92027a034c15900b1008e01a87f90ffe1cac00d807d00c60034032810900d617bc01180490afe009461480c50ae602c432f8069123e05bc2c88501181d01a6482890b00d22be41418097051d01a6090812b17e2034427782448093) (q (ReplayFast.packedGroup 4 0x11bc035834b019a07dc13b806f1f050036004800300ae004c00b800101d6018c01d8167036e1eb40d7838b028a00540a1400b81d600ec000808d005249dc035834b02c500260048001000e00ec1504009801a03ac004800100c600ec0038003001e04e409980cd0366011c005400d81d600ec003800100c60464001800f027207740664009800e03ac00080630076000c0078139026603340d985890015000608e8003000a1e74007800d0002203c408939302b600aa000c00d001e000409a802a80030f04006800f000a001c066802d01d607dc0088009000211ba004c80722260f3c1e4801300a6015c8f180ef0012006c00c81db20ae3f2c7598ff70dbe294ca2440199ae601c468e80191b5d006e75a8fcd1c46417400cc34118a22c1c06c8bac8013094c004401183ee444c00381bb0fee498c37e896708e200c4aef823d020e040c079801104ea09b42974011842a040c0088da91d66388477f82710159004606e81db0b8e3522006c0bf000a03ac408800d009a4eaa006c00f24c2074a002c0e700070194002800d000620140bb8018800b000c402806502ee0014044805104d207647b44009935235ca002c07d009e01ac0328003001a05dc084807d0036015c9da8473000e002435e801d01f20034001880500ca0014008401d80f6) (ReplayFast.packedGroup 0 0x140018001001200ec3ce806c8003001c000803b01d60024031800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33932 : (runProg 6 (evenMask 217) (s33932,get4 s33932 0) p33932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [12] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h15 h16 h39 h62 h63 h79 h80 h88 h103 h120 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have good : Claims4 f s33932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3093 124),Z7607,(R u1 Z3 1)⟩,⟨(R Z692 u16 16),(R (R Z4192 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5224 u15 15) u79 79),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2257,(R (R Z6944 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨(R u65 Z129 65),Z3451,Z7824,(R u65 Z129 65)⟩,⟨(R u88 Z1021 88),Z4384,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1813 u103 103),Z5466,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2409 109),Z7158,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z297,Z3651,Z297,Z297⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z4778 u15 15) u79 79),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1940,(R (R Z6338 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2558 113),Z7364,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3857,Z499,Z499⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨Z2133,Z6810,Z2133,Z2133⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7718,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4214 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2281,Z7002,Z2281,Z2281⟩⟩,⟨⟨Z164,Z3505,Z164,Z164⟩,⟨(R u29 Z1051 29),Z4519,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1830,Z5610,Z1830,Z1830⟩,⟨(R Z2483 u80 80),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z354,Z3713,Z354,Z354⟩,⟨(R u93 Z1281 93),Z4831,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1969,Z6725,Z1969,Z1969⟩,⟨(R u113 Z2613 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z533 u15 15),Z3986,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1415,(R (R Z5063 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2173,Z6845,Z2173,Z2173⟩,⟨Z2893,(R (R Z7483 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,(R Z7753 u128 128),(R u1 Z43 1)⟩,⟨Z933,Z4256,Z933,Z933⟩,⟨(R u88 Z1637 88),(R (R Z5293 u15 15) u79 79),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2313 109),Z7061,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z192,Z3569,Z192,Z192⟩,⟨(R Z1121 u24 24),Z4603,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1849,Z5732,Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z7273,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 Z395 88),Z3758,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1327,Z4916,Z1327,Z1327⟩,⟨(R u39 Z2002 39),Z6761,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z2668 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z569,(R (R Z4056 u15 15) u79 79),Z569,Z569⟩,⟨(R u124 Z1449 124),Z5129,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2191,Z6863,Z2191,Z2191⟩,⟨(R u124 Z2976 124),Z7522,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,(R Z7786 u128 128),(R u1 Z91 1)⟩,⟨Z991,Z4322,Z991,Z991⟩,⟨Z1735,Z5368,Z1735,Z1735⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7096,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z270,Z3615,Z270,Z270⟩,⟨(R Z1169 u24 24),Z4745,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,(R (R Z6173 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u49 Z2525 49),Z7309,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3813,Z472,Z472⟩,⟨Z1356,Z4943,Z1356,Z1356⟩,⟨(R u120 Z2070 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z2752 62),(R (R Z7451 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z605,Z4126,Z605,Z605⟩,⟨(R u29 Z1480 29),(R (R Z5198 u15 15) u79 79),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2235,Z6894,Z2235,Z2235⟩,⟨(R u124 Z3029 124),(R Z7556 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 Z3100 124) u128 128),(R Z7617 u128 128),(R u1 Z12 1)⟩,⟨Z714,(R (R Z4198 u15 15) u79 79),Z714,Z714⟩,⟨(R u29 Z1508 29),(R (R Z5229 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2268 u60 60),Z6952,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z146,Z3456,Z7834,Z146⟩,⟨Z1025,Z4430,Z1025,Z1025⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨Z2440,Z7180,Z2440,Z2440⟩⟩,⟨⟨(R u39 Z310 39),Z3672,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4787,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1947,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1947,Z1947⟩,⟨(R u49 Z2577 49),Z7372,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨Z1395,Z5014,Z1395,Z1395⟩,⟨Z2151,(R Z6817 u128 128),Z2151,Z2151⟩,⟨(R u127 Z2831 127),(R (R Z7471 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u62 Z3280 62),Z7735,(R u65 Z30 65)⟩,⟨Z900,(R (R Z4219 u15 15) u79 79),Z900,Z900⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5259 u15 15) u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u124 Z2285 124),Z7009,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z172,Z3528,Z172,Z172⟩,⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5633,Z1834,Z1834⟩,⟨(R (R Z2487 u80 80) u128 128),Z7248,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3719,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z4850,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1974,Z6734,Z1974,Z1974⟩,⟨(R u113 Z2617 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,⟨Z1421,(R (R Z5068 u15 15) u79 79),Z1421,Z1421⟩,⟨Z2178,Z6849,Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R (R (R Z7487 u16 16) u80 80) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,Z7770,(R u65 Z63 65)⟩,⟨Z959,Z4267,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5331,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2318 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3577,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1133 88),Z4656,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1853,Z5756,Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1335,(R (R Z4924 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u39 Z2034 39),Z6770,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2674 124),(R (R Z7436 u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,⟨(R u124 Z1455 124),Z5141,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,(R Z6868 u128 128),Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7528,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3410,Z7797,(R u1 Z101 1)⟩,⟨Z998,Z4331,Z998,Z998⟩,⟨Z1755,Z5385,Z1755,Z1755⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7124,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z282,Z3619,Z282,Z282⟩,⟨(R Z1173 u24 24),Z4757,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1869,Z6241,Z1869,Z1869⟩,⟨(R u49 Z2529 49),(R Z7319 u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z479,Z3830,Z479,Z479⟩,⟨Z1360,Z4957,Z1360,Z1360⟩,⟨Z2074,(R (R Z6790 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u120 Z2764 120),(R (R Z7455 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z612 u80 80),Z4146,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5203 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2239,(R (R Z6917 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u124 Z3034 124),Z7582,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 Z3104 124) u128 128),Z7688,(R u1 Z18 1)⟩,⟨(R Z721 u80 80),(R (R Z4203 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5237 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2272,Z6962,Z2272,Z2272⟩⟩,⟨⟨Z156,Z3491,Z156,Z156⟩,⟨Z1029,Z4443,Z1029,Z1029⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R Z2457 u16 16),(R (R Z7192 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z332,Z3682,Z332,Z332⟩,⟨(R u88 Z1244 88),Z4799,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1951,Z6713,Z1951,Z1951⟩,⟨(R u49 Z2588 49),(R Z7382 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z508,Z3877,Z508,Z508⟩,⟨Z1407,Z5024,Z1407,Z1407⟩,⟨Z2158,Z6833,Z2158,Z2158⟩,⟨(R u120 Z2872 120),(R (R Z7475 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z35,Z3320,Z7741,Z35⟩,⟨Z907,(R (R Z4228 u15 15) u79 79),Z907,Z907⟩,⟨Z1606,(R (R Z5268 u15 15) u79 79),Z1606,Z1606⟩,⟨Z2290,Z7017,Z2290,Z2290⟩⟩,⟨⟨Z184,Z3536,Z184,Z184⟩,⟨Z1102,Z4563,Z1102,Z1102⟩,⟨Z1838,Z5658,Z1838,Z1838⟩,⟨(R u49 Z2496 49),Z7257,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3730,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1315,Z4863,Z1315,Z1315⟩,⟨(R u39 Z1984 39),Z6750,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2651 u56 56),(R (R Z7413 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z560 u79 79),Z4016,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1430,Z5083,Z1430,Z1430⟩,⟨Z2182,Z6854,Z2182,Z2182⟩,⟨(R Z2942 u125 125),Z7494,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R Z7775 u128 128),(R u65 Z67 65)⟩,⟨Z979,Z4278,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5343,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2326 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z247,Z3585,Z247,Z247⟩,⟨Z1138,(R (R Z4734 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1857,(R (R Z6042 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u113 Z2517 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z4928 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2041,Z6774,Z2041,Z2041⟩,⟨(R u113 Z2714 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4088,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1460,Z5152,Z1460,Z1460⟩,⟨Z2217,Z6875,Z2217,Z2217⟩,⟨Z3015,Z7537,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z7803,(R u65 Z115 65)⟩,⟨Z1005,Z4342,Z1005,Z1005⟩,⟨Z1761,Z5426,Z1761,Z1761⟩,⟨(R u109 Z2360 109),Z7143,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z288,Z3635,Z288,Z288⟩,⟨(R u88 Z1181 88),(R (R Z4769 u15 15) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z1880 45),(R (R Z6294 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2550 113),Z7346,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z486,Z3845,Z486,Z486⟩,⟨Z1365,Z4972,Z1365,Z1365⟩,⟨Z2083,Z6795,Z2083,Z2083⟩,⟨(R u120 Z2776 120),(R (R Z7459 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4154,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5211 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,(R (R Z6936 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u127 Z3044 127),Z7592,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 (R Z3182 u61 61) 62),Z7697,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4209 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5242 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 Z2276 124),Z6992,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z160,Z3498,Z160,Z160⟩,⟨(R u88 Z1033 88),Z4487,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1826,Z5589,Z1826,Z1826⟩,⟨(R Z2461 u16 16),(R (R Z7196 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3707,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u88 Z1248 88),Z4817,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1961,Z6720,Z1961,Z1961⟩,⟨(R u113 Z2602 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,⟨Z1411,(R (R Z5059 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2166,Z6840,Z2166,Z2166⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7479 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3326,(R Z7747 u128 128),(R u1 Z39 1)⟩,⟨Z928,(R (R Z4234 u15 15) u79 79),Z928,Z928⟩,⟨(R Z1629 u16 16),(R (R Z5278 u15 15) u79 79),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2305 45),(R (R Z7038 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z188,Z3553,Z188,Z188⟩,⟨(R Z1116 u24 24),Z4598,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,Z5710,Z1845,Z1845⟩,⟨(R u49 Z2502 49),Z7265,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3738,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1321,Z4906,Z1321,Z1321⟩,⟨(R u39 Z1996 39),Z6756,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7417 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4032,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1443 124),Z5108,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2186,Z6858,Z2186,Z2186⟩,⟨(R u62 Z2965 62),Z7513,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R Z7781 u128 128),(R u65 Z71 65)⟩,⟨Z985,Z4288,Z985,Z985⟩,⟨Z1723,Z5353,Z1723,Z1723⟩,⟨(R u45 Z2331 45),(R (R Z7079 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z262,Z3595,Z262,Z262⟩,⟨Z1161,Z4740,Z1161,Z1161⟩,⟨Z1861,Z6117,Z1861,Z1861⟩,⟨(R u113 Z2521 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3797,Z459,Z459⟩,⟨Z1350,Z4939,Z1350,Z1350⟩,⟨(R Z2056 u56 56),(R (R Z6782 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2734,(R (R Z7446 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z594,Z4104,Z594,Z594⟩,⟨(R u29 Z1474 29),(R (R Z5194 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2224,Z6887,Z2224,Z2224⟩,⟨(R Z3023 u60 60),Z7549,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3430,Z7818,(R u65 Z125 65)⟩,⟨Z1017,Z4352,Z1017,Z1017⟩,⟨(R u39 Z1770 39),Z5443,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2382,Z7152,Z2382,Z2382⟩⟩,⟨⟨Z293,Z3642,Z293,Z293⟩,⟨(R u88 Z1228 88),(R (R Z4773 u15 15) u79 79),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1920 u103 103),(R (R Z6321 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2554 113),Z7354,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3852,Z495,Z495⟩,⟨Z1376,Z4981,Z1376,Z1376⟩,⟨(R u109 Z2115 109),Z6801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2806 39),(R (R Z7463 u16 16) u80 80),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4169,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5216 u15 15) u79 79),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2249,(R (R Z6940 u16 16) u80 80),Z2249,Z2249⟩,⟨(R u124 Z3086 124),Z7599,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z3094 124),(R Z7611 u128 128),(R u1 Z7 1)⟩,⟨(R Z694 u16 16),(R (R Z4194 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2260,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z130 65),Z3452,(R Z7829 u128 128),(R u65 Z130 65)⟩,⟨(R u88 Z1022 88),Z4398,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1814 u103 103),Z5467,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7166 u128 128),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z298,Z3654,Z298,Z298⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4779 u15 15) u79 79),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1943,(R (R Z6341 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2574,(R Z7369 u128 128),Z2574,Z2574⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨Z1388,Z5005,Z1388,Z1388⟩,⟨Z2136,Z6811,Z2136,Z2136⟩,⟨(R u120 Z2820 120),(R (R Z7468 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7722 u128 128),(R u65 Z27 65)⟩,⟨Z883,(R (R Z4215 u15 15) u79 79),Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2282 124),Z7003,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z165,Z3506,Z165,Z165⟩,⟨(R u93 Z1070 93),Z4520,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨(R (R Z2484 u80 80) u128 128),Z7212,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z357,Z3715,Z357,Z357⟩,⟨(R u93 Z1286 93),Z4838,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1971,Z6726,Z1971,Z1971⟩,⟨(R u113 Z2614 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z536,Z3998,Z536,Z536⟩,⟨Z1416,(R (R Z5064 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2175,Z6846,Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7754,(R u1 Z44 1)⟩,⟨Z934,Z4258,Z934,Z934⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5298 u15 15) u79 79),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2314 109),Z7066,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z193,Z3570,Z193,Z193⟩,⟨(R u88 Z1122 88),Z4604,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R Z7277 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3759,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1328,(R (R Z4921 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2030,(R Z6763 u128 128),Z2030,Z2030⟩,⟨(R u124 (R u120 Z2671 120) 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z573,Z4058,Z573,Z573⟩,⟨Z1451,Z5131,Z1451,Z1451⟩,⟨Z2197,Z6864,Z2197,Z2197⟩,⟨Z2982,Z7524,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,(R Z7790 u128 128),(R u1 Z92 1)⟩,⟨Z992,Z4326,Z992,Z992⟩,⟨Z1736,Z5375,Z1736,Z1736⟩,⟨(R u45 Z2336 45),Z7099,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z275,Z3616,Z275,Z275⟩,⟨(R Z1170 u24 24),(R (R Z4751 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,(R (R Z6174 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z7311,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z474,Z3816,Z474,Z474⟩,⟨Z1357,Z4947,Z1357,Z1357⟩,⟨Z2071,(R (R Z6787 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u62 Z2754 62),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z606,Z4128,Z606,Z606⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5199 u15 15) u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2236,Z6895,Z2236,Z2236⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z7563 u128 128),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R u124 Z3101 124) u128 128),Z7618,(R u1 Z14 1)⟩,⟨(R Z718 u80 80),(R (R Z4199 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5230 u15 15) u79 79),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2269,Z6954,Z2269,Z2269⟩⟩,⟨⟨Z147,Z3458,Z147,Z147⟩,⟨(R u88 Z1026 88),Z4431,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1819,Z5522,Z1819,Z1819⟩,⟨Z2447,(R (R Z7188 u16 16) u80 80),Z2447,Z2447⟩⟩,⟨⟨(R u39 Z316 39),Z3675,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u88 Z1241 88),Z4788,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1948,Z6349,Z1948,Z1948⟩,⟨(R u49 Z2578 49),(R Z7376 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z505,Z3874,Z505,Z505⟩,⟨Z1396,Z5016,Z1396,Z1396⟩,⟨Z2152,Z6829,Z2152,Z2152⟩,⟨(R u120 Z2867 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z7736,(R u65 Z31 65)⟩,⟨Z901,(R (R Z4220 u15 15) u79 79),Z901,Z901⟩,⟨(R u93 Z1590 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2286,Z7010,Z2286,Z2286⟩⟩,⟨⟨Z176,Z3530,Z176,Z176⟩,⟨(R u93 Z1083 93),Z4554,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5653,Z1835,Z1835⟩,⟨(R u49 Z2490 49),Z7249,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3721,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1304,Z4852,Z1304,Z1304⟩,⟨Z1975,Z6737,Z1975,Z1975⟩,⟨Z2628,(R (R Z7409 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z547,Z4011,Z547,Z547⟩,⟨Z1424,Z5074,Z1424,Z1424⟩,⟨Z2179,Z6850,Z2179,Z2179⟩,⟨(R u113 Z2928 113),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7771,(R u65 Z64 65)⟩,⟨Z960,Z4270,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5335,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2319 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3578,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),Z4674,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1854,Z5774,Z1854,Z1854⟩,⟨(R u113 Z2513 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3763,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1336,(R (R Z4925 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u39 Z2035 39),Z6771,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2682 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,⟨(R u124 Z1457 124),Z5142,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2210,Z6869,Z2210,Z2210⟩,⟨Z2992,Z7532,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3412,Z7798,(R u1 Z102 1)⟩,⟨Z999,Z4332,Z999,Z999⟩,⟨Z1756,Z5398,Z1756,Z1756⟩,⟨(R u109 Z2356 109),Z7130,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z284,Z3620,Z284,Z284⟩,⟨(R u88 Z1175 88),Z4761,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1870,Z6261,Z1870,Z1870⟩,⟨(R u49 Z2530 49),Z7321,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z480,Z3841,Z480,Z480⟩,⟨Z1362,Z4959,Z1362,Z1362⟩,⟨(R u120 Z2075 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2770,(R (R Z7456 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z613 u80 80),Z4147,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5208 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2240,(R (R Z6932 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3035 124),Z7583,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3169 62),Z7689,(R u65 Z19 65)⟩,⟨Z722,(R (R Z4206 u15 15) u79 79),Z722,Z722⟩,⟨(R u93 Z1529 93),(R (R Z5238 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2273,Z6963,Z2273,Z2273⟩⟩,⟨⟨Z157,Z3493,Z157,Z157⟩,⟨Z1030,Z4447,Z1030,Z1030⟩,⟨Z1823,Z5546,Z1823,Z1823⟩,⟨(R Z2458 u16 16),(R (R Z7193 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z347 u79 79),Z3684,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4800,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1954,(R (R Z6716 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u49 Z2589 49),Z7383,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z509,Z3878,Z509,Z509⟩,⟨Z1408,Z5037,Z1408,Z1408⟩,⟨Z2159,Z6834,Z2159,Z2159⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7476 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,Z7742,(R u1 Z36 1)⟩,⟨Z908,(R (R Z4230 u15 15) u79 79),Z908,Z908⟩,⟨Z1619,(R (R Z5270 u15 15) u79 79),Z1619,Z1619⟩,⟨(R u45 Z2297 45),(R Z7021 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z185,Z3538,Z185,Z185⟩,⟨Z1105,Z4567,Z1105,Z1105⟩,⟨Z1840,Z5666,Z1840,Z1840⟩,⟨(R u49 Z2497 49),Z7258,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3733,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1316,Z4869,Z1316,Z1316⟩,⟨(R u39 Z1987 39),Z6753,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2652 u60 60),(R (R Z7414 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z561 u79 79),Z4022,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1437 u60 60),Z5088,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2183,(R Z6855 u128 128),Z2183,Z2183⟩,⟨Z2946,Z7495,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7776,(R u65 Z68 65)⟩,⟨Z980,Z4280,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5345,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7076 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z259,Z3589,Z259,Z259⟩,⟨Z1140,Z4735,Z1140,Z1140⟩,⟨Z1858,Z6105,Z1858,Z1858⟩,⟨(R u113 Z2518 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3773,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z4930 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2043,(R Z6778 u128 128),Z2043,Z2043⟩,⟨(R u113 Z2719 113),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4094,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1468 29),Z5160,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2219,(R Z6880 u128 128),Z2219,Z2219⟩,⟨Z3019,(R Z7538 u128 128),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3418,(R Z7807 u128 128),(R u65 Z116 65)⟩,⟨Z1009,Z4343,Z1009,Z1009⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u109 Z2362 109),(R Z7144 u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z289,Z3637,Z289,Z289⟩,⟨(R u88 Z1184 88),(R (R Z4770 u15 15) u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6306 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2551 113),Z7347,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z488,Z3847,Z488,Z488⟩,⟨Z1368,Z4974,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z6797,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2785 u126 126),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z617 u80 80),Z4155,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5212 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2244,(R (R Z6937 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u124 Z3080 124),Z7594,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 (R Z3183 u61 61) 62),Z7699,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4210 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u126 126),(R (R Z5247 u15 15) u79 79),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u124 Z2278 124),Z6994,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z161,Z3500,Z161,Z161⟩,⟨(R u88 Z1034 88),Z4514,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨Z2466,(R (R Z7197 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3708,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨Z1962,Z6721,Z1962,Z1962⟩,⟨(R u113 Z2603 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z515,(R (R Z3982 u15 15) u79 79),Z515,Z515⟩,⟨Z1412,(R (R Z5060 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2170,Z6841,Z2170,Z2170⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7480 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,Z7748,(R u1 Z40 1)⟩,⟨Z930,(R (R Z4235 u15 15) u79 79),Z930,Z930⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z5279 u15 15) u79 79),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 Z2308 45),(R Z7052 u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z189,Z3563,Z189,Z189⟩,⟨(R Z1117 u24 24),Z4599,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1846,Z5712,Z1846,Z1846⟩,⟨(R u49 Z2505 49),Z7266,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z386,Z3739,Z386,Z386⟩,⟨Z1322,Z4910,Z1322,Z1322⟩,⟨(R u39 Z1998 39),Z6757,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2660 120),(R (R Z7418 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,⟨Z1445,Z5110,Z1445,Z1445⟩,⟨Z2187,Z6859,Z2187,Z2187⟩,⟨Z2966,Z7516,Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z88,Z3384,Z7782,Z88⟩,⟨Z986,Z4314,Z986,Z986⟩,⟨Z1729,Z5354,Z1729,Z1729⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7080 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z263,Z3596,Z263,Z263⟩,⟨Z1165,Z4741,Z1165,Z1165⟩,⟨Z1862,Z6125,Z1862,Z1862⟩,⟨Z2522,(R (R Z7304 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z466,Z3799,Z466,Z466⟩,⟨Z1353,Z4940,Z1353,Z1353⟩,⟨Z2067,(R (R Z6783 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u62 Z2743 62),(R (R Z7447 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z595,(R (R Z4122 u15 15) u79 79),Z595,Z595⟩,⟨(R u29 Z1475 29),(R (R Z5195 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2229,Z6891,Z2229,Z2229⟩,⟨(R Z3025 u63 63),Z7550,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7819,(R u65 Z126 65)⟩,⟨Z1018,Z4370,Z1018,Z1018⟩,⟨Z1789,Z5448,Z1789,Z1789⟩,⟨(R u45 Z2383 45),Z7153,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z294,Z3644,Z294,Z294⟩,⟨(R u88 Z1230 88),(R (R Z4774 u15 15) u79 79),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1924,(R (R Z6329 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z7356,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1380,Z4986,Z1380,Z1380⟩,⟨(R u109 Z2116 109),(R Z6805 u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7464 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4170,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5217 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2251,(R (R Z6941 u16 16) u80 80),Z2251,Z2251⟩,⟨(R u124 Z3087 124),Z7600,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3098 124),Z7612,(R u1 Z10 1)⟩,⟨(R Z695 u16 16),(R (R Z4195 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5226 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2266 u60 60),Z6948,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z139,Z3454,(R Z7831 u128 128),Z139⟩,⟨Z1023,Z4422,Z1023,Z1023⟩,⟨Z1815,Z5468,Z1815,Z1815⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7169 u128 128),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z299,Z3656,Z299,Z299⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4785,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1945,(R (R Z6342 u16 16) u80 80),Z1945,Z1945⟩,⟨Z2575,Z7370,Z2575,Z2575⟩⟩,⟨⟨Z502,Z3866,Z502,Z502⟩,⟨Z1391,Z5006,Z1391,Z1391⟩,⟨Z2144,Z6812,Z2144,Z2144⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7469 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7733,(R u65 Z28 65)⟩,⟨Z894,(R (R Z4216 u15 15) u79 79),Z894,Z894⟩,⟨(R u93 Z1580 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2283,Z7004,Z2283,Z2283⟩⟩,⟨⟨Z166,Z3510,Z166,Z166⟩,⟨(R u93 Z1076 93),Z4526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5612,Z1832,Z1832⟩,⟨(R (R Z2485 u80 80) u128 128),Z7224,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z360,Z3716,Z360,Z360⟩,⟨(R u93 Z1287 93),Z4839,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1972,Z6727,Z1972,Z1972⟩,⟨(R u113 Z2615 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z541,Z4007,Z541,Z541⟩,⟨Z1418,(R (R Z5066 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2176,(R Z6847 u128 128),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,(R Z7758 u128 128),(R u1 Z45 1)⟩,⟨Z936,Z4262,Z936,Z936⟩,⟨Z1659,Z5314,Z1659,Z1659⟩,⟨(R u109 Z2315 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z194,Z3572,Z194,Z194⟩,⟨(R u88 Z1124 88),Z4651,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1851,Z5738,Z1851,Z1851⟩,⟨(R u113 Z2510 113),Z7278,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3760,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1329,(R (R Z4922 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u39 Z2031 39),(R (R Z6764 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7434 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,⟨(R u124 Z1452 124),Z5133,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2198,Z6865,Z2198,Z2198⟩,⟨(R u124 Z2986 124),Z7525,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,(R Z7793 u128 128),(R u1 Z99 1)⟩,⟨Z993,Z4327,Z993,Z993⟩,⟨Z1749,Z5376,Z1749,Z1749⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7119,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z276,Z3617,Z276,Z276⟩,⟨(R Z1171 u24 24),Z4754,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,(R (R Z6233 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z7313,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z475,Z3818,Z475,Z475⟩,⟨Z1358,Z4955,Z1358,Z1358⟩,⟨(R u120 Z2072 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2757 u56 56),(R (R Z7453 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z607,Z4138,Z607,Z607⟩,⟨(R u93 Z1484 93),(R (R Z5201 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2237,(R Z6900 u128 128),Z2237,Z2237⟩,⟨(R u127 (R u124 Z3031 124) 127),Z7580,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3102 124),(R Z7622 u128 128),(R u1 Z15 1)⟩,⟨(R Z719 u80 80),(R (R Z4200 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5235 u15 15) u79 79),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2270,Z6960,Z2270,Z2270⟩⟩,⟨⟨Z148,Z3488,Z148,Z148⟩,⟨(R u88 Z1027 88),Z4434,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨Z2452,(R (R Z7189 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨(R Z321 u15 15),Z3677,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4789,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1949,Z6357,Z1949,Z1949⟩,⟨(R u49 Z2579 49),Z7377,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z506,Z3875,Z506,Z506⟩,⟨Z1401,Z5022,Z1401,Z1401⟩,⟨Z2156,Z6830,Z2156,Z2156⟩,⟨(R u120 Z2869 120),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,Z7739,(R u65 Z32 65)⟩,⟨Z905,(R (R Z4226 u15 15) u79 79),Z905,Z905⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5262 u15 15) u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u124 Z2287 124),Z7011,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z178,Z3531,Z178,Z178⟩,⟨Z1091,Z4556,Z1091,Z1091⟩,⟨Z1836,Z5654,Z1836,Z1836⟩,⟨(R u49 Z2493 49),Z7254,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3726,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1307,Z4861,Z1307,Z1307⟩,⟨Z1976,Z6741,Z1976,Z1976⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z548,Z4012,Z548,Z548⟩,⟨Z1425,Z5075,Z1425,Z1425⟩,⟨Z2180,Z6851,Z2180,Z2180⟩,⟨(R u113 Z2933 113),Z7490,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7773,(R u65 Z65 65)⟩,⟨Z962,Z4274,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5340,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2321 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3581,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),Z4676,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1855,Z5802,Z1855,Z1855⟩,⟨(R u113 Z2514 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3764,Z429,Z429⟩,⟨Z1341,(R (R Z4926 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u39 Z2037 39),Z6772,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2688 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z581,Z4082,Z581,Z581⟩,⟨(R u124 Z1458 124),Z5143,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2211,Z6872,Z2211,Z2211⟩,⟨(R Z2997 u126 126),Z7533,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,Z7799,(R u1 Z103 1)⟩,⟨Z1003,Z4334,Z1003,Z1003⟩,⟨Z1759,Z5403,Z1759,Z1759⟩,⟨(R u109 Z2357 109),Z7138,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z285,Z3632,Z285,Z285⟩,⟨(R u88 Z1179 88),Z4763,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1871,(R Z6289 u128 128),Z1871,Z1871⟩,⟨(R u49 Z2531 49),Z7344,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z481,Z3842,Z481,Z481⟩,⟨Z1363,Z4960,Z1363,Z1363⟩,⟨(R u120 Z2076 120),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2772 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4151,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5209 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,(R (R Z6933 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u127 Z3038 127),(R Z7587 u128 128),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u62 (R Z3180 u61 61) 62),Z7691,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4207 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5240 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 Z2274 124),Z6966,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z158,Z3495,Z158,Z158⟩,⟨Z1031,Z4450,Z1031,Z1031⟩,⟨Z1824,Z5554,Z1824,Z1824⟩,⟨(R Z2459 u16 16),(R (R Z7194 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3688,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4801,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1956,Z6717,Z1956,Z1956⟩,⟨(R u49 Z2590 49),Z7386,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z510,Z3879,Z510,Z510⟩,⟨Z1409,(R (R Z5057 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2161,(R Z6838 u128 128),Z2161,Z2161⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7477 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,Z7743,(R u1 Z37 1)⟩,⟨Z920,(R (R Z4231 u15 15) u79 79),Z920,Z920⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5271 u15 15) u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2299 45),Z7022,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z186,Z3542,Z186,Z186⟩,⟨Z1113,Z4594,Z1113,Z1113⟩,⟨Z1842,Z5667,Z1842,Z1842⟩,⟨(R u49 Z2499 49),Z7259,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z380,Z3735,Z380,Z380⟩,⟨Z1317,Z4871,Z1317,Z1317⟩,⟨(R u39 Z1989 39),Z6754,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R Z7415 u16 16) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z562,Z4024,Z562,Z562⟩,⟨(R Z1439 u60 60),Z5095,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2184,Z6856,Z2184,Z2184⟩,⟨(R u62 Z2953 62),Z7496,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7777,(R u65 Z69 65)⟩,⟨Z983,Z4286,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5347,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,(R (R Z7077 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z260,Z3591,Z260,Z260⟩,⟨Z1146,Z4736,Z1146,Z1146⟩,⟨Z1859,(R (R Z6109 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2519 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R (R Z4931 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2045,(R (R Z6779 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u113 Z2720 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4095,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1470 29),Z5173,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2220,(R Z6882 u128 128),Z2220,Z2220⟩,⟨(R (R Z3020 u60 60) u63 63),Z7546,(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3422,(R Z7814 u128 128),(R u65 Z117 65)⟩,⟨(R Z1010 u24 24),Z4346,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1763,Z5433,Z1763,Z1763⟩,⟨(R u109 Z2364 109),Z7145,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z290,Z3639,Z290,Z290⟩,⟨Z1193,(R (R Z4771 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R (R Z6309 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),(R Z7352 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z3848,Z491,Z491⟩,⟨Z1369,Z4979,Z1369,Z1369⟩,⟨(R u45 Z2090 45),Z6799,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2787,(R (R Z7461 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4162,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2246,(R (R Z6938 u16 16) u80 80),Z2246,Z2246⟩,⟨(R u124 Z3081 124),Z7597,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3256 127),Z7706,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4211 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R (R Z5248 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2279,Z6995,Z2279,Z2279⟩⟩,⟨⟨Z162,Z3501,Z162,Z162⟩,⟨Z1039,Z4515,Z1039,Z1039⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨Z2472,(R (R Z7199 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3710,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1255 29),Z4827,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,Z6722,Z1963,Z1963⟩,⟨(R u113 Z2604 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z522,(R (R Z3983 u15 15) u79 79),Z522,Z522⟩,⟨Z1413,(R (R Z5061 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2171,Z6842,Z2171,Z2171⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7481 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z7749,(R u1 Z41 1)⟩,⟨Z931,(R (R Z4236 u15 15) u79 79),Z931,Z931⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5280 u15 15) u79 79),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 Z2310 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z190,Z3564,Z190,Z190⟩,⟨(R Z1118 u24 24),Z4600,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z5719,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z7267,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3741,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1323,Z4911,Z1323,Z1323⟩,⟨(R u39 Z1999 39),Z6758,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7419 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z567,(R (R Z4054 u15 15) u79 79),Z567,Z567⟩,⟨(R u124 Z1446 124),Z5117,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2188,Z6861,Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z7517,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3385,Z7784,(R u1 Z89 1)⟩,⟨Z988,Z4318,Z988,Z988⟩,⟨Z1733,Z5358,Z1733,Z1733⟩,⟨(R u45 Z2333 45),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,Z3613,Z267,Z267⟩,⟨Z1166,Z4742,Z1166,Z1166⟩,⟨Z1863,Z6133,Z1863,Z1863⟩,⟨(R u49 Z2523 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z469,Z3800,Z469,Z469⟩,⟨Z1354,Z4941,Z1354,Z1354⟩,⟨(R u120 Z2068 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2744,(R (R Z7448 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z599,(R (R Z4123 u15 15) u79 79),Z599,Z599⟩,⟨(R u29 Z1477 29),(R (R Z5196 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6892,Z2230,Z2230⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z7551 u128 128),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7821,(R u65 Z127 65)⟩,⟨Z1019,Z4374,Z1019,Z1019⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7156,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z295,Z3647,Z295,Z295⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z4775 u15 15) u79 79),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1936,(R (R Z6330 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u113 Z2556 113),Z7362,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,Z3855,Z497,Z497⟩,⟨Z1381,Z4991,Z1381,Z1381⟩,⟨(R u109 Z2121 109),Z6807,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7465 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4190 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2253,(R (R Z6942 u16 16) u80 80),Z2253,Z2253⟩,⟨(R u124 Z3088 124),(R Z7604 u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R u124 Z3099 124) u128 128),Z7613,(R u1 Z11 1)⟩,⟨Z696,(R (R Z4196 u15 15) u79 79),Z696,Z696⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5228 u15 15) u79 79),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2267 u60 60),Z6949,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z141,Z3455,Z7833,Z141⟩,⟨Z1024,Z4427,Z1024,Z1024⟩,⟨(R Z1817 u103 103),Z5476,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z300,Z3671,Z300,Z300⟩,⟨(R u88 Z1238 88),Z4786,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1946,(R (R (R Z6345 u16 16) u80 80) u128 128),Z1946,Z1946⟩,⟨(R u49 Z2576 49),Z7371,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨Z1394,Z5007,Z1394,Z1394⟩,⟨Z2150,Z6813,Z2150,Z2150⟩,⟨(R u127 Z2828 127),(R (R Z7470 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R Z3263 u125 125) 127),Z7734,(R u65 Z29 65)⟩,⟨Z895,(R (R Z4218 u15 15) u79 79),Z895,Z895⟩,⟨(R u93 Z1581 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u124 Z2284 124),(R Z7008 u128 128),(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z167,Z3527,Z167,Z167⟩,⟨(R u93 Z1077 93),Z4527,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5620,Z1833,Z1833⟩,⟨(R (R Z2486 u80 80) u128 128),Z7240,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z366,Z3718,Z366,Z366⟩,⟨(R u93 Z1292 93),Z4849,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1973,(R (R Z6733 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u113 Z2616 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z542,Z4008,Z542,Z542⟩,⟨Z1419,(R (R Z5067 u15 15) u79 79),Z1419,Z1419⟩,⟨Z2177,Z6848,Z2177,Z2177⟩,⟨(R Z2916 u61 61),(R (R Z7486 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7769,(R u65 Z62 65)⟩,⟨Z941,Z4266,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2317 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1132 88),Z4654,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1852,Z5754,Z1852,Z1852⟩,⟨(R u113 Z2511 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3761,Z406,Z406⟩,⟨Z1330,(R (R Z4923 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u39 Z2032 39),Z6769,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2673 120),(R (R Z7435 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,⟨(R u124 Z1454 124),Z5138,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2199,Z6867,Z2199,Z2199⟩,⟨(R u124 Z2987 124),Z7526,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,(R Z7795 u128 128),(R u1 Z100 1)⟩,⟨Z997,Z4330,Z997,Z997⟩,⟨Z1750,Z5377,Z1750,Z1750⟩,⟨(R u45 Z2338 45),Z7121,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z281,Z3618,Z281,Z281⟩,⟨(R Z1172 u24 24),Z4755,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1868,(R (R Z6234 u16 16) u80 80),Z1868,Z1868⟩,⟨(R u49 Z2528 49),Z7318,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1359,Z4956,Z1359,Z1359⟩,⟨(R u120 Z2073 120),(R (R Z6789 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2763 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z611,Z4142,Z611,Z611⟩,⟨(R u93 Z1485 93),(R (R Z5202 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2238,(R (R Z6902 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u127 (R u124 Z3032 124) 127),Z7581,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u124 Z3103 124) u128 128),(R Z7629 u128 128),(R u1 Z16 1)⟩,⟨(R Z720 u80 80),(R (R Z4202 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5236 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2271 124),Z6961,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z150,Z3489,Z150,Z150⟩,⟨(R u88 Z1028 88),Z4442,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1821,Z5536,Z1821,Z1821⟩,⟨Z2456,(R (R Z7191 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z329,Z3680,Z329,Z329⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4794,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1950,(R Z6529 u128 128),Z1950,Z1950⟩,⟨(R u49 Z2586 49),Z7378,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z507,Z3876,Z507,Z507⟩,⟨Z1406,Z5023,Z1406,Z1406⟩,⟨Z2157,Z6831,Z2157,Z2157⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7474 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R Z7740 u128 128),(R u65 Z34 65)⟩,⟨Z906,(R (R Z4227 u15 15) u79 79),Z906,Z906⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5263 u15 15) u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u124 Z2288 124),(R Z7015 u128 128),(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z182,Z3533,Z182,Z182⟩,⟨Z1095,Z4562,Z1095,Z1095⟩,⟨Z1837,Z5656,Z1837,Z1837⟩,⟨(R u49 Z2494 49),Z7255,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3729,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1309,Z4862,Z1309,Z1309⟩,⟨(R u39 Z1983 39),(R (R Z6749 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7412 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4015,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1427,Z5081,Z1427,Z1427⟩,⟨Z2181,Z6853,Z2181,Z2181⟩,⟨(R u113 Z2934 113),Z7492,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,Z7774,(R u65 Z66 65)⟩,⟨Z970,Z4275,Z970,Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5341,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2322 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z244,Z3582,Z244,Z244⟩,⟨(R u88 Z1137 88),Z4733,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1856,(R (R Z5970 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R (R Z4927 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u39 Z2039 39),Z6773,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2713 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z585,Z4086,Z585,Z585⟩,⟨(R u124 Z1459 124),Z5150,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2212,(R Z6873 u128 128),Z2212,Z2212⟩,⟨Z2999,Z7534,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3415,(R Z7802 u128 128),(R u1 Z104 1)⟩,⟨Z1004,Z4336,Z1004,Z1004⟩,⟨Z1760,Z5422,Z1760,Z1760⟩,⟨(R u109 Z2359 109),Z7139,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z287,Z3633,Z287,Z287⟩,⟨(R u88 Z1180 88),(R (R Z4768 u15 15) u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6293 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2532 49),Z7345,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z483,Z3843,Z483,Z483⟩,⟨Z1364,Z4970,Z1364,Z1364⟩,⟨(R Z2078 u103 103),Z6793,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2773 120),(R (R Z7458 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z615,Z4152,Z615,Z615⟩,⟨(R u93 Z1490 93),(R (R Z5210 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,(R (R Z6935 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u127 Z3043 127),Z7589,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u62 (R Z3181 u61 61) 62),Z7695,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4208 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5241 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2275,Z6984,Z2275,Z2275⟩⟩,⟨⟨Z159,Z3496,Z159,Z159⟩,⟨(R u88 Z1032 88),Z4452,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1825,Z5587,Z1825,Z1825⟩,⟨(R Z2460 u16 16),(R (R Z7195 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨(R Z349 u103 103),Z3691,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4806,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1957,Z6718,Z1957,Z1957⟩,⟨(R u49 Z2591 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z511,Z3881,Z511,Z511⟩,⟨Z1410,(R (R Z5058 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2164,Z6839,Z2164,Z2164⟩,⟨(R u120 Z2878 120),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,Z7746,(R u1 Z38 1)⟩,⟨Z927,(R (R Z4232 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1628 u24 24),(R (R Z5272 u15 15) u79 79),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u45 Z2302 45),(R Z7033 u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z187,Z3543,Z187,Z187⟩,⟨Z1114,Z4596,Z1114,Z1114⟩,⟨Z1844,Z5675,Z1844,Z1844⟩,⟨(R u49 Z2500 49),(R Z7264 u128 128),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3737,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1318,(R (R Z4904 u15 15) u79 79),Z1318,Z1318⟩,⟨(R u39 Z1993 39),Z6755,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z7416 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4026,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1442,Z5106,Z1442,Z1442⟩,⟨Z2185,Z6857,Z2185,Z2185⟩,⟨Z2956,(R Z7500 u128 128),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,Z7779,(R u65 Z70 65)⟩,⟨Z984,Z4287,Z984,Z984⟩,⟨Z1712,Z5352,Z1712,Z1712⟩,⟨(R u45 Z2330 45),(R (R Z7078 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z261,Z3593,Z261,Z261⟩,⟨Z1148,Z4738,Z1148,Z1148⟩,⟨Z1860,(R (R Z6110 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2520 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1349,(R (R Z4932 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2048,(R (R Z6780 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z2731 u125 125),(R (R Z7445 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,⟨(R u29 Z1473 29),(R (R Z5193 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,(R (R Z6886 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3021 u60 60) u63 63),Z7547,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R Z7816 u128 128),(R u65 Z118 65)⟩,⟨(R u88 Z1016 88),Z4350,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R Z2381 u126 126),(R Z7151 u128 128),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z291,Z3641,Z291,Z291⟩,⟨Z1200,(R (R Z4772 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R (R Z6313 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z7353,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3850,Z492,Z492⟩,⟨Z1370,Z4980,Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z6800,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2803 39),(R (R Z7462 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4163,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1496 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2247,(R (R Z6939 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u124 Z3082 124),Z7598,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7711 u128 128),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4212 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2280 124),Z6996,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z163,Z3503,Z163,Z163⟩,⟨(R u29 Z1044 29),Z4518,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1829,Z5608,Z1829,Z1829⟩,⟨(R Z2482 u128 128),(R (R Z7200 u16 16) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z353,Z3712,Z353,Z353⟩,⟨Z1278,Z4828,Z1278,Z1278⟩,⟨Z1968,Z6723,Z1968,Z1968⟩,⟨(R u113 Z2605 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z532,(R (R Z3984 u15 15) u79 79),Z532,Z532⟩,⟨Z1414,(R (R Z5062 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2172,Z6843,Z2172,Z2172⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R (R Z7482 u16 16) u80 80) u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,Z7750,(R u1 Z42 1)⟩,⟨Z932,Z4254,Z932,Z932⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z5292 u15 15) u79 79),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7059,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z191,Z3566,Z191,Z191⟩,⟨(R Z1119 u24 24),Z4602,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z5720,Z1848,Z1848⟩,⟨(R u113 Z2507 113),Z7269,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3756,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1325,Z4912,Z1325,Z1325⟩,⟨(R u39 Z2001 39),Z6759,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2666 120),(R (R Z7420 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z568,(R (R Z4055 u15 15) u79 79),Z568,Z568⟩,⟨(R u124 Z1448 124),Z5122,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2189,(R Z6862 u128 128),Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R Z7521 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3392,Z7785,(R u1 Z90 1)⟩,⟨Z989,Z4319,Z989,Z989⟩,⟨Z1734,Z5364,Z1734,Z1734⟩,⟨(R u45 Z2334 45),(R Z7094 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z269,Z3614,Z269,Z269⟩,⟨Z1167,Z4744,Z1167,Z1167⟩,⟨Z1864,Z6141,Z1864,Z1864⟩,⟨(R u49 Z2524 49),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3811,Z471,Z471⟩,⟨Z1355,Z4942,Z1355,Z1355⟩,⟨Z2069,(R (R Z6785 u16 16) u80 80),Z2069,Z2069⟩,⟨(R u62 Z2751 62),(R (R Z7450 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z600,(R (R Z4124 u15 15) u79 79),Z600,Z600⟩,⟨(R u29 Z1478 29),(R (R Z5197 u15 15) u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2232,Z6893,Z2232,Z2232⟩,⟨(R u124 Z3028 124),Z7552,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,Z7823,(R u65 Z128 65)⟩,⟨(R u88 Z1020 88),Z4382,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1812 u103 103),Z5459,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7157 u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z296,Z3649,Z296,Z296⟩,⟨(R u88 Z1233 88),(R (R Z4777 u15 15) u79 79),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1937,(R (R Z6337 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u113 Z2557 113),Z7363,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z498,Z3856,Z498,Z498⟩,⟨Z1382,Z4992,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z6809,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2817 120),(R (R Z7466 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z671,(R (R Z4191 u15 15) u79 79),Z671,Z671⟩,⟨(R u29 Z1503 29),(R (R Z5223 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2255,(R (R Z6943 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u124 Z3092 124),Z7606,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33932 ok33932)
