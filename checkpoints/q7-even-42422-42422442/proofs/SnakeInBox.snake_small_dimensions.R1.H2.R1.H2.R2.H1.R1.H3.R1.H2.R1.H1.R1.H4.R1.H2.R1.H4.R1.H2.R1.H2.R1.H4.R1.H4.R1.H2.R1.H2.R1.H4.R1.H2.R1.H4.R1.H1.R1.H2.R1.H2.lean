import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s39823 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 1107994370387132486) (lf 57349)) (node (lf 8486322024707362447522) (lf 1135012670153392192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 9297933724652820332584) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291503) (lf 954868680561950784) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13355901063) (lf 878288799225069596) (lf 9076861008551869251592) (lf 13355901063)) (node (lf 7449468967) (lf 6420178592157042720796) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653364932) (lf 783720899605282860) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298262528114529304756) (lf 698136016694919176) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801122323) (lf 963857187447791646) (lf 9076861015148939018260) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369933) (lf 9297969756748374245422) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 85221681332238) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 954858784151683107) (lf 17180590136) (lf 1302559)) (node (lf 12684992669) (lf 1116988375703076894) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 98962489540660) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 140748495216676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3228003) (lf 1071984265065775208) (lf 1597575)) (node (lf 7046766629) (lf 139651063988296) (lf 7046766629) (lf 7046766629)) (node (lf 1925323) (lf 7822230227550390878248) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 963886874261880904) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 878301993364799516) (lf 140746884055052) (lf 5033517067)) (node (lf 4362461229) (lf 7084306414808068325404) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038389123694614) (lf 819749695282135084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204444672183) (lf 85221278679048) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99516339626117) (lf 810740302842593320) (lf 747687701855387684) (lf 99516339626117)) (node (lf 31339772813353) (lf 1144000075715411996) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038111) (lf 9298023799943902789678) (lf 14967038111) (lf 14967038111)) (node (lf 17249050873) (lf 137998641856532) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 1144009971319988270) (lf 8707908145663846449220) (lf 319523)) (node (lf 12953575583) (lf 819742000042917918) (lf 12953575583) (lf 12953575583)) (node (lf 16577798375) (lf 1135043457619820596) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 1130538757541249062) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 630578720528236552) (lf 4630814725)) (node (lf 127554691580040) (lf 963886874261880899) (lf 127554691580040) (lf 127554691580040)) (node (lf 1958087) (lf 9371810772940340330536) (lf 1958087) (lf 1958087)) (node (lf 16443662547) (lf 136353803845708) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907278172292) (lf 85768349966364) (lf 9076473702282449567758) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 774704904257503260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210438565960) (lf 954857684640268332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9372058511608756486326) (lf 666609718919331852) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671546503) (lf 810742501865848876) (lf 1153049058962374692) (lf 10671546503)) (node (lf 1548459) (lf 6420223629252828135454) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 954858784957300782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 85222217941014) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 100066497462326) (lf 1153051260267364422) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1134993975838048286) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 100062001201206) (lf 16712016103) (lf 16712016103)) (node (lf 3506497) (lf 135250333057080) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 1153012773199069192) (lf 2617319431)) (node (lf 3020201997) (lf 16643784771) (lf 3020201997) (lf 3020201997)) (node (lf 8929188018558074372242) (lf 963862685677174824) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 1144050659022061652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745353871) (lf 783715955963707422) (lf 9076842997451894620174) (lf 11745353871)) (node (lf 134702322458773) (lf 7084360458003596869660) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 1117010366875484204) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1107970729880502284) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 107213927219244) (lf 140748629147686) (lf 237595)) (node (lf 4362575917) (lf 774706002158518302) (lf 4362575917) (lf 4362575917)) (node (lf 7852597349) (lf 819754093328646196) (lf 7852597349) (lf 7852597349)) (node (lf 3326231) (lf 137999715598372) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 105557948653632) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 136350045831198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478797) (lf 1144050657008795702) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293515) (lf 1130533261996294212) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 127553751547992) (lf 548871)) (node (lf 1384489) (lf 13086851144) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 7084333443002902364200) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 963875879816708160) (lf 16040943791) (lf 16040943791))) (node (node (lf 2751537159) (lf 774708756574732316) (lf 639588118806249484) (lf 2751537159)) (node (lf 96218744414351) (lf 711654507863588892) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002017000365523092) (lf 6715425585324827770924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260727) (lf 698140414741495816) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10537312403) (lf 136350381883422) (lf 140747555143702) (lf 10537312403)) (node (lf 100617327796375) (lf 9298023790048298139676) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803997) (lf 7822239238048180518958) (lf 14832803997) (lf 14832803997)) (node (lf 141304358953199) (lf 1062934733740933134) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10551960982613777399822) (lf 963877534318641198) (lf 140753326932024) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 7084360459103108497438) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 98962489573428) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 882796796832153638) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3178857) (lf 1130538761970434152) (lf 1335443)) (node (lf 3825541129) (lf 117653516156995) (lf 3825541129) (lf 3825541129)) (node (lf 59928551710733) (lf 7084369471799921393704) (lf 59928551710733) (lf 59928551710733)) (node (lf 1958125) (lf 136353803845704) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 85766739353628) (lf 891789697939456012) (lf 11476787339)) (node (lf 368681) (lf 756690505747988508) (lf 368681) (lf 368681)) (node (lf 135804116066455) (lf 1116992774689177644) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 1062934733338279944) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7822230220957683957892) (lf 92369916067880) (lf 1044925280483213348) (lf 7822230220957683957892)) (node (lf 11511056563710617616424) (lf 9371900838335818137628) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1585320401457348696) (lf 963865983540854830) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124410560) (lf 1130512368053829652) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1368227) (lf 98966985834548) (lf 1153051260133146692) (lf 1368227)) (node (lf 17114325175) (lf 864777994706092062) (lf 17114325175) (lf 17114325175)) (node (lf 16040911047) (lf 864791189114060854) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 107762541953080) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11074084997) (lf 3309935) (lf 9076437670186895654920) (lf 11074084997)) (node (lf 7181017131) (lf 136353669611587) (lf 7181017131) (lf 7181017131)) (node (lf 16040681671) (lf 136350716723240) (lf 16040681671) (lf 16040681671)) (node (lf 16309182643) (lf 139646433230924) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907278172292) (lf 136352529350684) (lf 882783596854050830) (lf 774704907278172292)) (node (lf 64324987412517) (lf 6641611578635998052380) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 1144008871808401452) (lf 761931) (lf 761931)) (node (lf 141303956283625) (lf 85221546852364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 864785690750451747) (lf 140748628885542) (lf 14429642887)) (node (lf 1564843) (lf 756691603649003550) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 963865984212058158) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 137998776336406) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063557) (lf 954870335600754742) (lf 1071984262045827160) (lf 99517145063557)) (node (lf 1630403) (lf 86867861667870) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 954863183003811894) (lf 16712016041) (lf 16712016041)) (node (lf 3195205) (lf 17181925432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 140746615619592) (lf 4764852231)) (node (lf 95119232770189) (lf 138551552344160) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 136350716919848) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 1144031961552781398) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122889) (lf 819744752982736926) (lf 738671708655091732) (lf 122889)) (node (lf 1098977826827436180) (lf 9297969746852769595420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 1135001672419639340) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347548) (lf 698140415144149006) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 1135001672419401772) (lf 891820483057057848) (lf 1269907)) (node (lf 4094074909) (lf 774706003769131038) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 9297978767246163886132) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 1130512369127571492) (lf 3473693) (lf 3473693))) (node (node (lf 88859811084653856798556166) (lf 107215269232704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 1144050655398182942) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792233005) (lf 963875879145504832) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 1130538759554515012) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 138004682096728) (lf 1106053)) (node (lf 3825541159) (lf 117660831105096) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745161) (lf 7895990182247599030312) (lf 57730333745161) (lf 57730333745161)) (node (lf 2089199) (lf 136352327532608) (lf 2089199) (lf 2089199))) (node (node (lf 11342520453) (lf 783715955829489692) (lf 8707538819708075819020) (lf 11342520453)) (node (lf 131403384938639) (lf 711654509474201628) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 7822230229749414133804) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390102) (lf 747682759421771784) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670547) (lf 1134993975838007326) (lf 1153029266813255702) (lf 117108525670547)) (node (lf 135801968320663) (lf 136349911416860) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 9297978763947629002798) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099197104318) (lf 1130537656418992142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819095695) (lf 107214061436974) (lf 8560181070686570725444) (lf 12819095695)) (node (lf 4228309039) (lf 7896017198347805163550) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 1117009267900710964) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 137999850078246) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1130537662727225452) (lf 1409359877)) (node (lf 92919941079177) (lf 13087014988) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052438445024641036) (lf 1116992774420742184) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17248919785) (lf 138555109113928) (lf 17248919785) (lf 17248919785))) (node (node (lf 1946263563) (lf 954848888546943004) (lf 1062926485121859596) (lf 1946263563)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 864785691555921964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323383) (lf 1098963530357309448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47830836371463) (lf 963877533915988008) (lf 882795692824231972) (lf 47830836371463)) (node (lf 499739) (lf 9371909845535072895004) (lf 499739) (lf 499739)) (node (lf 193520556818520) (lf 1144009971320029230) (lf 193520556818520) (lf 193520556818520)) (node (lf 3219847) (lf 1130531059751780372) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 98966986031156) (lf 1062958370959065158) (lf 29140078370853)) (node (lf 9371810785588483047582) (lf 864777996316704798) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15503777959) (lf 1116998272918487094) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 10402594872) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3162487) (lf 1153003977105915912) (lf 13221601413)) (node (lf 15772000427) (lf 1144030866671910996) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770662473870) (lf 963862685006004264) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727329415221) (lf 963886874932985940) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 2080497671) (lf 1144000075715338268) (lf 140747018272782) (lf 2080497671)) (node (lf 64324987297813) (lf 783712102170083356) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 136350985191468) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140754200477928) (lf 1130512367516958732) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 100615985488007) (lf 107213927022636) (lf 9076680881059448520742) (lf 100615985488007)) (node (lf 1466523) (lf 756691605259616286) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 136351119573038) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 1130534358420930582) (lf 3457297) (lf 3457297))) (node (node (lf 125906229502117) (lf 107214598307894) (lf 1108016358136594520) (lf 125906229502117)) (node (lf 46734412161093) (lf 954849988864278558) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960523) (lf 963870382258569270) (lf 7449960523) (lf 7449960523)) (node (lf 3162439) (lf 1130512371275055172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 1153029265873731592) (lf 9597689991)) (node (lf 1062944631225090188) (lf 138555109113923) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762089264516544363790356) (lf 1144050656069271592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 138555109113952) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 878307491057238046) (lf 7305793440084505690132) (lf 1543675923)) (node (lf 31339772796951) (lf 7822239228152575868956) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 9372080991117006307372) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 747682759824424974) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606868) (lf 810743601377476654) (lf 140750642249784) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 6641611579735509680158) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 7896071253637961613364) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 1130531060825522212) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 105564055797824) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504451858498) (lf 6715389554328785485864) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104127639725) (lf 1144019866924679232) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424597) (lf 138001997561926) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 17180876888) (lf 1597573)) (node (lf 57728185999399) (lf 16644595784) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 9371729708147047514152) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 1144050657679884352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2885787659) (lf 810733699330375708) (lf 747674509863337996) (lf 2885787659)) (node (lf 1071961176664260750) (lf 6346436651858344083484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 9297969755648862617644) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 882790748243132424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295474325) (lf 1144021518340046878) (lf 1107967979624792086) (lf 14295474325)) (node (lf 1107986125593821334) (lf 963856087936237596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376054815) (lf 7822284274044454305838) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002305) (lf 1130493676355878932) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1581215) (lf 1135002774548742190) (lf 1044942872669519940) (lf 1581215)) (node (lf 8523341871) (lf 9371756724247253647390) (lf 8523341871) (lf 8523341871)) (node (lf 7986798663) (lf 9371909858729212428340) (lf 7986798663) (lf 7986798663)) (node (lf 3178801) (lf 1130533259983028262) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 140754334629998) (lf 2483134469)) (node (lf 92919873962120) (lf 138551552344140) (lf 92919873962120) (lf 92919873962120)) (node (lf 12249124504285601103884) (lf 7896071247040891846696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140753462198504) (lf 136353669611596) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 5167751181) (lf 963856087935901724) (lf 666610813934665742) (lf 5167751181)) (node (lf 12148170899) (lf 774704902646890524) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603593) (lf 1116998272247398444) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372063017957968363702) (lf 140747891343368) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84023517546408279781031942) (lf 1134999476013858856) (lf 8560181053094384680996) (lf 84023517546408279781031942)) (node (lf 1007679) (lf 1135043456009207836) (lf 1007679) (lf 1007679)) (node (lf 827459) (lf 136351119409198) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 1130538756333289492) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 136351521988660) (lf 8781695123058330501190) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 86866519457822) (lf 17248559295) (lf 17248559295)) (node (lf 13282128667113555558440) (lf 136351656247350) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3350935) (lf 138004547862584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3309943) (lf 7231871349203642138632) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1135024762163740739) (lf 1417261) (lf 1417261)) (node (lf 16309199059) (lf 1144006672785178664) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028083) (lf 136353669709908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 774706000279396382) (lf 1153030365788028942) (lf 11745222795)) (node (lf 99517816152213) (lf 1116988375568859164) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 1117009267363840044) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 1130531059214909452) (lf 1040507) (lf 1040507))) (node (node (lf 10134659209) (lf 954870334929666092) (lf 9076689888258703278118) (lf 10134659209)) (node (lf 2056347) (lf 6420241643651337650206) (lf 2056347) (lf 2056347)) (node (lf 1990819) (lf 1144050656471924782) (lf 1990819) (lf 1990819)) (node (lf 3211543) (lf 140754333909014) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 1135007169977434147) (lf 9076870070726705397868) (lf 8412526040113757855906)) (node (lf 55530505150469) (lf 963857188119035934) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906726091) (lf 136351656443958) (lf 15906726091) (lf 15906726091)) (node (lf 3342663) (lf 138001863344196) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 1044909887320686600) (lf 10134610055)) (node (lf 1433647) (lf 1144052854756982908) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 7084333445201925619756) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 137999715434523) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 86866519416862) (lf 891794095985967124) (lf 14161207443)) (node (lf 65424633258007) (lf 9297978754052024352796) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321693) (lf 810743595539005486) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 882790748645785614) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345237) (lf 878307492130979886) (lf 127550328864824) (lf 14832345237)) (node (lf 16980123837) (lf 783713201681711134) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 9371810779537410097204) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 1130534359360454692) (lf 3178789) (lf 3178789))) (node (node (lf 100617059360903) (lf 136352328081472) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 7822194198753371848744) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590573) (lf 136352327368768) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408215) (lf 1130533262130511942) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3293529) (lf 1130538759688732742) (lf 155653)) (node (lf 8486285992611741450374) (lf 1135012667535679552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 9371720700947792756776) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627318318) (lf 1117009268706017344) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 13356032135) (lf 756694358065217564) (lf 1153051256106614792) (lf 13356032135)) (node (lf 7449468943) (lf 6641539521041959993372) (lf 7449468943) (lf 7449468943)) (node (lf 990909030104334484) (lf 1116988376642601004) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040562678857908) (lf 1130481580922486792) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801187861) (lf 89620801650718) (lf 1153055654958497812) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 7896071240443822080028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241755165) (lf 9371756733043346669614) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 137998239465486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551816850382935736334) (lf 954858789453594670) (lf 1108013059601662008) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 9297942726354516951070) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 136351522029620) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 140754334023716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3260771) (lf 1130534363923857512) (lf 1204363)) (node (lf 31338833158153) (lf 116559171977292) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663115) (lf 810740298346299432) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 116554675683400) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 864780749122306076) (lf 882782498684698636) (lf 9597722763)) (node (lf 385069) (lf 756690504405811228) (lf 385069) (lf 385069)) (node (lf 135804116164807) (lf 7822239236948668891180) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440087) (lf 137997836812296) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117108525670533) (lf 819747502097350696) (lf 8560036937906308562980) (lf 117108525670533)) (node (lf 35737953558569) (lf 954848889352650780) (lf 35737953558569) (lf 35737953558569)) (node (lf 2089183) (lf 9371810776238875213870) (lf 2089183) (lf 2089183)) (node (lf 141304224751809) (lf 882790749048438804) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 352291) (lf 819754099167117364) (lf 8781695121958818873412) (lf 352291)) (node (lf 17114341567) (lf 1116992773749653534) (lf 17114341567) (lf 17114341567)) (node (lf 15638257863) (lf 1144050656874577972) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 140748628738075) (lf 3424565) (lf 3424565)))) (node (node (node (lf 78582687194285503361908741) (lf 3244399) (lf 1152998479547695112) (lf 78582687194285503361908741)) (node (lf 127554691563656) (lf 963886881576763476) (lf 127554691563656) (lf 127554691563656)) (node (lf 1630351) (lf 954855485617012776) (lf 1630351) (lf 1630351)) (node (lf 16443662515) (lf 1135024762163740748) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771370446980) (lf 107212853477404) (lf 747675607227482126) (lf 85771370446980)) (node (lf 1482805) (lf 1116987276057215004) (lf 1482805) (lf 1482805)) (node (lf 1549287205854937160) (lf 963864884029227052) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141303956300021) (lf 698140415009931276) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12282224791) (lf 810742495423397932) (lf 9076861023945032040484) (lf 12282224791)) (node (lf 1548443) (lf 6641584558137745408030) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1117009267498057774) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 137998776074262) (lf 3514795) (lf 3514795))) (node (node (lf 99517413531813) (lf 107214598111286) (lf 1153052359779008582) (lf 99517413531813)) (node (lf 614467) (lf 1144001175227007006) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 136351656280118) (lf 15638257833) (lf 15638257833)) (node (lf 3522881) (lf 138005219033144) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 882780298319167496) (lf 4764803079)) (node (lf 7315234853) (lf 16644595808) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 1117010366607048744) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 9372081013107238862932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 783713206178758790) (lf 783713201077731358) (lf 9076861011850404134926) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 810733699665920028) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826971) (lf 9298122878036193493036) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 140747891376140) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 136350984929315) (lf 9076843010646034153510) (lf 253979)) (node (lf 4362575901) (lf 774706002426953758) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 7896026217641687826484) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 882795697320525860) (lf 3375389) (lf 3375389))) (node (node (lf 30239724216359) (lf 107215269199936) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182341) (lf 1134993975838244894) (lf 125908377182341) (lf 125908377182341)) (node (lf 68726792478765) (lf 9372080996614564446262) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375437) (lf 1071964473856475204) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 138004279394392) (lf 286739)) (node (lf 2751782949) (lf 116553870278723) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745221) (lf 783718698971414568) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718439) (lf 1117010368217661504) (lf 17114718439) (lf 17114718439))) (node (node (lf 4899282953) (lf 774704902311346204) (lf 1152999579327774732) (lf 4899282953)) (node (lf 131403384971431) (lf 711654508132024348) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653250196) (lf 7084360466799689891884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975162455) (lf 1130485978969063432) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147925139) (lf 136350045593630) (lf 7305793441184017317910) (lf 12147925139)) (node (lf 135801968418983) (lf 9371810766343270563868) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 7896026214343152943150) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 1130533258372415502) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546511) (lf 95663954444323) (lf 140753461166136) (lf 10671546511)) (node (lf 4362592303) (lf 810734799177547806) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 136351522062388) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 1130511269750145062) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3211625) (lf 140754334580840) (lf 1597587)) (node (lf 7046897705) (lf 117660831105100) (lf 7046897705) (lf 7046897705)) (node (lf 59929625468997) (lf 819747495990444072) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248936169) (lf 1135024762163740744) (lf 17248936169) (lf 17248936169))) (node (node (lf 13624270987) (lf 107212853280796) (lf 8560181039900245147660) (lf 13624270987)) (node (lf 532525) (lf 1116985077033926684) (lf 532525) (lf 532525)) (node (lf 1108007568553951430) (lf 9297978762848117375020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421687) (lf 1130533257969762312) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 92363809120296) (lf 1062939679261130788) (lf 1237015)) (node (lf 1405154423445291048) (lf 963856088607408156) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1585320401457348696) (lf 95663954657326) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162371) (lf 85222083985428) (lf 3162371) (lf 3162371))) (node (node (lf 1400995) (lf 107214463893556) (lf 1153052359644790852) (lf 1400995)) (node (lf 12819226783) (lf 864777994974527518) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 7822284278442500816950) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 138001863180344) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13221568645) (lf 3342703) (lf 1152999579059339272) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1135023662652096579) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624729743) (lf 1134999473396187176) (lf 13624729743) (lf 13624729743)) (node (lf 9224480056519836713138) (lf 138555109113932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 94568470126724) (lf 1134992876326379548) (lf 78071231610894) (lf 94568470126724)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 954857684640301100) (lf 778323) (lf 778323)) (node (lf 1153058410315284712) (lf 882790748511567884) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 864785697394393132) (lf 7305793449980110340134) (lf 14429905047)) (node (lf 1564827) (lf 756691603917439006) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1117010367009701934) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1130531059885998102) (lf 3211529) (lf 3211529))) (node (node (lf 125906229469349) (lf 100062001020963) (lf 140753058463832) (lf 125906229469349)) (node (lf 1663171) (lf 136350045667358) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 1117009268034928694) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 891820483057057819) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 7305793433487435923464) (lf 2617434119)) (node (lf 130303739076749) (lf 139648916504672) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610133) (lf 1134999473396383784) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641205973) (lf 1135043459901522006) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 106505) (lf 819741998096760862) (lf 8560027921910960783380) (lf 106505)) (node (lf 9002857884217955877012) (lf 9371756723147742019612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 1144008871808598060) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 1130485979371716622) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 107758045659192) (lf 1269899)) (node (lf 8389107765) (lf 1116987276191432734) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 9371765743541136310324) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 90170356072484) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120682653817520134) (lf 954868679756505152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 9372080983420424912926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429720636300764741676) (lf 105559559307328) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3490125) (lf 140750642962500) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 138005084799064) (lf 1138821)) (node (lf 2751782921) (lf 6443040835) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535098123534404) (lf 783718700582027304) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 17114718383) (lf 1135012667535917120) (lf 17114718383) (lf 17114718383))) (node (node (lf 92368171745412) (lf 783712101566103580) (lf 6125057699778824273932) (lf 92368171745412)) (node (lf 855780147877691534) (lf 1116979579475705884) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 7896017206044386557996) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390070) (lf 1130494775062216712) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 117110136283283) (lf 1135014319085289502) (lf 891795195497594902) (lf 117110136283283)) (node (lf 855784546461073558) (lf 1134992876326420508) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523620447) (lf 9371765740242601426990) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 140754333843470) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191210140077751713934) (lf 136351119163427) (lf 8707755023276515573828) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 810734800788160542) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 963869282746941492) (lf 7986864231) (lf 7986864231)) (node (lf 3195179) (lf 1044926383417786406) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 140754334613612) (lf 2483101701)) (node (lf 128104447402149) (lf 16643620931) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124496039062568972) (lf 9297978760649094119464) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941737) (lf 139654620758088) (lf 1941737) (lf 1941737))) (node (node (lf 5167489029) (lf 954852741669879836) (lf 1071933684510818316) (lf 5167489029)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 7822284272944942678060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310192311) (lf 1130537656016338952) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 92369916264488) (lf 8560172045895129923620) (lf 47832447049751)) (node (lf 1007677) (lf 136349911613468) (lf 1007677) (lf 1007677)) (node (lf 193520556802136) (lf 954858784151928878) (lf 193520556802136) (lf 193520556802136)) (node (lf 3260675) (lf 1130533258775068692) (lf 3260675) (lf 3260675))) (node (node (lf 29140078338053) (lf 98962489499700) (lf 1071965570348023878) (lf 29140078338053)) (node (lf 1581121) (lf 1116998271307874334) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 9298023804341949300790) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 16845045816) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3211639) (lf 738665109437841416) (lf 11074183301)) (node (lf 11745452171) (lf 117654187327555) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 92365419806760) (lf 1728595) (lf 1728595)) (node (lf 68727329300533) (lf 1117010369559838804) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3154370575) (lf 1144021518205829148) (lf 882783598196326414) (lf 3154370575)) (node (lf 93091568025198314593337380) (lf 7822203199355556839452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 1135001672419475500) (lf 1827037) (lf 1827037)) (node (lf 140754200461544) (lf 85221547114508) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 118209782210711) (lf 94568939356204) (lf 1153029267886997542) (lf 118209782210711)) (node (lf 2056371) (lf 1116985077168144414) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1135002771931267118) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1130537656955863062) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565637) (lf 136351656099875) (lf 140753461166168) (lf 125905692565637)) (node (lf 42336097181701) (lf 1117009266424315934) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449960491) (lf 1117010367546572854) (lf 7449960491) (lf 7449960491)) (node (lf 3211591) (lf 107758045659163) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 891787498916200456) (lf 10134560903)) (node (lf 1062952877763674252) (lf 138555109695612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632852) (lf 9372080988917983051816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 139654620758112) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 86866250981406) (lf 882786896731209748) (lf 3422724115)) (node (lf 31339772698647) (lf 7896026204447548293148) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321749) (lf 6715425586424339398702) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 1130494775464869902) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606860) (lf 819750800632234030) (lf 108857557303352) (lf 10478164998020038606860)) (node (lf 12953559221) (lf 6715398556030482104350) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 864790090944610356) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 1062939682415673380) (lf 3440927) (lf 3440927))) (node (node (lf 100616656707719) (lf 105559559266368) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027664485213765386246) (lf 7084324435803647606824) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16980484325) (lf 954868679756578880) (lf 16980484325) (lf 16980484325)) (node (lf 3473749) (lf 1044943975603830854) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 17181925464) (lf 1138823)) (node (lf 57727112241161) (lf 138546787188803) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 6715425583125804515368) (lf 7181279307) (lf 7181279307)) (node (lf 16040943791) (lf 9372081002112122585152) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 878300893853155356) (lf 8707610877302113878028) (lf 5033271307)) (node (lf 1071961176664227982) (lf 6420223628153316507676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 9371756731943835041836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775538359) (lf 1130511267736879112) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12147925125) (lf 774711505823563816) (lf 140747555405846) (lf 12147925125)) (node (lf 1107989974220062870) (lf 85768350040092) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523603999) (lf 7896071250339426730030) (lf 8523603999) (lf 8523603999)) (node (lf 17249067257) (lf 747682760227078164) (lf 17249067257) (lf 17249067257))) (node (node (lf 1581213) (lf 1135002771931029550) (lf 1062957271447437380) (lf 1581213)) (node (lf 8523341855) (lf 7084369466302363254814) (lf 8523341855) (lf 8523341855)) (node (lf 7986798631) (lf 136351522226228) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 1071947981182058534) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 140754334679156) (lf 4630618117)) (node (lf 127554691580068) (lf 139648916504652) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663175) (lf 864783493874843688) (lf 1663175) (lf 1663175)) (node (lf 1990771) (lf 1135023662652096588) (lf 1990771) (lf 1990771))) (node (node (lf 42334217805837) (lf 963856087936163868) (lf 9076464695083194810382) (lf 42334217805837)) (node (lf 16308936883) (lf 774704902915325980) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348809) (lf 9298023798844391161900) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372063017957968232630) (lf 140754333794312) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10671546515) (lf 1144006675268616232) (lf 1153030367264423972) (lf 10671546515)) (node (lf 94905178124558540946620442) (lf 1144050655263965212) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843843) (lf 1135002771931103278) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 140754333892628) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608610) (lf 1135006073083625524) (lf 9003056051943247773766) (lf 88255274414894044227608610)) (node (lf 17248559293) (lf 954849988058873886) (lf 17248559293) (lf 17248559293)) (node (lf 13282128667113555558440) (lf 1144014369366540342) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375425) (lf 130852286480440) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3342711) (lf 7305658325498614562824) (lf 1105927)) (node (lf 3020251173) (lf 1135024766928781398) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 7896161319033439420456) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320661) (lf 1135023662652194900) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 1044913185855569934) (lf 96217938911367)) (node (lf 134702322573477) (lf 9297942725255005323292) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 9298113870836938735660) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 1062934733606715404) (lf 2072827) (lf 2072827))) (node (node (lf 1237129) (lf 963877534184423468) (lf 1153030367398641702) (lf 1237129)) (node (lf 9224227824150015983770) (lf 6641602572536254922782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8929278100447367282850) (lf 9372080992216517935150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227927) (lf 747687708499165220) (lf 3227927) (lf 3227927))) (node (node (lf 8412490009117514285188) (lf 1135007172595253302) (lf 9076897092324469669996) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 1117010365935960094) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040943819) (lf 1135007169977778230) (lf 16040943819) (lf 16040943819)) (node (lf 3457353) (lf 1044942876092203076) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 1071931485487562760) (lf 11208351879)) (node (lf 3154468879) (lf 1144052852273938499) (lf 3154468879) (lf 3154468879)) (node (lf 134705007206597) (lf 783720898263105580) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 16845045787) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 107212987531294) (lf 8560181044298291658772) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9371765730346996776988) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 7822230230848925761582) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 1130511268139532302) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14832345229) (lf 107214061240366) (lf 130849266401336) (lf 14832345229)) (node (lf 12685058221) (lf 7822203200455068467230) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 98961147363380) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 1130537657895387172) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 136352327295040) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 7895981175048344272936) (lf 14430036103) (lf 14430036103)) (node (lf 1135037413930598572) (lf 1135012667535753280) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424599) (lf 1071965573368102982) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 140750776918086) (lf 286725)) (node (lf 8486322021408760414342) (lf 1144019869408149568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 6641611585233067819048) (lf 57730333745223) (lf 57730333745223)) (node (lf 17114718443) (lf 9298113881832055013440) (lf 17114718443) (lf 17114718443))) (node (node (lf 7305658333200028598407) (lf 756690503801831452) (lf 1153052355618258952) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 6715326497336932417564) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098999269653364884) (lf 9297942734051098345516) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 698139315229851656) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 86867861594142) (lf 8707601875600417259542) (lf 46732801122309)) (node (lf 93696104730989123407757334) (lf 864776896805077020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 7084369475098456277038) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 1044920335231418382) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960965571011592206) (lf 954870335063883822) (lf 140753058463800) (lf 10551960965571011592206)) (node (lf 16980091037) (lf 9371729702649489375262) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 1135006070465953844) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 91269867438118) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3309923) (lf 1130537662458789992) (lf 1335435)) (node (lf 57728185999397) (lf 116553870311491) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1116991674909098024) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960233) (lf 1135023662652096584) (lf 16040960233) (lf 16040960233))) (node (node (lf 11476770955) (lf 864776894858919964) (lf 8707745985290935238668) (lf 11476770955)) (node (lf 385065) (lf 7822176177757792567324) (lf 385065) (lf 385065)) (node (lf 118211661586583) (lf 7896026213243641315372) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775440055) (lf 1044920334828765192) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117110136348821) (lf 864783498371137576) (lf 8707610890496253411364) (lf 117110136348821)) (node (lf 35737953542185) (lf 1117009266290098204) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826975) (lf 95662612480046) (lf 1826975) (lf 1826975)) (node (lf 17249050817) (lf 1130511268542185492) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 864790088797028387) (lf 1153049061109858372) (lf 417827)) (node (lf 12819292335) (lf 9297978755151535980574) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 9372080995515052818484) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 140748629434406) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3260783) (lf 639585917635510280) (lf 9463472261)) (node (lf 1400875) (lf 116554675683395) (lf 1400875) (lf 1400875)) (node (lf 1826959) (lf 963862685005971496) (lf 1826959) (lf 1826959)) (node (lf 16577880275) (lf 16643784780) (lf 16577880275) (lf 16577880275))) (node (node (lf 94567463469188) (lf 136349911113756) (lf 9076545759876487626766) (lf 94567463469188)) (node (lf 31339638579221) (lf 9297933718055750565916) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549291054346960968) (lf 136350985158700) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 136905775554793) (lf 738675560435449868) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429708439) (lf 819749693805658147) (lf 1044926379994841126) (lf 14429708439)) (node (lf 2056381) (lf 6715371534432717832222) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 9298113871936450363438) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 1130511268676403222) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 100066497495094) (lf 1153055658313941062) (lf 95119098552453)) (node (lf 680003) (lf 954849988058906654) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 1135007169977614390) (lf 16712016101) (lf 16712016101)) (node (lf 3547567) (lf 17181139000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 74772696727560) (lf 1543626759)) (node (lf 7315234829) (lf 138549404860512) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158293) (lf 9298122875837170237480) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 136353803927638) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1006739465) (lf 810737553727979550) (lf 1153052356020912142) (lf 1006739465)) (node (lf 1098981675319574692) (lf 810733701276532764) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728715) (lf 9371909854331165917228) (lf 1728715) (lf 1728715)) (node (lf 68727329366109) (lf 140754333827084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286299) (lf 136350985904172) (lf 1153049059096592422) (lf 1286299)) (node (lf 8389140541) (lf 7822194193255813709854) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 819754094670823476) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 1130511269615927332) (lf 3391773) (lf 3391773))) (node (node (lf 88858040197222780681601030) (lf 105558217064483) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125358554259650) (lf 1144001175227203614) (lf 125358554259650) (lf 125358554259650)) (node (lf 68726792429645) (lf 105558217130048) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391821) (lf 1130534361507938372) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 129752774836312) (lf 548883)) (node (lf 31338833174565) (lf 116561319460936) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 783718699239850024) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958119) (lf 9298122889031309770816) (lf 1958119) (lf 1958119))) (node (node (lf 9740205152082650513412) (lf 878296495806578716) (lf 6051198665889813790732) (lf 9740205152082650513412)) (node (lf 105015105872015) (lf 7822131141761518780444) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 810742495758942252) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 738675560167014408) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14295408787) (lf 136352529367070) (lf 8560172038198548529174) (lf 14295408787)) (node (lf 105015642742935) (lf 85767007830044) (lf 105015642742935) (lf 105015642742935)) (node (lf 138553297895580) (lf 819750796135940142) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099734106302) (lf 1071941932995690510) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819095703) (lf 95668451147822) (lf 140753863868472) (lf 12819095703)) (node (lf 4362592287) (lf 810734799445983262) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 1144013269854945332) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 891803996086911014) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 1071986464089030764) (lf 7158066364012550996100)) (node (lf 7046766601) (lf 10939531340) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 7896026211044618059816) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958121) (lf 138546787385416) (lf 1958121) (lf 1958121))) (node (node (lf 7453250302387237781643) (lf 85767007789084) (lf 1153030365653811212) (lf 7453250302387237781643)) (node (lf 532521) (lf 9297915703657241051164) (lf 532521) (lf 532521)) (node (lf 999917328870719638) (lf 9371765739143089799212) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805995245751) (lf 1071941932593037320) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327059) (lf 107213658587176) (lf 140748494667812) (lf 30238650327059)) (node (lf 1405158271937331240) (lf 1117010365801742364) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1585320401457348696) (lf 136351119376430) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 137998642118676) (lf 3187075) (lf 3187075))) (node (node (lf 1466531) (lf 107214463926324) (lf 1153055658179723332) (lf 1466531)) (node (lf 17114325167) (lf 7822284265248361283614) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 7896071254737473241142) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 108862053597240) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 6124994647185017716744) (lf 10000375941)) (node (lf 11745468587) (lf 1144030864524427348) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 1144006672785145896) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 139654620758092) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1062927584633225230) (lf 1171471)) (node (lf 64325255864357) (lf 7084333436405832597532) (lf 64325255864357) (lf 64325255864357)) (node (lf 778315) (lf 963864884029259820) (lf 778315) (lf 778315)) (node (lf 140754200477940) (lf 1130511268005314572) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 100615985488019) (lf 878307491996762156) (lf 882796792335859750) (lf 100615985488019)) (node (lf 2056383) (lf 7822176178857304195102) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 9298122879135705120814) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1062934734277804054) (lf 3293449) (lf 3293449))) (node (node (lf 125905424130181) (lf 100066497658934) (lf 1108015258624950360) (lf 125905424130181)) (node (lf 1728707) (lf 1134993975838081054) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 9298113876334496874550) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 891820488761327684) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 882780299661443080) (lf 4764917767)) (node (lf 846771849111306380) (lf 139646433230915) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135043605) (lf 1144006672785342504) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 1144050659156279382) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 149534520999944) (lf 864780749256523806) (lf 1107966880112902164) (lf 149534520999944)) (node (lf 1098981675319459988) (lf 7084369465202851627036) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1663131) (lf 1135043457082949676) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 738675560569667598) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1286173) (lf 1144021519279570988) (lf 1044942872669356088) (lf 1286173)) (node (lf 4094009373) (lf 9297933719155262193694) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 864790089602433076) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 137999715860516) (lf 3522845) (lf 3522845))) (node (node (lf 100617059377319) (lf 963875879145439267) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026937276495052932) (lf 6420241649148895789096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484331) (lf 136352327336000) (lf 16980484331) (lf 16980484331)) (node (lf 3375445) (lf 140750642700356) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 138005219033176) (lf 1204357)) (node (lf 7046766631) (lf 13087014984) (lf 7046766631) (lf 7046766631)) (node (lf 12101460469257547055112) (lf 1116988376374165544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1958063) (lf 1144019866924875840) (lf 1958063) (lf 1958063))) (node (node (lf 1138699) (lf 878297595318222876) (lf 8707601870102859120652) (lf 1138699)) (node (lf 1071961176664260774) (lf 9297870667660967264284) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 810742497369554988) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 85221278416904) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10537312389) (lf 1144003926154002462) (lf 8560181045397803286550) (lf 10537312389)) (node (lf 1107989974220161190) (lf 1144000075715379228) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 864786790799114286) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002361) (lf 1130485979774369812) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1302685) (lf 136351120121902) (lf 8781541999571487998020) (lf 1302685)) (node (lf 8523341879) (lf 1116991674238009374) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 1117010367412355124) (lf 7449927751) (lf 7449927751)) (node (lf 3309867) (lf 1130531060959739942) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 1130537662861443182) (lf 4630585349)) (node (lf 128104447402121) (lf 16644595788) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285601153036) (lf 9371765736944066543656) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2105581) (lf 1144052852273938504) (lf 2105581) (lf 2105581))) (node (node (lf 3020136461) (lf 954848888547205148) (lf 140746884317196) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 6715389547731715719196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 7896071249239915102252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805189939383) (lf 1107970729612066824) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256632915856606773254) (lf 92365419733032) (lf 1153029267752779812) (lf 10256632915856606773254)) (node (lf 516147) (lf 1134992876326617116) (lf 516147) (lf 516147)) (node (lf 843877) (lf 963865983540887598) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1071941933398343700) (lf 3285391) (lf 3285391))) (node (node (lf 55528894341157) (lf 107214464090164) (lf 140750776631366) (lf 55528894341157)) (node (lf 4362592313) (lf 9298023791147809767454) (lf 4362592313) (lf 4362592313)) (node (lf 1621353597059760200) (lf 9371810780636921724982) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506491) (lf 127553751547960) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 1153011673687425032) (lf 13221666949)) (node (lf 15772016811) (lf 117660831187030) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 136350716756008) (lf 5839167571) (lf 5839167571)) (node (lf 68727329169461) (lf 9298122900026426048596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911371) (lf 756694358199435294) (lf 9076680867865308987406) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 1144008871808434220) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 137998105247756) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551422750854) (lf 107213927055404) (lf 891803991590617126) (lf 7896026205551422750854)) (node (lf 1400987) (lf 9297915704756752678942) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1144009971320225838) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1107970730551590934) (lf 3277077) (lf 3277077))) (node (node (lf 125906229436549) (lf 136351656992822) (lf 140753863868504) (lf 125906229436549)) (node (lf 55531042086981) (lf 9298113863140357341214) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181262891) (lf 9298122883533751631926) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 107762542116932) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 8560181037701221892104) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 139654621061246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726246480931749908) (lf 6641611587432091074604) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 1144052852273938528) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10134659219) (lf 107212987498526) (lf 8560172037099036901396) (lf 10134659219)) (node (lf 65424767508519) (lf 819740900531290140) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 7084360467899201519662) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 85221681070094) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663780156267462668) (lf 864786790262095907) (lf 1044943972181000248) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 7084333437505344225310) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 1116998272784269364) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 1130533259848810532) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 107215269396544) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736542807803314182) (lf 774711499716657192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676909) (lf 963875879145537600) (lf 15906676909) (lf 15906676909)) (node (lf 3539285) (lf 1130531063107223622) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1062977065811017832) (lf 1204359)) (node (lf 3825541157) (lf 138551552344136) (lf 3825541157) (lf 3825541157)) (node (lf 5167996939) (lf 7084360464600666636328) (lf 5167996939) (lf 5167996939)) (node (lf 17114718439) (lf 16643620936) (lf 17114718439) (lf 17114718439))) (node (node (lf 2885804043) (lf 819744752848519196) (lf 76971719983116) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 6641584557038233780252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 7084369473998944649260) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672231) (lf 891797947497889800) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14295408773) (lf 878296496611885096) (lf 9076843001849941131286) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 136349911449628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 864786792409727022) (lf 1827031) (lf 1827031)) (node (lf 141304358969537) (lf 1130494775867523092) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12886196380) (lf 1135014320159031342) (lf 1071964470836396100) (lf 12886196380)) (node (lf 12953575607) (lf 819741998700740638) (lf 12953575607) (lf 12953575607)) (node (lf 6912794663) (lf 1135006070466150452) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 1130534359494672422) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 140753998143606) (lf 2483200005)) (node (lf 1044928033423917192) (lf 139646433067075) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663119) (lf 1116998271978962984) (lf 1663119) (lf 1663119)) (node (lf 7986913395) (lf 1144030862041055308) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049483) (lf 963877533110681628) (lf 7305586271203111387150) (lf 95118293049483)) (node (lf 12282388627) (lf 7822194192156302082076) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 9371810775139363586092) (lf 53332287332425) (lf 53332287332425)) (node (lf 9150697582724241866934) (lf 698136016963354636) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 783720904101576748) (lf 1044925280483475492) (lf 12282159251)) (node (lf 1564861) (lf 9372080982320913285148) (lf 1564861) (lf 1564861)) (node (lf 876611) (lf 1144009971320061998) (lf 876611) (lf 876611)) (node (lf 3391749) (lf 1130493676490096662) (lf 3391749) (lf 3391749))) (node (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 1153049061244076102) (lf 88255274378863047984037892)) (node (lf 140750441922748) (lf 86867861635102) (lf 140750441922748) (lf 140750441922748)) (node (lf 1621353597059530792) (lf 954863182198439990) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3408193) (lf 138004682096696) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 747672310840082440) (lf 1006706695)) (node (lf 7315234859) (lf 1144031961552699459) (lf 7315234859) (lf 7315234859)) (node (lf 16309215443) (lf 9298113868637915480104) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 1144030862041153620) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671480967) (lf 878296495940796446) (lf 1107963581578280974) (lf 10671480967)) (node (lf 134702322573461) (lf 9371729701549977747484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827027) (lf 9371900847131911159852) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1130533258238197772) (lf 2089211) (lf 2089211))) (node (node (lf 1220745) (lf 94568939520044) (lf 1044926379995103270) (lf 1220745)) (node (lf 1548349) (lf 6715389548831227346974) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 7084369478396991160372) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 1130494776941264932) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 1135007169977540662) (lf 1153055660864077932) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9298122870339612098590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234301610) (lf 1144014369366736950) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 1130531062973005892) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 734173611149213724) (lf 140746615881736) (lf 13355835527)) (node (lf 7449468971) (lf 6198817663272125448220) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 7822203208151649861676) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618382004) (lf 698134917183275016) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1220629) (lf 954852741804097566) (lf 1153030366190682132) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 864776895194464284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369941) (lf 810743596881182766) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 891797947900542990) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572181645) (lf 95668450983982) (lf 134148203937848) (lf 121506572181645)) (node (lf 12685058205) (lf 7895990176750040891422) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 954862082686779444) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 1130538757407031332) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427527) (lf 136352529645632) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 774711501327269928) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 1144019866924712000) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 1130534361642156102) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 140754334302278) (lf 155655)) (node (lf 8486322024707295297670) (lf 1144019866924638272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 6715398561528040243240) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958123) (lf 9371900858127027437632) (lf 1958123) (lf 1958123))) (node (node (lf 1122313) (lf 878294296783290396) (lf 1153055654153191432) (lf 1122313)) (node (lf 61026049777679) (lf 7084261378811794538524) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098995421161226388) (lf 9371729710346070769708) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975260759) (lf 1130484879457419272) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10182981059645083369476) (lf 107212987695134) (lf 7305658333195195957270) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 1116998271173656604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353237) (lf 819750794525327406) (lf 16980353237) (lf 16980353237)) (node (lf 115457101795695841518534718) (lf 1130531059349127182) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10551960982613777399830) (lf 963865983540813870) (lf 1108015258624950328) (lf 10551960982613777399830)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 1144013269854912564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 137999849816102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3342691) (lf 1108013062084804712) (lf 1597579)) (node (lf 57727112224777) (lf 116561319460940) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 9371756729744811786280) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936173) (lf 1144030862041055304) (lf 17248936173) (lf 17248936173))) (node (node (lf 13624254603) (lf 878307490923020316) (lf 1153029266142167052) (lf 13624254603)) (node (lf 532527) (lf 7895963154052764991516) (lf 532527) (lf 532527)) (node (lf 135804653068487) (lf 819749696624312364) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775308983) (lf 1130531058946473992) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 117110136283269) (lf 92363808899107) (lf 1153012775078117412) (lf 117110136283269)) (node (lf 11511056563710617616424) (lf 9298113862040845713436) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17114587295) (lf 954858784151896110) (lf 17114587295) (lf 17114587295)) (node (lf 17249018049) (lf 891797948303196180) (lf 17249018049) (lf 17249018049))) (node (node (lf 1351843) (lf 864790095440904244) (lf 9076861041537218084932) (lf 1351843)) (node (lf 12819292319) (lf 9371765731446508404766) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 864791188845625398) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 140754334040102) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 639585919782993928) (lf 10000343173)) (node (lf 3154485291) (lf 116561319559252) (lf 3154485291) (lf 3154485291)) (node (lf 1958031) (lf 92365419773992) (lf 1958031) (lf 1958031)) (node (lf 16577880243) (lf 138546787385420) (lf 16577880243) (lf 16577880243))) (node (node (lf 94568470126730) (lf 136349911375900) (lf 1153012773601722382) (lf 94568470126730)) (node (lf 64325255864371) (lf 9371720694350722990108) (lf 64325255864371) (lf 64325255864371)) (node (lf 778333) (lf 1135001672419442732) (lf 778333) (lf 778333)) (node (lf 141303956300009) (lf 747682759690207244) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 1107976775717552166) (lf 12282159239)) (node (lf 1564851) (lf 7084306415907579953182) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 9371900848231422787630) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 1130512368188047382) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 954863187500105782) (lf 1062977062656868440) (lf 125905692598437)) (node (lf 1614019) (lf 963857187447865374) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 1144014369366573110) (lf 15638241449) (lf 15638241449)) (node (lf 3178821) (lf 17180876856) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 1044909887320424456) (lf 2617368583)) (node (lf 59926403915789) (lf 138546787385411) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 9371909852132142661672) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 1135024762163822678) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 122893) (lf 810734798842003486) (lf 9076473705580984451092) (lf 122893)) (node (lf 1098981675319574676) (lf 1116991674103791644) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056403) (lf 136350985355308) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 698139315632504846) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1302683) (lf 1135001675037114412) (lf 9076861025044543668262) (lf 1302683)) (node (lf 4094074925) (lf 7895981169550786134046) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 1116992775226048564) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 891802896575283236) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952419553314) (lf 105564055633984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 116561454579844) (lf 1135043456143425566) (lf 116561454579844) (lf 116561454579844)) (node (lf 68726792429613) (lf 954868679756546112) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440973) (lf 1130537660042870852) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 138004547862616) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 117653516124227) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7822203205952626606120) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 9371909865326282195008) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342520455) (lf 783712100156727324) (lf 8707529812508821061644) (lf 11342520455)) (node (lf 131404458746023) (lf 7895918118056491204636) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254355) (lf 810742496027377708) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975031351) (lf 1130493675550572552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626131) (lf 1134996726899245086) (lf 9076680872263355498518) (lf 99516339626131)) (node (lf 135802505322663) (lf 85768350007324) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 1116992774823395374) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 1130534357884059662) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579351) (lf 95663954616366) (lf 891820484265033796) (lf 14966579351)) (node (lf 8523358271) (lf 7822230222052832739358) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 954862083492184116) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 1130512369261789222) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3260777) (lf 1130534364192292972) (lf 1089541)) (node (lf 57728185999369) (lf 6443073603) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601153092) (lf 819747497601056808) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2105583) (lf 139646433230920) (lf 2105583) (lf 2105583))) (node (node (lf 1155085) (lf 107212853313564) (lf 1044912086343942156) (lf 1155085)) (node (lf 1369129474180087848) (lf 9371702679952213475356) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1108007568553951382) (lf 864785691287486508) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323415) (lf 1130534357481406472) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830836371475) (lf 954870334661230632) (lf 7305793448880598712356) (lf 47830836371475)) (node (lf 516157) (lf 9298122869240100470812) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 1135002771931070510) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195139) (lf 1044920335634071572) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 963877534721294388) (lf 1044943972181147718) (lf 1351717)) (node (lf 17114325151) (lf 7896071241543333707806) (lf 17114325151) (lf 17114325151)) (node (lf 16577781927) (lf 864791190456238134) (lf 16577781927) (lf 16577781927)) (node (lf 3326265) (lf 138001997414456) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 7305586267904576503816) (lf 11074117765)) (node (lf 11611234443) (lf 1144030862041055299) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 954855485617045544) (lf 16040648847) (lf 16040648847)) (node (lf 68727329415253) (lf 1144052852273938508) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080497675) (lf 1144003926019784732) (lf 1107963581578018830) (lf 2080497675)) (node (lf 64325255864341) (lf 783712101901647900) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 94564443062316) (lf 680011) (lf 680011)) (node (lf 136905708437736) (lf 891797947766325260) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 118209782145171) (lf 94562832187427) (lf 8560172046994641551398) (lf 118209782145171)) (node (lf 1466539) (lf 7895963155152276619294) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 9371909855430677545006) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 1130533258909286422) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 100062001127478) (lf 140753326932056) (lf 99517413499013)) (node (lf 1613893) (lf 1144001175227039774) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 9371900852629469298742) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 891820486613844036) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 8560172030501967134728) (lf 4765048839)) (node (lf 1062952877763674276) (lf 139651063988320) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632900) (lf 1135043456814514216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641074869) (lf 9372081014206750490710) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1204243) (lf 864777994370547742) (lf 140747420925972) (lf 1204243)) (node (lf 1499191) (lf 819740899189112860) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 1144050656337707052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 1130493675953225742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164980977407000588) (lf 810743593928343587) (lf 1107993268392067128) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 9371720695450234617886) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 7822284277342989189172) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 1044925283906158628) (lf 3359007) (lf 3359007))) (node (node (lf 96218610196615) (lf 963875879145463872) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 6641602578033813061672) (lf 1630279) (lf 1630279)) (node (lf 15906726061) (lf 1135012667535720512) (lf 15906726061) (lf 15906726061)) (node (lf 3391829) (lf 140754334285892) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 17181139032) (lf 1335429)) (node (lf 31338833174537) (lf 16643588163) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098123517960) (lf 9297942731852075089960) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 17114718443) (lf 1135043458425126976) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739467) (lf 810733698323603484) (lf 1153011673955860492) (lf 1006739467)) (node (lf 1071952929991475342) (lf 9371657643955939688476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426781003799) (lf 1116991675177533484) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 137997836550152) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12147990677) (lf 1144001175226966046) (lf 1153030366324899862) (lf 12147990677)) (node (lf 1107989974220161174) (lf 954848888547278876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523604055) (lf 864786791067549742) (lf 8523604055) (lf 8523604055)) (node (lf 17249067261) (lf 738675560972320788) (lf 17249067261) (lf 17249067261))) (node (node (lf 12953313437) (lf 1135002771930857507) (lf 1153030369411907652) (lf 12953313437)) (node (lf 4228243487) (lf 9297969747952281223198) (lf 4228243487) (lf 4228243487)) (node (lf 7449927719) (lf 9298122882434240004148) (lf 7449927719) (lf 7449927719)) (node (lf 3326251) (lf 1062940781927301158) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1130538762373087342) (lf 1409392645)) (node (lf 128104447385737) (lf 138546787221571) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 864783492264230952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105577) (lf 116554675683404) (lf 2105577) (lf 2105577))) (node (node (lf 5167620109) (lf 954870333855924252) (lf 9076861010750892507148) (lf 5167620109)) (node (lf 12282405043) (lf 7084324429206577840156) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348821) (lf 864785692898099244) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372063017957968363734) (lf 1130538755527983112) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10256777044238822162438) (lf 107213658783784) (lf 891802892078989348) (lf 10256777044238822162438)) (node (lf 516123) (lf 1144000075715575836) (lf 516123) (lf 516123)) (node (lf 876645) (lf 95663954690094) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 1130537656821645332) (lf 3293443) (lf 3293443))) (node (node (lf 55528894275589) (lf 136351522775092) (lf 8707908146763358076998) (lf 55528894275589)) (node (lf 1441187619047702584) (lf 9371810767442782191646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621353597059760168) (lf 963870381587365942) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522875) (lf 138004279394360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 747672308692598792) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 136353803845699) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 1134999473396219944) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 9371909876321398472788) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671480971) (lf 878294296917508126) (lf 1153029266276384782) (lf 10671480971)) (node (lf 93091568025196665124454420) (lf 783712103512260636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810635) (lf 954857685445673004) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 1044920335097200652) (lf 1024123) (lf 1024123))) (node (node (lf 1237141) (lf 954857689941966892) (lf 8560181054193896308774) (lf 1237141)) (node (lf 2056363) (lf 9371702681051725103134) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 1135043457217167406) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1130538756467507222) (lf 3293461) (lf 3293461))) (node (node (lf 6641602578041397330052) (lf 136351656206390) (lf 9076861061328427384936) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 9371900839435329765406) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040960235) (lf 9371909859828724056118) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 107760394633284) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 1153030365385375752) (lf 13355786375)) (node (lf 1062952877763625100) (lf 139654620758083) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319301) (lf 6715398563727063498796) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1144052860461236348) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161191059) (lf 89620801486878) (lf 1153029266679037972) (lf 14161191059)) (node (lf 65424767508503) (lf 1116992773615435804) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389402717) (lf 810743595270570030) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 137998239203342) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537312397) (lf 864786796906020910) (lf 140750776483896) (lf 10537312397)) (node (lf 12953559197) (lf 783713201413275678) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 9298023803242437673012) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 1071946881670430756) (lf 3522847) (lf 3522847))) (node (node (lf 127004935774343) (lf 136352327270435) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 774711499985092648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484269) (lf 105559559340096) (lf 16980484269) (lf 16980484269)) (node (lf 3359063) (lf 1062958374113345606) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1130533264412213352) (lf 1335431)) (node (lf 2751766537) (lf 139646433034307) (lf 2751766537) (lf 2751766537)) (node (lf 12175328511995280900106) (lf 810740296735686696) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 140203773452463) (lf 139646433067080) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033287691) (lf 819740898585133084) (lf 1062926485121597452) (lf 5033287691)) (node (lf 3154485289) (lf 6715371533333206204444) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215151126) (lf 819749695013699628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 1130512367248523272) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14295670933) (lf 783718705078321192) (lf 9076861016248450646038) (lf 14295670933)) (node (lf 35737953558581) (lf 1134992876326453276) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 1116998272381616174) (lf 17114587351) (lf 17114587351)) (node (lf 17249067201) (lf 85222083723284) (lf 17249067201) (lf 17249067201))) (node (node (lf 303139) (lf 1144009973803499566) (lf 140750642413636) (lf 303139)) (node (lf 12953575599) (lf 7822239229252087496734) (lf 12953575599) (lf 12953575599)) (node (lf 16040927463) (lf 1144013269855109172) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 1130537658029604902) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 140754334695542) (lf 4630683653)) (node (lf 1044928033423917192) (lf 139651063988300) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1827015) (lf 9298023796645367906344) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 117654187327564) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049477) (lf 89620667432988) (lf 675618015336906766) (lf 95118293049477)) (node (lf 16308953267) (lf 7895981168451274506268) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438565960) (lf 94563100852268) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9372063017957162926262) (lf 698139315498287116) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429642899) (lf 878297596391964716) (lf 140748494929956) (lf 14429642899)) (node (lf 1548467) (lf 6346436652957855711262) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 7896161322331974303790) (lf 942147) (lf 942147)) (node (lf 3416479) (lf 1130494776001740822) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 864791188308672547) (lf 9076861042636729712710) (lf 88255274414891845003001860)) (node (lf 565315) (lf 136350045634590) (lf 565315) (lf 565315)) (node (lf 1621353596925313064) (lf 963870381587398710) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3440961) (lf 138005084799032) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 8560036922513145774088) (lf 1543577607)) (node (lf 59926403964965) (lf 1144031966183538774) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134419) (lf 9371900844932887904296) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 1135043459767304276) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 783713199668355102) (lf 140747018534926) (lf 11745222791)) (node (lf 134702859460773) (lf 6715425576528734748700) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 963864884700430380) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1071941932861472780) (lf 2056435) (lf 2056435))) (node (node (lf 10067542152) (lf 94564442988588) (lf 1071947978161979430) (lf 10067542152)) (node (lf 4362575925) (lf 7084324430306089467934) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 819754093060210740) (lf 7315726437) (lf 7315726437)) (node (lf 3293463) (lf 90170355810340) (lf 3293463) (lf 3293463))) (node (node (lf 8412526040113556504708) (lf 1144014371850010678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9371909846634584522782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1135043457754038326) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 1062957274601717828) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 711654507528044572) (lf 1153049057083326472) (lf 11208417415)) (node (lf 3154436111) (lf 6346391615862070296604) (lf 3154436111) (lf 3154436111)) (node (lf 134704470204565) (lf 7895990184446622285868) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150688575524852891828) (lf 1130480481410842632) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 140747421188116) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 864776895462899740) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820701) (lf 1116991675311751214) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 1130512367651176462) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 107214061273134) (lf 135247849783352) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 783713203023888414) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 963869282075738164) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 140748495478820) (lf 3260709) (lf 3260709))) (node (node (lf 6715398561535624495238) (lf 1135012667535654947) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 1116987276862521384) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324271) (lf 7896161332227578953792) (lf 69826438324271) (lf 69826438324271)) (node (lf 3211609) (lf 1130537660177088582) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p39823 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1441f452d1a65e4cb43ffc1a125a11f263e4846910c21ffc26253598b9a17aa9abc17701854d560788136a6a7153c2a8802ca65b4cb43eb53518b320fd29a7c05f01194d3625184eea697147427753498b2a180a9a3c59507e94d160bb804d01854d0e03183f4a6831a5c2ad430f80c64cba185c30b061e0d6a99fc861103e1502102c1a90409214642f8850a67b068403092d18b364b4299dc3bf006a0f7a99cc63f0de619e299bc7650ee14cd612a835a905b20b43e45333806a4c82998c1a10b3a07aa997c3c10b3212441fb483390661e3a259c4b301194cb6407878ca6574c942dd53298b764c9e1fa9325a55620a2991c28103d14c861df856d08ce0f7a259c74f0f721f641fa43f387820fca1f5c3c907d512c625884dd09654c7e02a815ea63b115c257531b8c7e16042ad531988d20f7a8fcc3c723f14c5e01a808ca62b01340bb92d690671ee441985b6a6274bf40318831262302343a6c80f0e990c6e2d6807707f90c6618c834706354c3e02292eaa547067c951530d8cf20aec33e52c38342085c0f492c301194c2e0d080f105e607ac09b878b0ebb211c3ae42ed8392049c174c2ed067e0ba2984c1630db2144c1cd870323d6061a91ac08324694c1e0a28521095d4c1608c850909094c0e29186110e15490e1d69242a6030d941af836119314bfe26c84d307521c3a341c6a10e7119f634185450cf94bf62c785baa5f716140ef447988f213ba97cc63f0cf54bde31f85810cf5081e1d383ab040d4bd61d28312a5e71ee441947d190be1f441fa41bd833e00e413381bca5e318fc96d52ef824a0b9a976c0a301c54bae05180c4a5d31b7436d87288d7f18fc33f46bb8d76153435f52e783524b962d78206a5c70e7c92352e190f61ede19d87c50f6d4b7e18092dd90ee1e9e42e87a6a5b7169c38486b8849f09bc13b824f01854b6635c86b7062212b296bc0a301854b560b581650185116622c864aa5a706ac127802ca5a30bd40f552cf803e156a966c59d07eb0f041fa52cb878201bc1fb52c98efe213e423884ea58f0adc1ad52c5835216ac2ad52c38f861d22960c07125351dee3bd882d90c21d2a3cdc82d10aa1e6a95fc5b9257b07a495dc7c310514ae642f8798a56f1f4442f8748a56b3efc1658f36a56711bc43487f190ba1fc21f5c04b07d54ac62ad86df0c8a13ba432c8650e7f1cfc409852ca55f13dc37443dd877e0f72956c3c107e14aae42f87d0a5530bd461552a7833e06f2375c6d70dd51ba636b86e8a54b1b7c32084eea5470b2c2b2803d037d4a862b1840b0b754a7e0d0806b05e607a494ec32b0f0a217c3d4529b849a02a407152998cea1be294bc1450a42064a065c527075e1c42063c0c70026032a94ac6dd0a3e1acc38752938ce2197c2ad44c986de17a43774439902e20643e044338866132421c52918db6141c33386fca51f0e8c388449f893e4a363a08772a5170584296846b02e11bee36d86f90df618fc2bd855a8e6301541f3472f801e1cc43975289814e0312943c6dd0d2e1c3c26e864aa50b14bc382928390e22042940c3ad0e2549fe2bb83e4a4fb162c2de47578aca06f239cc3a90e1911ee39c875688ef11dc23d84eea4f702a414480e2a4bf0024000925ea4f30afc1ad52778cde1b3a93ac3c90b460ff2939c2b7062920063c187aa8e6b1cd440084c2a4e3478c58e80b915851c4e36e87128f5b211c3d643ed878e0fb2937c3c7034e015c016526d8afa0f92935d2630b751d4e00380010ea520fe42f883ea4d30dcc0ce5267887610fc932c4a509dd3c367878f0d09dd498e3c1882aa4c3161402b83e88f9b203c3e64753820e1d4c261478390c21dea39dc73b0f0502b60b580aca4bf158c2dd922107bd497641787fd908e20023b7c7fd0edd495e2219256a49b49343b7525b8bfa0a623a3c76f0e8e4966408852ea4af110414c52558dba081c2d585af0e25494e2d78204a4a306a4103524f81c20a62926c8731021492e0ca8acc8223048c088802c823b043408e802ca4930384923c24d05314916918852ea4871b7429186230e2149060d485b1040d48fe38b871f1c251d5639a8755020d48f638f8df6a477211c3aa483990aa20e2914c63f0cf11d4e9148752a4731b6c37d523790c21f2291ac5b104091fde43987f6a4671d944095231a3e2204a3fec87310c51fee40c87fc8e831d043fd5225a44a2edc0cd8a96a44b0664912522f8f9a203c3c0522d86ea483a915c4c30f9248a643087fea44f1e8c42e8766a44b0654585470d8dba1c32911c5bb24431f24430882aa43f1e8c42e8868a43b093414a521b8e8621b290cc0af0bbe483a90bc5a70d71485618e9213869e0a72908c1ab035a0d6a907c24d04e548361a08294a3f71b5c8fd520ba3fa0eda3c8c7bd0ecb219c3b2472d8e5a1e44125520983860dec13647a190ce1e82903c3cb079a13ba902c455093d480e15b9201849a0dec1ad51ff82c214140b851fda3e21ef28fdc5050dd947e62c083eaa3ef1de43e1c85f0f091d163a287c2903b1cb440e8540a3eb115c24251f3839208fa8f8c86710c947be3dd91ed90e61dba8f5c8790eeb20643ba487190e621c28f4c0af04e5479e1bd826ea3cb21c443987ba8e871d0c3b551e3816a02dc66851e182c213e41b181708a67058c28a838d030d14c629984c70a61477e2ee835509dd) (ReplayFast.packedGroup 6 0x44029fbc31905e630b29fac59d02b605748c3911f275a44029f9c06b05e64ef29f8c443237d4fbe22791d8a7db164410d81e8a7d716740378281257d4fa614885ab24a121ce1488872a7cf03c409a53c7a78e4ab29bfc06d26fd4f96408852ca7c70e741de53e18a5a4f7e3cf88128a6f14dc9ea53dd856e0b8a9edc5af04054f6615f8458a7af09542ad4207840e4f3a9eac2830c054f4e2c793d18ac64ca29e7c52503254f3609e802ca797084440653c987520d6a9e3c7fd0fa94f16035935e8f931f2440453898c7e1b0c9c453c3a5564b329e0d237277f20ac2de53bd8ac607aa9ddc5610b754ee62b683dea76f14941d38192a76b09fc0f453b380964ec62bb83e8a75f0fd499285bca75b124c98553ab846a01d404951298b421b149b45123a24644a410a9120a7531674108930a8b7f0fa41f38581090916f62df85350b794e9e23f91f8a73738a40998db8a70b01dc93a53678a4e064a9b1cf671ed213ba90ac3a524290c761a7831ca6734c642b1803f105648dc1ef531b80ce09fc2c881e8a633158c2dc53138b520ff296cd32d26614b0e369863f0da101a6034928aa57f477c96652bd8ac216fa94ec57d07d14a66211802ca5174b342ce827f23bd495617786c0a3bf1f643c781e8a24708ac108912290e716ac101400fa476003a433c5cd109521862d883fc90bf13e4945447da40e11f242ec5af25b1215e03092c290ab1024989484d8b224afa423c55f2735209e2c892bc904b018494e482380de4d8a410c1a924a9206637091de902f10149c2480f878e4c6a406c06f26cd1d5e0cf875689931b5c264480b8db64a620b8c16102e1060e0b181828313058c0c446f18dae1bc20ddc19f037507060cf81c08373067c0dc41bf833e06fa0b9c16102e505d60b0817482df05840b743db877e0f6a1f0c3bf07c1061e0b18186830b058c0c241e5834207921fbc3c107ed07a60d081e883cf06840f347078db21c1a381c6d90e051c0636c87008ddb1b5c37646ef8dae1bba382c6d90e09202620593188f8b1b0c99c47778f8a1dda3b6c7c50ed91fae40c88168f7320643f547338f721cca3d7c7b90f5d1d3e3dc874e8f2f203c3cb4737901e1cda401c80f10051f5e40787d68ebf203c3af47e9909a1fa23edc84d0fb51d4642687508f4721743d1479f90ce1e7a3cac8670f29010e43380428fcb219c3f247b390e61eca3d2c8730f491e4e4238792900f211c42b441f90aa107a3cec8610f390ad643082b48e7b218439e472b90be1caa2a0c8270a81201641285408fc3208c2a047df90421502268c80d09a11f7640484d08f6b202c26847b3900a13423cfc80709a1107e3ef841e8f3b1f7420f47978fc2107a19dc7b506751e563d9833a856b1e7415a47938f3e0ad2125c79504951cf63c9824a8e671e5c12540438e7a010a007c733001d1cae395800e8e6f1cdc007534780d24d1a998c06f26610c6e1e4831a861f101c18742078352081a97dc1a725f5116636f8458837b15ac0de53038dba4c0a966c06f25994a5e0b39296a54708949514731878e1cc2947c6dd251d49b61e3926ca4ff0f1c93f527b80f649ea07dc16901f5192e36f864a84af06ac12b470b8dba1c2a387c6dd0e1d1c4636e8710840706a41014201835208020bfc16502fd077e0d381de83bb069c0ee41d9834e07620edc1a703b507fe0d481fe87cf0f1c1f345dd8dc2177237cc6db0df11bde36d86f68deb1b6c37a43fd87920ff2160c1ad058111861e6846083af069c0eb419382ce064a37ec6db0df947ee1b891fa87d30f1c1f443e5878e0f92929c07f24a54e962919376a6e716b49b9529587524a52065c6dd019549060419240a4c30f1c93053a38b224882995c34f06920c521f8c58f07824cac1f853a198c61b443938c38a72f04ec01652218816488213bc5b70a6e180a0f5c59103424e5c0f5427184e20d0413b539f854e34b298cc03f26314afe10a92bea73b15f49ad5203874a480a3b5c76b067620643da478f8f721e3a9cdc22b0b714d7e10c935ea57b08540d0927d05024af29c4c5a727114afe0d08281257d4e6628f9280a44300fc950922126314e5e95d85baa4a706a41889252a72b139425a53938a3a12ba9c8c46f271f204c3f7c8670fdd4c661df856326314dfe1e0937e88fb4a9427780f908c111e623e847887bf0efc1ef538d834207aa9afc1a10b224d7a9c5c37f06b54e2638486b6a5cb01fc0d4831125c94ce62bd9338a70f163c1fa53858ac24bf29c1c03101194e0606c802ca6ff124c1fb532383424c8a9bec0a709dd4dee2b1858b0b711cfe238873f0fdd4de62c685b8a5e74bcc3a753778c464a029a6c4a726994dd63c785410f72209a226c44d09dd4dce1e4808109520ff240fc6030a822104430881ea61701ac985537190ae211c42252858a264a12005c59300154dbe2e68602906f218441b529d842e0bd494e87fe90872154421485384ca15a421693589097180c3d8c78f0f72212a3b0c8730f620cea005c5cd0d2a214c42d88610f72207c3b08541001604da9b6c0f126d711a401f8106a6d318fc35b536389260f0410b859d26c64d9e1799330a46b06a491a448b8d4e0c62243c48709aa122a968c06f25a14d9635384b0a6c74cb41fb536189ca137c25552b9869e0a4a3c2d2b90f094d7e17981eaa6bb1394255535b878e)) (q (ReplayFast.packedGroup 6 0x3eaa49c3792471524603d81fea91f4dcc4308314a91b0e6c28d8704a917147c9475489884602b2a21c0fd2885496e066925a83b315fc0ec54878d421c3a90fd21f05a552162c1857f0df9520e1f78450a90317a428086f0a8ff0e1491c547d8a021322a1ac655286951ee38d86130d0551e607e8470a8ef19a437c547583f24bd2a39c5f50bde156aa38c64d23f551be1c78702a8db0dac32a86eca8d7070c15c82e2a8cf188ca335469849a519e1d6829890e721cc18c546583860b8aa31c1c30471518615b82e6a3fb47f4376545f8d0a04ac18c545d83e60c4a96ed2dd0e05516e08f8484a86b0daca1a86eca8b31e9c3b954578b020fa2a2ac5ab0401514e4388704a8a3116c07d47f58eda1fd2a27d1f10dd951361b885050bbe1bbaa25c11705cd5126379826ea88f070c172544588ae12b2a21c64d05cd51060f182fea87f01ec016543d811e090aa1dc5f7247150e61cd8703286f47ac0c45435a43e0b52a19c34f04dd50c61a4826ea85f1fc4237542d873e0a62a0bc68f0e050b261648760a7e30acc3b047698ed210c29f4c36709f602ec0bac10302e91da63f487688ff71fec43c47b98f7221b2435c58303b110d643587e908694a7602a929ca7a3014c0eb510782561a1418b505b83da0a4a827c57903b14136883904f00de01b4826504fa20e416c035904ea20f017c0308063220d4ade03084070b3a023495b83f6a77315c4a0d522b88d200fc91583dea71750a41669420a45f0104a14922f26414d5e026812902ca05f4277427784ee111ca1651db8cfe19e415b938aa3b301ec9f451d788da4ee28e6c03510a921ce03d8872a23f00c4206911ea37f013c0ed41b9859606e28d3c23303b9461e1ad91438c860b02880c0530b060b840ee47f98ff2126a871c05107cd42de2b2941a8a6f161429b5081906216f240bc157062d1f662b2858b24d6506a259c061264509de25990b704ee03ac840453780ae0fb2259d1bf23ae09dc84084b308224732259c7d9230e09dc84084b321c6017404684b321c647648df91d70b16461c3a4874d107e20c429b85b8896712cc9f847d984ee420401980352286469c2c2935a896709dc840806323b246fc8eb858b230e12cc02893d1234d12ce13b908100c647648c384b321c64d1c3ec87d70e9e20c404691bf23ae461c13b9081006600d40189143234e44042c283ed08fe473440b91da8967028c13b9081096600c49ab9100a653162c99444b3a37e475c13b908100c647642c584b2a37f09dc84080eb216e4e9c8d38035285a110c8df941723b2165403184b3a30e12ca3e8c7d10ef14e9e2bb935a889b01549d3444b88961132991c597264550b6a1690e2a8530b34a14542d84ee03a4840542b8ae20f72a14c56f037d509e20183f4a84b047c1735423856e0c5aa10c801065550562349414a7874f0c3a4541784ee4204a0b840300a2469aa0fc7d707e950762d88202a82f09dc8408403282d461e8c3827704524202a0dc03904c24a9aa0cc03f059606fa9c6c06b05e64e32a09c40100da4f4aa08c58303b9503e0208401037e498c97e53f9856e0e9418b53f589a612ba9f9c37b241d4d7e08f91f4a69704fc07d5325846e012403a940ea57708549da92bb2541477e22b934aa2cf01042b8911f05961f3c39d81bea23f11a41ef427782b6447c9f990b7008a4d7c871806523be46fc03b827723ae4eac93a809322ce1234104827f230e0bcc0f2878b0eba4d549fc4277a3be46fc13b858b0882476213bd1df237e447c9af90e300ca4fd413b932522cd09de246807721c609fc10a81e926261e243e191d9108620a413b53f5a23e4c948b3821502ba44049859186a64b477c8df807727e642dc02291cd10c2024c118851d230e450c257845728260114a0883e7234d477e88f935f21c601949f990b7008a473424991df22ce01d49d5809323ae0824118858f080a450c1fb85652649477e2498065008a09fc2ce91df23ae4fd424983f707fe505e9d891a6a3bf1674202821523be0fdaa08c20925414d7e9f990b7008a01c49af8092a7eb1f643c793cb230d4fbe15e8316a64b4c9497e535fa39a4fcc85b9187008a447c9af914304124fd43d587a90f5a1e0c3e1882f282e50448eb823522ce01ac0f2933105024fbc8df5411a822450aa0bc07105de0bcc8b393ab27d2475c8ec85650b1616da9fad14304124fd4177941705e6475c11a9166a82f450c10480710b66159411d93e923b2162c2db941390561e0ca08d2a327f14fd619582cb27f14d7e1048231046e461c8b391d700d616449af87c310524a8493091a6a7e7447c8e680e721c6504c10493f3234e012c0ae9187220203c401b941127ea450c16581b90efe48ec083846308d60fb42c091daa7eb0824118916727ea4fc2a08c04b0412096413082a3228608c411b92fb22ce475c1618591253d4fcea09820900765044a0b8261228608c411b93f3230d505e104815d230e44042349415228608c411b93f3a2ce4fcc8eb54158ae24a9c91783dea82701c40578093009601248d3914304e20984a088bf5043a461aa08c3ff27e1503e2d28579281b081410181dd2406076aa05c58503b950261a48272a80f012c04954058b0a076aa01d37f09261cd639a87d4a80301240eb53ff807e0efc078800f26d94ff628e84aaa7f701dc04953f982ba) (q (ReplayFast.packedGroup 6 0x3e6e1a1835504e605ac0b3950917d93e261a1835504e6254c78d8f351ee63e247628f9b041208841058ed71fd63b1a7cdd5211d7a0a0c0488bec9f13254c025834306aa09cc78d8f351ee605ac0b38f891f3606f43be883910a6039c0718ef89f37012c0b581671ec610b463d828301c63bb27c4c04b1f123d8c2168f9a9f130824025822104163e6c2168fdb1fd63e227cdc2a518f53cd67b98edf1eee3cd48168ead00963f8c2168bf70442082c7cd502d81d63b7a79acedf01d602447564f0d88863c3278dc95306860d54139816902ca136c274816b24de01240298f1b1fc63b7c7568f35085a099455d902d0392323c0818483199540b65fb8213045a3e6e7cd90211fd716941014f1b82d605a4937895300920d0c1aa82730b9a3c6c8168ecb1cfa15a47f58ec7040616c42d28ecf1dae100c031822d26513fae1098feaa05b0994816842d18f60a945fb502d84ca3a648168f89040616c42d28fcd1fb610241168bf4a05b0a041098bec9e37014c024816b02d249bc01781c9205a3c6c0758e98a39b10447ea4f1b84ca0594216856910a631ec55d8c8f10760a043e683dd07c2040c78d8e850466103c797502d84121734024816b02d249bc7658e7d0ad23fac76382331dae162ca834feb8502165c030884b909607a24a9c34306aa09cc0b4834b02d63fac99781a7035e49bca8f802d0792254c8168265239a3b7c7658ecf1d8e543414a82811dae08dc73e840312f540b61aa816506963b6c816951b052a3e5c140897f017622524a9c34306aa09cc997816b02d2069c016816512a62234a95834306aa09cc0b58169265e069c01681af1fd60d2c8e682952a4d4cbe7f5834306aa09cc0b4834b02d63dcc4a99529052a06a4016950f265e3b5c31b8ee2aa1f0594a87552b816e3b6aa94cf732a4f4d0ca9084ed02d2138c0b5901d035200b4a92c3c908a154860b5816701c5542614180e31d793dce7b995091db53dce13082651ee5407680e828304fe3e6a80ec4ed09c6136c2748ef105023c327f5c34306aa09cc0b4834b02d63fac80e844705265484a9281a724de547c01683c92a4e3b1c75e8ecb1d9e019c945840108063b5c11b8e7caa4f0994a949342aa4b0d2c1a1835504e63fac2238293203a05a40b5952704ca54949a1802d078e54a64a9842d1f1209fc77c55279d8e3af4762827f04c64d0aa92c34306aa09cc80e816504ca2224a91c0b712a554867f582092a3e18b4a0f551f82d205ac0ed81a70a8e00b2a8ec38d076d254e0b4816b12a62554016541fa83e088410a8f5aa83f3dbc1058f92a03b0d0c1aa82731fd605a40b5901d005a507c7ef854907d1507e7cb81a71ee6082c76d93b90ef21f0ca0f84411fed507e2ce806f283d40761a1835504e63fac7cb8edb078e0f247ef8ff700761674037901d1ee609842b8820b254e1de43e1941fa76a111c784501d8a8e076ca0f901d046e5462a0fc2091f2e0f247fb806f0b3a0f1c7ef8401283e01bc2ce816b02ce1e3498d81e91e1209e407155118b6609027f5c16902d606a401685471fd63b6ca888f7303b6546e118951981d63aa2a88c16504c254427f5c3c707924734131856b12aa3fac7658ecf008218b476b858f0802545e1109515a4d61d5a7f5c42d1fd5544e3168fda9fd70f1c3178feaa39b151c1e483c702ca4734132951192aa543e05b888ca39b3b2c7678ec50ad2076c1048231046639f48e68ed6a65f0d0c1aa82731db605a40b58edf2a1a06a4997802d041208842a381db1d89543676f8edb0abe0d0c1aa827302d20d2c0b58ec7052a0a049a182631d8a069c937802d1d960f24767950b80de1004426534382d205ac49f893d00594cbe2c5855f02d205ac0d4802d078e0f247658ecf080216e441492ab26864cbca84c2631d894d0e0d4816902d64d0c104822d1cfa0124016854703b54d0e0b5816924de3b2c2c581a92a0e00b41e485471d9e076c2008231268639f2a83c16b02d249bc765802f009239f420785b92a0b20c43a69503811a03a40318ebd2a03110c767532f87923b3c20089509017141c1bf880a8e6b124439a932ea9ff02ec0b954fd83da0902a7dc11f02bd53e62e4815f00a6090aa7bc3cd079212b2a7ac57d0af61202a79c4f724161bbaa3fc72128fd53c629086a702a612ba3dfc721070a142ca5f92390cb253923d3c7a70f7d53be37085db8bb613baa76c1ab03520a4aa75c5130db2058427c879ea9d30b84a5b54e784a60a62a72c5f30bda156aa71c6610ce6156aa70c5110a26383aa6fc54d0a8619faa6ec1ed25ea09041a7862b0529536e27c94c6a9b313e4a6394d7a46614b2a6ac4f9298e534e919852ea9a3139426f84aea99f0624a66d24d0a59532e43891ed073652340c485fd019a11429cac51d272a1142a64c68502564c22a63c36d016a05caa62c5130a2a2edaa61c1ed052d53060f98318a97f0e1437c54bd8a0210d4a4054bb8a1651faa5cc11705d152de2c181dea96b172436854b383de08e2a58c51d07f6114214dc69f0a3e1c3a14bc29b06920a5aa57c51d027e12baa56c615053152ae38d869f260552a634f93a4899313d443284c8a94f07b418c54a5a54a1182a51c613293152866c1831f1b71527e08c8482a93b07b4995d32b0529526e3a284d0a9330eb4388487790ee1c0a100c5af0401525e084949588be) (ReplayFast.packedGroup 6 0x151c2a4802c911b07043198ed702d605a4771802d03821f6478b891d1dbe18a431a897f046222341308f7e911b0594a91888c92ff0d540b2834b052a548480e8895268602ec4bf4edf9dae05ac0b48ee3005a0f240e087d91e2e247427683550686138c1a5826d04623c8c76f950d1e2e111c0738ef89e473c8c223950e9e470f24276835509c60d2ca864edf87920d541a58edf052a548480e8f2312f53b7e1e484471dbe3c8e2008f1b81ce3bf276fc165115602dc5044ed782d605a4771802d079207043ec8f17123a08247678f171d9618a476f86330b2a3b5c20085630b7220a49558ed326fe056c7614ee383820d541a181650696069c0d4826d0c5218d414a9521203a4d0c448897d01763b8a78bc57d1d8b012c1f4491d9ebe0d0c1aa87d91e5e0124136891d1d8a011c01781651e2e3afc7918f2b04c23ac42058a990f0202dc3e6942a9e2f13a426d80470906012478b950104c23b4c205951e9e2f0d0c0b2835117f22a6408182e317dd3b160238049010e059426d84e91e363b1478b8f6b090611a45fc80b515493d7e3ec8f2f0092247411582211ebd3cbe04987d8923b1f6448e95071e5d24768e68ed706aa0d0c0d38017035209b47b7941f04c22472797d0b7239a3f6c76b87d909b613a4a8995192a36110c7f9815d2012120c79783ff2a3f11a4621551986aa0d2c14c9518aa371f6404987d9239a01247b7821d1f69546627684e32a425074228551386aa0d2c14a95212a1f039c782550d852a54842285501aa023b2aa84c14b0d4e0c5aa83c16902d60f1c025802caa0b1c5437c55038c2a0a52a80c2611ec553a60d38049005950e61aa834b02d6059c071844f052924760b4816b1236247401653b98a3650e29a9d37302bd4d262218f048fb31f648e68ea501d63b5a997c2291f69473631981c0a16f18a40e04eb980a653a23ecc1c10c521f648e68eb90822102476990b708863c060738f00a16f08b427684e309b613a49b18ffb0aca42dc2c593298f0620ac2db4eb9838218d475c51cd8fb205a40b5926f239a39f474c84011d3a110c0738e80a39b05ac0b4926f205b103c8e64fe380ba3c027ddc5530bf51f667dd87d901d63b4a7ddc7d91d413ac611090b68fb307040b4816b1d623eec73e8e9924de3a3411087d91d5a189c75c4fbb9f7603ac7654fbb845a05a40b5926f01d63b1401995050b793e6e3c193be9f13018c1fb4eb19f123ac40758ec89f133a54758c56302d205941158f9b0b7648844158831246e1e0c3a68f891cfa3a1401d93b907be4c8474684631d62014c17081289f3708ac9df85910b1e08ac0b4816b246e1e0c40485bd10621d347c48e7d1d3a3a4474293b903523a3402983c900593e2601a80eb2a053dce2eb92c49e4f018c111808c9db7085c046495382d205ac9a949438a9617ea39dc2f5183512ce24892b68383254c1a1835504e6070476d84b31fbe1cec75480491ee6250c7fb81651dc22ae405b8cbe9dc30ffc806494383823b6c22180e71e111cee0e080eb1db50f76074840307b912ce76d804b2a310f7678484431fed07064a9834306aa09cc0e084b30e7613a426d804b008e120c02483dd04ca3b842168ccb12863cac7c484411e4d250e0b28abb06860d444a14ee180963c6c7ea84411f9a544c2b582210b1e1014770473b896607044a983dd01ce1cea7c4c3ff197d3b8693581bc9287040c1718c8e8e77111c74043dd805e39f402580491d963dcc76283dd0ad208843ab878310561104767840125f912ce07581c1088e3b821eec62d1dad07064a181c104523b2407581c0879f20ec3e683dc8383250c4a981c109660f3c78d821d1d2912ce0e08e7d12a612cc4a18f890b9a09e474c8853106a20fc9a48f9a8383254c02589431f12070478d821d1f5107061aa834b0966254c0248f7309b613b402385cd128609e4017834304e6138c27481c11d8a214c41a883f0c06165492b9362838308740e0842d1d9107062b485cd02ca2aec2f5883b107a1f3439d83e10382040c78f4f89a05a08747dd49438966254c01789431f123c6c131856b254e1de441f93291d5a012c7f1532984f20d541a585cd0c0616547cd804b24ae3f327cdc3550696495c74e4f8986860d54139827906960a647c4902d0b9a3e6c73e8853106a495c41f93491d393e6e0248f731f363b12816cead00923dda7c4c569005e098c95387790efa20fc41c8f891dbe3ab47cdc42d01222fda7c4c5cd0c06214c2ca95009e373c6c02b804b1d193c6e74c80491ec5250e2598953005e3c6c7b989430ad64a9c3bc883f06aa0d2c13c80eb1dbe495c2e686030b2a3b3a78dc355069612cc14c827902d205ac93780eb1dbe3c6c92b85cd1d9e1654031860307ea3cd63eb88489e373b2c2019500928703ac762481d8a2a533a259c4b31f1205ac0b380e7103a038c740481d81d612ca40cc1650c77059c0ce44b39f120d0c1aa827312a63c6c79a8f7309b6138c27684e9103200bc7628e7d0ad6087c95387790f863e6c31d84b31d8d18ee2e68ec50ad600bc10f92a70f0620ac3bc819f002e00648168ed70b4a49444a18ecb077e4ca440e863b0b8e156a994c5951d9e110c770c0e91d79250e7648ec5033e005c00c834306a201542bb8ebf05c6156c165863b128631d440e85930c023b843558c9aa05b162c2dc84111da5)))) (q (q (ReplayFast.packedGroup 6 0x51b28ebc40d266500fe01f91d6a6930dbca4051a78af2469a98dc21526354d0e2ca934185064dba85bc525216d4ce602b9404a65f142ca5f48618106218297dc05725f54c9e1cd91ed10e2146c95b81870d0a04ac2575311875a187c0f8921ca59f140ca7f52bfa4c24e741364123824605fa95bc39b0e054a2e1b885050eca47c40b8944323f548361bf811f0cea0b9a902c1ed25e947be28b9416a39b13fca6350c18a3647b443890bf830e0bdc3814f018a063c0285bc3ab01c2064a82dc5130a5940b6092866f09094086126838104da09bc05f80bd005a07bc11d82390c4a01c414b5009a01240762ad86df05764802806c2b91ec540260f8860f24393fee08b82e905c6190c15c855b0c1e3d8a7fbc2e31fe718c47b34fe38e3e4a3a7efc5111fb713e42964fcd8c261c6c0654ed39daa3b4c2774fb582a64eda24fc49f030d21ce29383af0e26050c4398854801f025c01b800e9f6348341de4fad8a5a3ea694187029f2f12dc9024f93874a416a7c6c527075e1c3a7c2c4d309ba3dfe337945a9eef050c1d383129edf19a437b4f6b8c22032a7b3c34f067e070c1374f63852a0a64051943e9ebf0deca1982e49eb70dec0e19433288d3d5628281729e9b187434e870a9e83430424890be9e5f05cc795c76d10de1bba791c69f0d993c7e03d92e69e371d1c0c44f01816e05ca771c3ad0c261c32770c69d26813b261d7852701961c3c30593409d5b0b8c08792d290ab0ebc9b343358af63dca182c0350ac62152181c305066a0c0a750c0330aca215274ec46b05a2041a74cc06127d93a462d782049d1b08649de4e85a6fe4cb49c64e81982a0a9c61e429182d205ac1484e2185a206fa276c2f303d50f7633386f880bb01e40aa402f87ba18cc740805d1dc200bc75088231c420f747528f011d5a162c2768e9d07923b249ce804d1d32488474244ed89da138ca414e8180ba3b840178e811d4238841ee8e9100ce3a3474e8ee31d4a10149454ee380ba3b841ee8ea1005e3a0474880671d1a3a744118e21274e3a641ff928a9d1b3a44411939d08823a647568e8d0c663a92746c56308162132017c05d1dc23a844118e2102ca4b542218ee3018e00bc026804f1d3a3a6412c8e851d1a0ffca0a4ee190463b8496a4f0d82b612ba773c06f1dcd3c260208571254d3c1603e94389df300849674ef18fa24c443c04ee78b3a4afa02ec05d0c660f723e8c571283101761ee882300ba4e74816805d10460f749ce8fdb081a4022148c1a7009e00b202ec05d10460a44074934885230f740b2816b1fe60a447b7826b009e0322148c06305223f6c01a8e2102ca15c40748f05088e031c81082590b2a1f449534291a73a0f7202ec823010e0f7402e83c91dce00bc01a80331d924e741484ee79046017477383c91de23b2402880e908863be2778c82300ba3b9c77883dd273a50e40748ef89dcf208c7738ef180224b52773c05d08823b9c2b1805d287203a47788f0900c22132773c05d0792208c764804d01d23c342218ee69e1b110471080e91e123c342c5883126721d34234808d08863f8a786d37b1e1313b427184db09d23c3277ec5631ddb16442dc42919e123d8a02ec8231e36017401792d480bb4b5478f804f0022388412c805d0f061d5c07484471dd9017602e87d301d24e1c2238efc80bb05ac0b3806300c201747c68efd0522038a78fc165018d3c6e4118e2102ca3c6c031858f1e3e4b54063802f009e09647bb87d10ead3c7e2c78e2102ca3c7c96a80c7005e014402782591ec61594a8a4f1f8b1e018c710932726f53c6e71081651ff64b5477180c7005e013c7e682591ece4dec93187569e1309047544f018c520f7277ad2450ddd38861ee8ef50c66388410488231d4a3aa41108e8c9deb18cc774c22d265d3aa6027857f04d6076a710c15b02ba3aa41048ee11c424eac1088573041208747ad81db04d6208a710cf411f62138c274809300ee12b47d684931e2e3ec478f84db09d2120c7d4846907fe3882754cea91dc3004402287d89d533b847da8ea904223e4a770cea9045608547c24ea980ea4b543ec497f82d205ac4bf482d905a4e0a579c58507d10f761ee8fdf1dc6208a1eec1c107ba01d4754807b1dc10f760e083dd1d5200d47748f971d523fdc579900c9dd30f7475481c100fa3b82579c21315e63d3403c8ee181d23c221eecf9707ba07041aa84e3069613a4038807700e63c241498ff71e9a4034256827f092634a21eecee107ba3aa2770c1c100ee3b847fb41c19dae0702771c05125a93b5e1aa834302ca05ac061804f04de031a767c04501253b260b4816b0352020c0164ec782d205aca744ec38a36062275fc50506e21bba75ec1330d1e3d52744d1ef076d39f6041941c9b7f0ecc0ce491d862608441798c06801f003c083488d8d3e12aa411c88d1046039c0748e7c904722343ec891d1cfa3af403e807b00f23b3c7638ec31d923b4c203882295e7124c95b491d911a03ac740888d01d63a84075888d0fb201f474e807b00f2138c27484ad01d6223474484931d2205941a583511d2a0c4c1798af3016e36fa446c7d900e601d403b8071123a223476b849302ba3afc0738ef51de24ea47734ebf9d923b1c9d48ebe9dbf16749854ed79e363b3a48ecec301ce3ba2446cf011da51f660e087d9111a3c5c048891c92ff) (q (ReplayFast.packedGroup 6 0x430480483ab152102661c7827906ca2aa461780992ad60edc43a877123de3184ae78b510a3642faae7c145216d56ae37589372b56507cae755d7ab160672aeac0af1e5d55ae8f887650a0a3d5437780af0bbe4fca924c623249150f62e7837b287a059408b956b14d629bc156947f18da17bc2fa81c320120d1c171556b86f6045c0b283650dba0eb430995212baa55ac90885df0bde17d40ca954d055a56ac4378745076e567c5319008ab571bbc375850118a550f61b2943d166e1414a3f85df0dde392443687431e0150f62e783652baa50f4ad5886d07121d0cace55d58c260eb436e9203005e573e2ef956aab57184c1d6921d03525484126837b06ca50f4436886f0e861d141db959f0386482413780af0bbe17bc2fa8f55005e230c804543d8c260eb490e9469049a4e942d795570dd6482408d92d68b9f552ca1e82b706f6173c08b82e3038654ba2e7d43d056e0d941538ad70a0a54bc2e793bd01fa1934ad555cd8dc209441ad557f86f6074433682e4a87b50f4aa555398a3654e2a9ec0d317c950f6a9e957f06ca57341538d551a1a2dfc28d943d2b9e574e431886f2ba34304a8d55cf822e0d94375952ea87b54f41b28ad7287a06243b8952f0eca173c07e91feab6b05049cb543d86ca2b5c6a8952f01ce50f42e495b51ea957360ca8365054e2b5c6a8952f287a17242e780fd23fe56d6367876d10de55c22e7c6eb10da1d0cacd40998a0a0dec12c87bd2b6a1d948f88f551e0247ec37780990ace173aae5c07101251bae1bd81c30dd55726350957aab8f2a440698ad6aaff1844abf55c58cda171436955bd83a219b4174557faafe552aacac5230e2155feade95c30dc655fcaca819cab871c6c341557f86f60ea415b86dd02ce54ac0a192110d421ac435588552afe070c9de82e30216046c08f95810a8e19e2aded5bd2a955706640948315ad56fe09d9450ab030374ac055bdab7a0a9c6a8871b260556f6153952f287a3542375c2e305d23d9c32685df0dd550f62e481c32b7650f497355bb8b9256e60e1823aab6f2d44ad38c60907b115c9824733854e35422f5c5050ddd173e2e78733107a17aaadac7bd0f761b5c0b0928b05621d82ad9c39703114e0606f9380ab6305a415c9200ab5f4ef4171864d01fa045c58295ad8a0a0dc4ad5d5a302e155de06d9576ab53073c08d82e8ab4f034c1cb9512aaff3ddc0a1957f040556961528d1cab47486c8fd55a189ae05faacfcc6906463762acecaf51e023702acdcad71e0234daaccd2ed00224baaa1fc37b04d250faacbd28b0ee156561bd83a9056e1b740b2811727da0d6c17181c303a209a40bf85090cf215343558315062e564e03f8202ab2319e4173558f821e0484016558d8556339aab5d42b2ad551c68f89470ab17050c85b558985d2561e99c8486a5df0df497755858256057aac1c37b069e0b64136558181ae00b2410d2e5104255fe03d8854a3b34764410807f032555f60578f54aaf7148c3875579869e0d041aa93d6aaef0354016552587965492abac2bb0c9555ce17282e700a6076a943c2bb0cba4a1aab8c64d0cde1bb48fd84fd164555be2808505163549261d69248a7331a7c9cc556d88421772ab5c24d06f6487414c93f304de06a4051807b1dae070c0e7940d2402153cab4c2b90059559e2938141032555960b2819caac3149cab0556386f6480490882bb0ab555860ab8192aabf32dc1518d1c9e570dbc2828f2b2905557631f93a4aab70aa461d55238d62548aaacc2530059555e14a954705314a062d686bc8c8b1b7494084ef0b5a191425186bcaaab094c14e5553804e156aaa8c3ad0dba1ac435593d6aa9f045c17553d7a4224f5c1ad554d871a0e245d0554b854e55261558c80aa7b0e2ca9e430382560784181554780f60812aa2c2ad05562ff2aa1d33905d5550668e82a5187554fe94d92ed241154f61c48d0caa770aec1ad553981a606220c1c133030554de6a880d317c154d62a285430d7954ce6298f01155154c602883ecaa5f0ab41538c12aa5b02a412b552b8a4e0ebc3895529824a05faa93c61f0ab5548e355855aaa431c6c921520b8712482aa8dc745076d54668fd80fd0c9a121aa8ac2ab1929544e28c8188aa1f0ab4611550d8eca3c02a83c6130c7154061d3835aa9ff04cc28c8186a9e7047c24354e983e208eaa5fc081005952be0e58242a9071414a635481856e050c18b547f855a0a9c1558c6d1aaa33ac0e1824d23cd51b62ad944703f60c52a2dc1cb0ab5512e1a78274a88f1a6c352855aa8874ef41a39008a87f05dc17146078c0e18342ad5439822e0df40bf54338386090aa15c37b03a2509e126826ea83f1824307855aa577164495d52858db24a127d8c39f1f613a7601e8e9c9d0b1674742541d86ca53ca76dc0611db53c9e2038f26a81f15c4a0747c988161f22746c40b1d194f4e20093d2a83316041f2502d8a1240b27cbc5111f2d38862b78e20a82f018ca13541588be52baa02c457293d4fb61be944aa77b0deca2341b9807a06e29dac06727691e4e0d28792856b069415a424b8346092a399c1a30e651cb60d1872c8e7b068c39e441f8786107a3cec3c30f391e5e1e18796a76f0db496752b78a364ada8f7c39523dd3dbe1bf8f6e9eab0dc47aa4f4d8a463d329d4c0771d9d4dbe020942aa6cf142ca3f533389fa) (ReplayFast.packedGroup 6 0x565cadb55718a0a0dc41bd876310c647fc7aa95710dde03f405782e70bbe0d3c139567f8b421c4ab3ed29b25da09cab3dc37b077a59ec3938d50acf70dec1de9679854a1c9c634563783860dec02380452c6d59c69ca9670acef168435c567580e2024c00980e2ace7118427756719a1a35246aa8b7f2cdf14641cd91ef02665782b36c7a50ec559ae32686cea24f45248308223224d59a603f93ceaccf1c0c9458874accb0dec0e7812105c5598e15b86a10629594605f9650acc30114136565f83f6597436f86e12856156ab2ed2032cb700bc41196538bbe3b5ab25c0792535205e40b96431c260decb25839f2ca60ef28f5c24d0526487406685fd23d63b0ab2cc0cd2959592e63582a51aa5592614c82930b5658b603a8204aac750ac304860f2ac6507a40bd6591cea070c1bd964b056e0b8cb218e13073a59245f1962d1aa6034c9dc8685102d5966b2596431c260e741bd96578e3e0ef2b2ac15d05c5592eb248be32c86384c6ed83932c96594e3938e70aac71b7cab1565186f605dc05e956905c5593e1cf8615248d5936a2c8306ac972f8c0e196431c260dec1de834706920e8c1cf82e3241239d46a980fd015e05dca9c8b350ee2047c3b28e5b09fe05bab24d6430332384a804d42b0bde4022b23c2430476591603a92e6ac870ecc04c51eba3d65232a2ec15128b959063508f8cac7f119c8b8563d849a493ab1dc3ab240150ae2fa942aa49f0eac9275639817e09b241ac83f106958de9049635869e0b8aa94c5092a5158ce30895c2ac6314741d486b3204158be100924103fe01fc25855f9875e1c6caca557f856e55fc90186df2bf158b61d2824d06f6070c0f6826f243a189411d48218a4e0ebc410562b869e0baab14c3650dd9589e3598712a043184438940998556408404c96272c1a339ab13c117055a5854334837f18d2070cb12d61b05c551fe0f885c328fe0a5ab11cb692a723202b0ac11706fe5852b10c165287e0d6a810c09920420aacaa28ce70cd21c84acfc5c90da5493e30a924ea043026481095fb0bee0ab41bf86db071e57bca978aa918a609349f983631e0209bc02792d50eca480c3de959f076d587e0ab90b6ac3b4cdca9c561b8bee3d9aafcc2b724060e94370946ca8870ab463540998132510cafc55f18cde576e08f82e8a88757c4126837b2bb602645348a65288558662d386c0a8870ab463581c32b761724121920904de07c404892d50bde17d4a39865d2885585e34296138bfa1c1aa25c37b28960b8ab07c1c304e1576e04c8e70a0434084aed960f2c22584caef56158a1652e40bf826b0df9584e810960f2bf71c84afd56118e2a490ab07c0992bb639d492180991cea1c6c81055dba042576caf8960d8cd2581e390932eabf717dc7b755f78cda072c17455f1813257da764c0cb0c0a3b22810d5f101324084b0355f58dfa582ca715021a04257d4a5d85f72486577aa3fd30f0481408615682ab20421c5ca3f85f719d54086afd8e7514ca29a46358ce9075a070cad89020ac170954ab656098842185c2ee5607abe20264aa595f70bee52ec38b947eac0b06545f155b7ab6e304ab01d2070df558060e482e2abff07241745567875a187c14a85af2a554e5e293956710aa481c9cb51d98d0a4e92410c82123b254aaafec685260557ee36e86db1ce9565630895949eef07b47bb55f9855633a2afbc2a71aa557ce38b9242abe3576c04c95f12be6577c49b819cabeb490c73a55f3a48657cc73a55f1813257c2af9c5f728fd57c673987171ce157be1bf81c30bee093c7b395ed82360b8aaedd5db2a9557ae1b18f00abb702641bd95db033a0a9c6aa898d1322354c06585f70dee57a6302860b29c5576e04c82a71aaa1c5c6a949619826034c5a846eb82aa057a2e7d5cf0339026604c85cf0dd6576c37f8961056e0e949f6954503da481418a9129829644a4a1ec15b29f92586aed86eb0132173ca1e8195055618541b2896112ba329c5b495ab199e1404376864d27da52e41a3834f057207249c08298abcf546c43d55e587a210caaedc5cf0132576caef500d868e0d3c80655dba4861c6cac646eb8132173caed838f0dd60adc1d282ab2a8a07b490283151eee04ac3428b690a36578e95b95e1a3d6061a883d2b7220e061a375c19d0132173caed82ab194e0eacaf0876310e247bc3758cdeabc302641558ac106ca3c0466755db8132576caefc2ab19d5576e2e780990556576c0ce55dd8b9218e2aedcfcd19cd5766a73802caba7047c15c95bea87b0264aa2525b82b621540ce4ffb835a55a24e8c24d075a184c77195570b5e487249bc61301951bae0709296813350f41bd85cf055a02640b281170dd60adc1d2920327da0b8c36f86e10b06069c0e189370ab6507c0fd921c8dd7045c1c7824d06f60d9492d81c324121baca5c826f05c602fc431886f0af617bc0d683470e8a3fec1db89d121820654483525b86ca30bc6298501032a2d44ad586ed24b619341a393ecab570e3cae9525b822e314c28089330dde1bb42ef864d28564fb41a982bb2b5502661c7837b06ca026415b925b038607b490282e302b208e292dc3a5049a2aa4ab588750ee2562c5a890bfa91a496c7614099871e09341bd83650132070c904826f015e177c2f785f5005e55bc377886310da21bc3a187451eaa56741db88c3117e))) (q (ReplayFast.packedGroup 6 0xb6c137554186f609c4170817eaa5f54bcaa0561d86f605e4b0e81c32cbf1c942fb9431a8620ef2b2ec37b039e58e2b0ec179051e0decaf1c39f0e4a0ef2ae3c37b039e5982ad7c1d104dd569638c83bcab3b148c388870f0c2e548aa9fc37b0ce617e437b54558a360e6c15b8315217a205e342812b2bc50a3e0bc828f2bf631a217dc7250bee18e2147c1792bf60a946a8417982f20bec1cf9643068e205c1bd953f02f20bec1cf83ab033a05e417d9455051e590c1cf8349068e0decb32811727da56741714e91a46a057c25880751d2156760e88df7187637ac930808b1c2237ac61d89f113ea197433795371c0207f42d283d10126418c115906eaae30dc4780545585f6590c0bc8387073e0eb41d58bb1033a37dc1bd8347022e0b8c9f68e1528aa3b0c3ba88791c22559414b866f0a6e55c2acdc229045a084c8a25571868e4fb43378e01187655c46f5808b07a2418c1089058aae30d1cb3295caaacb17f4a465455819a407630a829685f705e41a3837b28aa070c9de82e30c9a590c0bc82fb07460d2440b837b023e045c80e8e01160a1db427e837110de1bc42ef826ea8ab590c0bc82fb074630ecb21817905f60e8cad242fbac860bec0bc8347102e0deca2a953f838656baa2ad64305f6550280ec0fd022e2c14752c37123fd241e2e086d085f705e41ce82fb06920d1c1bd8907038648241719345003649440ae85a50485241e0bc839d05f6490440b9455040252440ff807f073a0e847528387120d3a9668682a5185d241e0cd8ea5054a2d44636961d120d3a966aa8b7f203a146c3b191ed030e04ccb4242fb82f20d1c1bd8ea502f20e841ce8387102e0bec6868ba11bba54e43b8876503362bd41b8959caa7b117434c865d2ae954dea399533aada156a80ecad706e2566a483caa906e254ca17dc17907420ee41c38347102e0dec80e89072a7e0beca9e8d5485f705e41dc83a1070e205c17d9149054a2dfca9b90c1033655c4ae342fb82f20e841c38347102e0dec0f18b7f05f6066c56b42fb8a36599c94582fb2cf154fe863821121a1241e48382a51aa9241e066817907420e1c40b82a51aa2066c483501d98262d4463695390ee24a2c0cd8aa89d4b070cb2a8238920f2dfc56b96831d8505e60bc901d0dba59740bc824d120e590cb34901d13e227d47529686a03b59a4b21890713e227d40bc965f120e590c80e89f113ea05e4ab2966902f2590c48389f113ea36bc75292351c2a407412688172aae16bc2d28bb10736146c1268299019a06243ba88791c221dc48f889f113ea54fc8f78b051c1259c42808df6ace30934258813f0d9e193437485df27e602fc7b1501d920e590c7088179049a241cb219671203a0a62ab2d5652ac557861cd851b2bc2523280ec9f113ea059c85b861b0c42055cade901cac6f41fc1109054920f59a40bc8817120e5a040d4819b11863a92804c2e90ae63ba60ae82429d4b09341bd81c304de177c0179008920f59a40bc963703f6066c0cc837b077a06a440b942b0e3e185497180cd1d4a241c4618a6f07363b0ca9f87709d4b597436f86e10ab53a567748ea504563a52b1bd66902f2066cb1b8199049a205cb43861525c603347398be107363b0c3b8953f16655a1e31193a50b5e555ab41d1ed2ae159c60708178acd305e430a921ca3d70e6c8f5563786f6575639383bcaad7113c258553f86e255aa85ec2b706253fde94d835a9e5f0dc42828f2e9e8321bc3784ead818609b24c8c86312a721c48f74179ac860dec0bc89f513e2254caa081c31e820adc0f981f505c63ab44c8819c9d5b0484756499186f60adc0b395cd277a070cb2189f113ea26440a182432d060c5a7a0d64302f2254caa081c313e227d41bd8ff7033a05b408b8f4105c6090c15d8f670b4a51ca7fbd64302f2254caa081c3132259a27f9c15b0471254eb21817913e227d44a981c3047258dc4c8819d011e3ab60e1837b1d5926460e19643102e0dec0ae819505c657545824953ac8605e4aa047c5ab024f3a0bcc81706f60ef47fb895303865a040cc8ff3056e07cc9de82e30c9a42f40b2966502ee04940bc810f241209c41ab92d30bbe1f144c88907240e291c18b80d30a1e13f409581850ede1ba285ec37b056e0b8c46181570236047c085831725a61f141374ff383860dec1de8f410486169492890bd1fe60b8c0bb863104e13fce0e18f411fe6090a85ed0bd277a1b2459950bd8022006c1a780c324113d0692081c303520decb2280752c6e4944a9f854f1e823ab6b289209069e3ab27a0d5c715222bd40ad84b1165604cc7a090bcacd3090c2d2966924a1254e7fb88170332254aadbce9704563a9a94cc4d309ae11424b0d29908a1254e1bd83bd033659c415b8953062e1a144b08ad716fe4a2c43a92b70e3e35524b0c37b077a066cb3882b712a60c5c1528685056e56dc4b08b510d664ee46364953856e0dec095807f02ae052c09e820305c656dc2a781cf25a6254c1ad86dd054a2b5c5bf8d491aaa4a2c28c839b2cf31dc40c356719cfa515410081ff292201fcb3c871f2ce15a169ca8d48acd301ecb34567b8cf20b927fbc37b077a59ec0e182391fee08eab41c63f0aea156ab40c1c306f60dc4aea93bd05c6193407e91fb243647faaeac50506e20d3c7b392090bbe57527fbc1c306f605747fb55b79552) (q (ReplayFast.packedGroup 6 0x61aaa1c37f0cea141c37e549987364302a2ac15d0c4150661cd8ec2a50f565c1cf810f0e4a0dfc1de4621ad3e0124171429d8c420a72244c37d024a550c244523d8a9e169caaa802ca253086483050a58af215d4174501d81c24072795d5451d23556c65b4a318bfa033414b455380ea40722a5c5530a961af2144c5e91e55043e14496a7021e565c0bc8099196e27d41548c3b074a0adc0f68315240a0df40b293ed2aa244a2087d6a7021e28c20eac1d505d1043e94396af2d4e0a24acb8099032a27d47488613214a0d3c14a82bb035a043cb4350a59bd6565c1a78613052a36bc5d8839313ea05e465b82b9057606b41be82db28aa5264b3c95290cf23804a0c857b247a02e42f483d1214959e6309829529325a0cb435499a9321c3428f955d8b5e1af2a2ac6130e36557428794989d235a9c04c8daf051206545d8839302f232dc94396af2b2e385428d96792aba1854a5c8daf032a2ec41c981171d221dc48f89454aabb0aec1a782b1035a5572b3cd6a72d655576326816306de27d436b866f0cda3804a0f84fd053203340c4877123e21e5412e86f0a50f5a9c51882892d4e5abcb56928706fa059436e92112b2e4cd40bc809927da045c4fa96952aba184c1be86790ab654a4a3f96a0a50f0df40b286dd2422565c99a871b250e02649f689f52cf15ab6b5396ad2d67026470856adad4e0a240ca96acad63579c38251fda3fa0edab56d59702f202646d78bb11c2a0e4cb5656afad4e0a24acb8347070e0eac1d680991762026470981791c2a565c70896ad996e0dbc1be811705c65a549f6864d13e227d4337865d1c02507c27e8e91289e1dc2748c51b1b5e3b0c0c380cd025604ccac282971c1208c474856ab84a65222b54c1ab03520a52aa9d3812aa55a9e0cd8288ad4b10848ef56a186fa54a409291be85fb516417e5437a91a0e6c28d9436ad073d8c02282430c62171cb059682ad3f0b8cb4a81daad070df433c855b28fe54a2b40c37d02ca54ec14a95ff83e2156a087c10f069e0ae414c9381024257fa087c37d02ca580499a82e705ca043c0e593810ab655960f88296aab31a3c383546d856e19b432e946ca66b1b8499a5551856e07b4902831502ae5a54aa854ed90e2559436c839302c647b44388ec305f203343b08245053105360a8814d0059537607090b728bb5a7403f829285130a2404c945d16093dde15b8f76a8bb05e404c8cb71c26520c3b6886f28ab51f46fb428985120adc1b99597073e0ef438f87272d060aa4a6e8a6514d231ac73a81ed240a51545f194ed28ba062c0a682e705ca3e4c0299558a9bb0dccacb839f29ba0ef2aa9c29729ce07e401654ed8c9a5a040f6920529da0c540a99388a9bb1c9c38f82b72b2e0e7c1b981992aa61934173815702ba53746345553ab2e568cb408b37152207b4a2a54eda40a062ca6142f9872a146c95b82f9030d0a26acb86152d4a0aa4b4f83732b2e0e7c1de87270e3e5a8441194ed18d239c41b78b331e56520c12e876305122ccc0b086d706e60e7c14a955305625aa2aa9c1f1035254ec17382e506b6046c08581cb0dc2554cb534289869e0a24173815d0c6e0902b54c7611ce60e546ec54ed86e60e7ca768299052e539c1a782e70236042cb53cc6903de298c01656a582f20dccacb839f077a1c9c673569f86e6565c1cf83bd0e4e5a0c326969eaa771b7ca9d56a3809a013c17456a182f2031ab4fcb332b4639c2b40d68118d55a7614c82930b560812a82c37f0cd25412b4dc6690e2a4cbab4cc765298d5a06ad18aa88ff71fec24d560186fa0484b005597ab2e5a02b4bc2e72d2a4a9433c4a318132384a516ca2d146200b2977c66f25dd46feb4a91bf05c5441e28d839b23da21c488354398a1650e2a43c3a9290d5a56171858305cd5a4e34284b4831f063c23e56918fca1fbc21884cf08dd51761d3945caa030adca80568fad1a54e2aa5d54b2abd516e09292ef05d20aeca2d55978336565ab46c77506755a2e172857f2ae55a2611d824300ea4942b21c11b2bfd565eb2181792b2e557ab42c2a3196d58963508316ab2f5894acb82a32d0705e467356259aa2565e0bc95970e4e567cb125597ab2e5a060bc9681054605e404c8cb6ad03552c68e56238b5a1ae2acbd5972c460a8c3348d50acaf0e8caca562382f219a4673559783320dccae09596ab47568ca4155c18746595aacbd5c106e605e4acb83bd0e4e0a8c6735597ad020dcc1a382a302f233a46758ac12b2e588aae0c64d02f257027a0c76d1e8157066a98ad72b465702b40c39707322f92b33c3a32ccd59fe0b0876aacf319b42ad8ee10c161c32b38c4d3090559a627384d90905599e38f9594accb1d8c1cc91ed2a715896b1282a3054a2ff2b12cc1305523202b10c1c3297158762fb9426abdf167cb3f428f88be12b20bcc1792bde0a3cb0ac1c306f6045cb1247918f220eda24fc4550a32127aaf7c1792bde0a3aab1d2ed00224b5a310d23508a107f6a448621005a07f414e554180e201d414954758a4a481a31dc14728e90a3eb0e809913e227d414781790db65884ad8824d2a825854ad4819d0c7655dcab18298aa8305e414796210db6599428585f72a815996b0e824d02f21b6c1bd863b24020b6c2fb826eac430a3cb0e8179068e0eac0ce809927da19a4708554186f65504b109661869e) (ReplayFast.packedGroup 6 0x14540c2578391f62374a3e8912af031c6cbbfd75d2efb0a9cbbdc2ab19055de61c8881d05462d7abbbc2a317e55dd660482a918f151061c89440ac57184429187130026006400880e3052a5a1c2d781c9012258ac1215773822e1844291871306fa1c5c38d9768aee313dc27a84f31c755dbe1568bfeaecf14542888bdaae9b0aac5ff53cd896e380a244c19506fa059430885230dba0adc1d4835b24221c4c35586b12ee254a42849207279a1224ae6976689130df4a9484892ab65dba244c1650a461b74284920706fa0ea415b835b2a520294308871324221394210952304ae19dca618488a79b0adc1ad80a524225d34189923f00f24f32bb8c6110a460ea438987170e360adc1be81172ed15dbe308852307521c4c358963107fa1142a67c515071a533abb6c4e508a15dae86580e920c95da6173863f2b235a54ac8576786fa059409295290a1209a490382eb0cee156a5f6c2ab054e0ab45f65765855a3a02b15c7170e3618442e386310ab619e4210962b0bb95d8e9b98450aec3144424d575f809e090abaec71f0e3652f665c82a31a3d25e62f4836f297925364bc82a312995d6e68282a319395d66b5b9597a66e53fa32dc65b2b2d5b6e28396daaeaf0e3c1c68be4aeab0fe425a57098a0e4a4c37c45eb86e21d948f88f550bd602bcb84575385665c82ba8c14703f20c62ba7c11902fd55ee1d1957aa80b1424a024ef1806a3bc2ba6d27b06151dee046877b254d3be6b898ef90ab50176ba4805cad4f5a9c6178c23063e30eab1cc1c52c715d2e28484828583077400e854505815d26011801d01c51afe35f870eae8f0c947084ef99df2009c07157458bf25d0e33286f6ae830cf437c573f8392024411c573d8c8e0b02180c2b307260c020bac36909fe05d2b9dc50709015ce62bd8680ae6f04f4b6757358cde509296fc13325bd5b1e2ef96c6824714241c080bf02455cce1fc84b0aab30e54aac5539873254e2b5fc3a52d7d076643581d90ded5ba61bc839d2dd10b5615982d4ae630de41ee53758a3a4c9a0d0c1a126ea079ab97ccfd063e3432b96c3650ddd5cae02892eaae531a6422e84aaae4f1a643519472a56316b4958572583da4072b91c39307363772b90c24706ce1e52b8fc36b0de14a9611a86d0a42b033490a4817874a07b41cd851b240a205c18a47a7a54a1a0217fc2b307125acc3d382feae3b0e0c32c86f8ae3717f4b7f571987060d6ab8bc1c704755c562e4824085ab0da416a96b6ae27009400f80e2ae231a7c98e570f82860c62b86c6232dfd5c2e1ba83bcae13177c13853f187224fc2359c6b326391926324845f058159660959658ae0f0c7cb5957058bee549c37b548f873e0dd4a4756e59c225b946ec5703857e0c52b80c1ed074a47aa169c2b305a55bfe0f683a524395ac61c796b09e573cac6ec56fd8046005406150bfa3da21c485f55598a2e5562b7dc5df0c9a1bc2b7cc4470c715bde34296bcadeb5adc90d9332ade7050c9e756f1838a5bbe0488242addb486cab8551ba3fe546ab75c1a7035208eab74c72307790f7628383dc85ab040c16a56e7808a030ab72c31f1b355b8e1c4838f1bb909161228762a96f08eca5b8240adc3146473452e18cce1b3290ac12b0d0a17f490a425f84be4b82b6fc63f0d710c0e85b83032039589e1d496268b47168c2ad56dd8cce1b4ab6dc6670de95b6638b8f6aadaf18fca6f86b8a59f0acc3b592ceadab0e940f696d50eea21e495b948d0d0a17f499556d58736146ca0c8187019a04acb69d6d31f2557261d495c8ada70d3c902543da87a4812b20c71b2c815b4618f8ddca3ff0dc48ff56cf857a4812b66c25b0ec15b2e0668f92a96f0124a5b52df872a1a3c96f91ee848b1d84122924e90e71a8443956c983f20a4a184c30905255b1e126920f2d8b09bc02796c38af20772b60c65b08b15afe8f68871220e0d3c85f548f849a486443a8771217d3b0e1cd876323da3b0a245c6a70296122c73e84b082a30544a4756bd8c9a1b32b5dc14b2cb3147498e4ec3acb23b0ab5cc66b0da55ade1b484ff020605c2a1ac505020650d2b5ad0b724a64072b59c389076d48661b885050eca47c490c50bf873642fab57c24d2d5d53fe1c994fead5f5a1c311921ca4333d5490c86eead5b1a14a3754dd87565372a2cc76502e1502e02b940aa3ff1d948f891ff059e47ea180c1330a320c04a2c8186ad4f5a9c6b283251b5d5a9e19083231ae55a0e05b8f40a44f0e7c1de42d5a44e0b52acbc66b0ab53d0628283711e823d52a93c27304de013ca085439804a005c0615287a2464a1c110821f20cd4a1e10e9122a47f013c02682e2a01b1c5c49b4f779bb239cc795c68f1cc905e630c9526821f507c806409982f24a1c04c810f13e31c8470841799e563ddc943809913e227d408794392b2e05e4a5d932f0cc219cca0f947f29c9402615b95ec9eef4a1cacb819d1e563ddc9438099160a05e465b819d021e1b8cacb8daf201248fc70a8df72d064eda804d5971e564a1c04c89f5033a043c1bf86db126e5a9cb5786f90dee402426a924f2b9e5ab41a786bb0c955abe4fa86db0cc219ccb56c3ab249e40740f89578ad4f19a4acf4f2b82f24a1c79556838ec621c48f795cf1c1159e6173805305c957b60bb91beaab7006c00880c4a013072c8045555839257b2aa8c51b0736))))) (q (q (q (ReplayFast.packedGroup 6 0x58d6137804d2c69574e1bf94e30df9566eb399696a897144c7d65067802a574a090c121017e073ca25505f833a0644bc992112f19415eacd905f042a08ac82b505fab36417c1089066ace70ae4b394fbb8a8a3eeab39c353057659caae9c05727ba0552ab0c37d1ff60b9c17281a72b1d52960b287292452142ca5286fca453059439492e90a1613ba244d2290e3e1224ae9925aa453148c30895d32ac248a431b811f2f4a090412181c924c25e3cbd98450af1f047c29186112a4a020c430978f08ae4d2c1d695d8af8f4b9425557c5870e04aca66423d834e06a411e493f854e0aac49f57a5834e5e92ae9d561091218dcae980a301865b9c0e48242aba7122431b86352ac248a438f871b2c1e574abe1c0b714fd5df628a87470309574e0ce818b01c2574ca7d96eb01225604bbe894c80b3072402c539b89764e6a9a5c2b92695250e2a18942aac3122438f956103395f069298296af7f09c4137824f069e48fabdbd2612f6d5ef633b82e4af7713dc27c84f5163d11663318458af734ce4bdbc48305c21202bdac0130022038aab0d2290e3e1c6c3088523075e54ac31a96b52f6a558442a9373252e050c228953509ca135c24192612f6d5ed6308952b2d6a037431a92290e3e5ebcbcb8ecf2f695ede9ad97b584e22fb2bd8d7b1055a0a9468a57b389ae139424157b198160a9c61b57af823e5e4abd6d1f12c515eae27b84f909e62c9abd4cdf919724edc58357a79bde47ec57e578faf1e4902bd2c1a9047154c62be9530af072eccbc18b52aedf0ea43559702a68b046c02c52298e361c7c38b8489268a48a40ce539785565dba914c50d0c22148c36e8167075e54acab0885526e605140a184512a6a108c91482e9034e4e5cb2183af2ac21844a95852310aa05140a1953524520ba4286937308a2108cb5a83af02ce1b740d39397039e2fb2bc0c37b2c1e070ca139562a68b122438b850d0c6e18d438f871b0c22148c36e819d0316206407080d7240e4d14b75978d02be5b9cb079780aa17158ca855345833a035c0c597a52dce4d140af57a5833a54ac36e850d0a46481c1d797a306f609cc908834f2f1a5da2bd1c19d2f4303845f6579f86c60d841b28ac4af3b01dcbcdc049012549369268186a99b1454a668186af3302e405a8a8aaf2f0124ae553c98dba0adc9e457958a2214b2bc9c18b02bd5e3608d810b2b015ddebc69776af1f1844291963107520ff43588712a79b4f3470557858ab65aa477c577f8216046c9c057798946112abafc14509594a0603c807b21791baea678645855a0aac59f44c989ee13d45e644898c221bac26484890e3618dc322928109ca5caab28c4f72c51457e05e837d02ca48448af82692ca15cae284837d2a52049498294bf890619dc9ad528186fa54a405e812302ca148c36e8509240e04948ef845109de4a04430845b05c656e40d393a9297e057a322c4c90dd60df438f86370c2254a4b95864525120114baf46458c221c6c24484c90dd6148c284816508a21914bbf57658546346ab95d6a12b430d1c1a7829917d94a061a783470a461b748ef928108a155a622b91df087612b2375c1650a461b742648509240e0df4a94812509120654ab491df09de116c37581232b420eb4b9546eb88b64c3caad86eaaad30df4a9481650a461b742849207024a55a409195a1075a56c4b95d21127015686b3d92ecab0b13dc27a8dfaaad31394b958482a5031c4ca9d9280a2bf0df40b290cba42255a41ad44c9822e56140ca837d0e2e1c7c38d86110992432c8af95a12ee25e1cbc4978b01a65deaa34c7eb0a5d432eac28611219651a4264871f0e365d76bb29786a197045c29186112b0a12241be975d274a0a5c2d7923521960812badd78523a3145429744c9822e0df438b871b09924744ad0c1c329720b8c7b385f526194746ac28611099251a438b97710912065438f871b2f262d04bb280d31a3d45ee1568c168993045c308958506fa1c5c38d84c922bf0eb49d297970531432e228955b2b411326298881123da18dc08b87170a461844ac297710912065438f871b2eba5dd404883e72efa5d6c865917b2eee14541c9818705ee457c63c8d210992345a8afc28322be59148e8577796be0a8c5ba517baf1e5de2865d0cb22f645ac1418d151a2e0f4468c577586fa090c12081c92482114426b928902fd2fb65f69775054a5dda8afc28304fe457abaecbed2eb95abe2a685430cf115260d381ad0a915616ac2848902ca1c5c38d86dd2f2a0eb4b5792012856070c98694b8af2f0d3cbb457958e2e5dc4ac280cd091206541be871f0e3618d4b3e807100f6518cbc997872f162d02bc9cb412f1f5e3c40e579197b612dc5e9578fa99e0e5c1c98d04acf701e4038815e968359ec15382ad168159ee5ba82a5168d15661568b548a9315642a4967aab0b56141d68387019a12240ca87170e3e1c6cbb8978f2f0e5e2cbc4578f903a5e34bbcd75b2ef22dd2bc6c2ab054e2d62bc5c515071a3c6abc4c2ab16d55dcebb98b46af0f380c25e8decaf0b2f2c5b5947d17cd5e0e1918ba2aee70aa45af568796820c8c5b9562b872e2072ac2c61106fa1b740b29211019a12240ca87170e36045cbb9834f05720aecb159781052a4e04bb896870a8e19e4a5c82312f0a5614bc157858a5e145448657839022204c8f691f12f06) (q (ReplayFast.packedGroup 6 0x538429788130eca2532acccbf32b32144cba6d46910f15bce7d4852ea8a7514c40856b5854632f2acccbf32a03144ca374bf3854e25e61558c86883325b439081950a1a5dc431b862f0e4e14940b3805b091230245f696b5249e42dc367950106ae193423e84192b3225e4409852f0a26144463349798eca47c4b79897917e55bceb14963585563002accd5732b32144c297881323e20ab4bd384bd097637faaccc2ad1be212f47034c29874e5bca604c29717d90e46a37870318520e44604496d833225b431b824303925e94317805b09121ca4acc94e78a4a549485b83ab29ce56d2accc24303920904bd285252a4a5584a968450aac349047da8860aa5b0dfc26b84230dfa56d4170815e92db06644b655018a4a3ed491a935da6ba11424bcd4c715462ab405c897892db18dc02d8489032a2fb41d5929712da55ccba694e117e65364550547fabda05fa943c023002a031282fc1a72a59111628586fc80b718bc02d40a9871e4a1202dc05b2a0202a431a844501be036482f92870e4e5dfa943c0dd09125582222c0a90c6a11127afd7811ebd111602d950106f659f408f967a8153540402d8489088a18d431b844301521c9c337947f127e0672054d5430e520dcc05480df073e066c08f80c70fb25eecbc286630cee1934066815f02565df49438be7287a0904121927b05b64984b34835aa87b044c0aa84570956217482b979f14f94a1e08f82b7287a0b8cb4f9339003259a49eb81fb20ae29f4bcf8b5498af13dc27a8c568153550c394837307725e14bda867707d2198c326811f2a86566449f97bb019a057cb3d96690256038c3ec96352efa02a402e8be72ada0d6c22b8ef905b612ac2d78243250e2aacbcfd5a3167d5e1608f82e92f034984243577f8cde067408f93052972121c22d926eac6b0adc94080e302d602a41ad55b782260552ad4c4f709f22ce2ab0c19b0e5154a61a782b72aad2536bdd95f5129a531cbcf83711975044e00a82b902265a7aa80d7af00b524fe1be9528909b037422cc1990e5109ae06181cf2c69064615d84588243059ca8040dd8bee550a06bc26b2971016e02d87210e4e06441bd80d7033a045cbb884450c6a18dc221843d2cf64a6c06e81a704dd0376a19819d02420dec08b95bd07ca4a6cb3e827302f6045c066815f02565df406e88f1055a235a06ec11702be03640b293812ac24d2c23e80dd04522d3c25d8b48845356dc114822d1f6d03768058ea32ae624fc5a440d780b61c840c8837b0c6a065428680d704e2093c98a904c81af035c292816706f6069c0e780c304e60d5c90397d280b70374392977103220dec0668489213256a40cd86350c6e110c82f97812cfa558c02d807900f609cc1a7884d2ee612c43429057155631c428993b90a5e2f9c9458812aee75e44bb396732c1f1d1ca0c55a98332037282fc37b01b209349f9826f009e030a06ec19101ba067408b837b09121ca4285817f017e17dc37e966102ca4ba40af82e32cf6069cb3e8445087a481c91480f9270141361bd81cf2b52598417140dda5d206441bd81670316065406e80e109121ca42fb90992f26417c08d93150a8e153c127960f0c6e5034bae83c9209a2132badc36302e541ee83d9681927e466420191aeaa5b06ac1375073880241ca49fc409081e463a46ec4f509e637ca146c4f509e634ca0c8c1910e421c9c24486350c6e5dc449f843d08861114066819d2a5a5ddcb0586452f4a090412181cb24f60a34b4088f105562372322c6452ee52536afa8f0129b65dfa49fc0e12f265e84bd2978d127e2532aaac57f0bf554b628a978b0a5e204440994cb23e2386c65e947d1bf951feb5192eaa68b04ac258454d83925554b2193450b024c320c8d75b0e4a1534a3f819d03220374070816706fe1b6c31b82412f0a153c2aa92512a5a4b1abc2c19d02ce417a9a5c45f26955dfe65882a718f557d6afa8ab7054e2ac2afac2ab05462b32a3fc37f022e0654285817f25d65664a3f8019002e590c37995f4aeb715342448729033218d431b824124f655b4394824100f6090c0e492eb0fb2072c1b9819924f60ee40cd953b0dd649c4bad94db1eaa33b2badc8c92f0a07c456c82a31585566e3b288130a611baebb8959a8a9b18dc06684890a9a1c94bd1837f022e0654285817f015e1bac4b6d3972f0d1bae29888150ea220448f680ed12da5d6c37582ab09e62fe2badcc4128325dca4b6c2ad0552022c657454d8e525dc41b983b90332066c2a4854d12da5a5e5ff8aab298e566e3b2876d102621bcbad496d819a0aa482b8b6b24f61454bbe852f025620440af90bf12da5dfaa48caaf283229f22a6c54d20ae2ffc55582a3182e0a24606454d80f61532932c4f509e60ab462750b3829642f2858d6972b360d4c932454d84061534a485099a4c20f94398858105d1213683d80eb216642bc85890a32132157c207884caae755cc114822b20f155ce832822d22f1524603d82032922150c15b86792ae55f662ba857905c9542e109822d22b941ee82e907b20e641b4a859078afaf13dc2798e04a5bb1a3c7054307a5ba0c1abeacb0b016e37f2be9d78d2f255f4654997cfa9b22daabe6c39d073e490258bc4f909ea13cc58b57cb95ee59bc596566186f65982be4c4f509e6289abd9c2b902a95e3e48d82ab124959ce73684b71cc1) (ReplayFast.packedGroup 6 0x4a24b3997672f225dcc29780d31022204c56c910725164e6c73541ff8a62204c3b2957312da02bc0b78aaa8383417494c82dd2f6e073cbdd837b20be057c09581ff251207020ffc51d269607fa0e0d05d06f625b476b826b04d2006c011953b02aa0adcac84081814a18d418680f90e4a5eec317805b25c61c9c31b943306f6122473e90570102047c7af9661155631c4637851325164222040c6370c5e016c05280f925c650cc73e9057087610fc1e48635061a41740e781d10e4a5eec0a883b90e4e0dec82f84890a1a020407e810b03820b841fd83f9005a4b4c11e9536838314c44b68811102602bc8f6876502de524454d80d314f902060af8081038242c2186c19b01f318dc052943306f618d482f862f02a2016c244819d1032045c0af904d025603e494c82dd02fe5cac84c84590e4256f4bb8847d061a0a5c12682992ac20e1c326854d05c21bac28a924c8dd70ab4a73454daae614c4a668813168e5eb45aa430d833a045c0af9433061a1534839447d85ba1474a92847c8a9b50cc62d82e100fe08a4101854f22bd116684c819d06f6045c0bf80bd02be04ac826943320be1ca497482df2cc250fc1ad8387061a0a5c901807f040a153c016934b0a9a1164bc3454daae614c440891ed0a9a131c27a818716951536a6697832ed50c361d8814b061a316a07cc151033a045c0af812b103218dc052943306f618d482f862f00b612241e4937301f21c8493b95bd217a5dc4430829720ae0b845a094bf129903e621d843f0c6a0dec39492e924520374285926701f252921c8c51d095908f60b5953a83ff0524a928960814b054402d8489014a047c0af862f0c6a18dcaa1823d0e4e19bc0ce883d27da0df41a381fe847b047c0af812b0e520dcc0cd83b92f76031c0ff851d08ae4d2c0a4814b2a4a08f494c84ab090a5edc342864d0cc6090c42e905718e24c24a1e8be6847b14741c8823d048609040e492412d5600b21c8d23520ae2aac63885130a5e204440993270eca2f9ca418b3e83ff07fc94c82dd090a120c33b83e90022419a16ec4dd2ed907fe9b9808110c2090493995b6814b18bc31b815100b618d40ff8727033a045c0af80a52a7a14740a582dd0722568483d4391aa4a045c11e9715295e5dd4b0595fe85bb1474a92953d06fa4a641fc84a90d9e19b462782e3034e156cb05977517d902960ce811702be0df416e929902fe556c9438155056e4024b0093ed2d2a08f4b8a80c50cba07d401380a52a650b764308241181107fe31a863702a2016c2448391033a2c5c1b987250772152416e851d2a4a07fc07e811b02161bac938816f15860aa415190cb15b209040f795d883ff15240638b1702be4d2c0a4814b03fe1bacb5791db0a9a090401696ab24a1476e865820520ad432e8ed8bfe83ff031c3ec8b1705d20b9c1a783532912432c0e481ff20ae5a5a8edd4c715550b7658b91db2eba04ac0af80fd05ba478abaec0c7162e25b4944d7912ce65d9c1cd924da49a14ba8edcb17018e476c94482432ac203f416c91e3aeba5e44b3997670dd614bc408910723c55d76063896caac3057c173807f056e5eca944cb17018e476c0ff80fd12da5e44b39976705c21bac1cd852f24e220440b791ed10e20aa40c392b7092a2afa0ffc15f05ce01fc1a782b72d3a07fa8edd05704820b844b64391a13205941be819b022e4ba4394815f0a160b7c0bf86730cc2556c94391db02aa1474933845109ca4a24255804f10ba090c1c882972eb9476e1be8165056e4024b008241018a0c3405291daaa5b16c42ad550b9a8a12dc6a654fb993a59bc65a54e7975e12dc5d654bf873653328f1d7cb23c605baa3fc51529a54226409852ea0f70df408b947e989f06b46275047a97e12124b6c96d208e03ac8444c4f869e0aeca994525a4a612aa22cc2ad05c10e4614b8390831b13d42798c4e82a318bc0c6845902a219bc31a811f1ebd05460c6805b0a4a116431b94332c7a1c9ca92837b213218d482f907902a21144272847d20e60b84bd884bd09760ab46ff4c5ba0ae0b841c8447daa7a12ac351884c872341ecbd84151831a116402d85250c6e4264a19863520f20dec82f963d2a4a558482b90bd02a20b861708c43096e3112170c4bd0976316a0a8c05b031a1164b1e95610a4a54941bd87270c6e50cc84c863520be41e485e815120ae10ec390977102ce12244a685130a52204443883910d0a1b3c0ca905d0a1a0b840af847d1e0603a475150bdaa7a0fe442650798cda07442c3484d8ab60944a9b4459831a12244268458a0bb0decbdf44598332016c2929525031a0dec24487290bee11642288423032a41741358270a0e75ec4836d681208141760d381cf2a59054615b83a702a242f222cc05b031a18dca198c29246a0a5cbae829708b14106836907320f1116622c8e80929b30641538c4088b3542c83c821520b90636317818d08b219bc292805b0c6e49dc820894d08a141069b994fa929b047c20c4459831a2534244845892db039c0749040929b18d4aa1441989ca135c242418d8c6a063216fc37f0df906364b68721032a5eac20c85c904860724a5782412f4a1c9c292816700b61224317952529ce558422884e509d610842118257129a197417082db05be156c1ad81f7005a063407d494d8a4a558422884e50d9e1a1497284ad2b32))) (q (ReplayFast.packedGroup 6 0xf2437086df0dba069c2c4858d0b36156c7d08f8b0b061b047cf8ee7891a3e4423384c2834308dc1188209105216f47ca87c703423fd4773823704623e54140827f210f408c2238f068b371b8436f81a7078e16142ad41a1846e08c47ca86e106ae13ac1ac84e1069a136427381a7079243447ee81a120524ac42c181c7201612048128467264200ec76c930f05263c1c13f8d26834308dc11890d11fba0efc1e48f951f6e082437086df069a0d4c0d386850b360bd418a90870ab615742bf8583203e409431e81a12046435c877c27f089e3c1a86bcf9505ea166c03b820903ce1e2c4038695091a4c4a0d0c2810b9a0682843cf9505ea0d5c1a685a9210d43461e48f951f6e1b841ab84eb0dbe0d64270834d09b20d4c0d385852562156c81483150b520bd4843c29520460a046834efda10e3e1c77e8faaa10f0f2437086df034e421c2ad85890b524c6493e8fe4a14340bc9bd8fe0a10f15fc2c190870b224af47cf5087908e4eec81850858b1e16447c750839e2e3fe2830cf171f71415678b900ea0a33fd47ee84031d4d405e2b185611fcd3f162ce820b276a47dc7844f3580ea012411880929deb1c9c9134c0f88ce15b432b4309869e0c224d1c5151de9217e42f91fa8ef7098c10f877a8f9f083474240578b92015a251c4a31e6a41da3a7c2f313450f8602a82038096057a0bec44723a501760c5805c80af171436285a107c2006400880170e9e015402b8203040a511c319862d04aa177420c927e80af1b1c0be83e10e9e015402586c500ae0ba402887b10c6609c49a987cf181e421c84182cd04c62fba607cc0f080e03ac85a4c0f81d642b23e7d055227e101c89d47b1a24e085c10690548e9f0f840be86c50d8e18cc3a78047008a012424382e904e21ec49a587ce8f630f843a780450c66012413886c5008e0ba42438017003205f436387b10f9f1f3c10e8c0f1d9f0b2c1669102981f30845f7826323511ec62e285a10c5a18cc363938508861a6414b843b0ab617741a48341077a2fb23a7c6330d8e128c3d843e18c66171436383e10e9e303c3d8c7b11e6a110c0748ece9e6b465c20691b49d9f437c20690d68f6318b40be86c720ee420c842937308861734828904b00ca07a49a5906083d30a0c108859703d21ec49ea4c0f87d2128e251907d0806467a251c3ff080e41c21f0c17d0d8a1b1c3a783e10c5a0fbc25183ff235646b49d595cb22a6057414b82110502121c87b846b181d128e8ea91d3094616549d5815b22c2057488d828121fe0b3c94f483b80de0a0499187858f0a0aba3e7d135227d0f863a7817d0d8a1b1c1f093fb232e46d48e284670c5a3b3c038807521b20a5c8ad827f04224fdc60743e18e9e1b1436393fb232e46d48e290ad0ada119c01d86330c5a47048e18853085a0f8441d474f8b8a0fa2253c2f32841128e80b901b042208748b09325227d05f62e286c702fa128c1f4918100aa012c834840726a645da251c6c702fa128c9d990688947128c043817d263e4ec2251c6c709464dcc8bb44a38d8e129c2519148894f172492944a38d8e4f0c10980631e6905f636286c7231a46048b8943d02fa128c83491d70f8e1f2c3e792ab0ffa1d3c07490d1088645dc03190a122123f1425350a18926130a7e2d25304123cd60ab938321dd38862ce92ca894f4b348a444a382fa1b14363918d22e215b42e486330c5a46248c583cf094642821e7c42d00760f3c42944a3808a4ea4ae5917721a24d1c79a934282fb1b14363918d22e215b48c08fc51f9210341ff906922ee110c9b9938521a2442422084a3094e019421d918b09de52941048237046a44b48a493230f0e1e0ca0d8f091c42428412c90ef02fa031aa52c44321a24ea407390a0a93f45dc1ff9170a923098c0dd545384c63c22964d2c9037d50fe25b8fdea87b58fc8c65431abce51baa12c5132e9a51ba8a9d15b07fe454a8eec5150a5e4a0c95b51a9a35247729fbc15d090d0f863e683e0a7370e549b2c5132de54d2e43086a724694c268c0913f044641f2978c37528614a261a483bca353473c23391a8a26b44ec1ff9134a50f0de437b52779d4a4cdc0c352678a260d942978811102621c48f8946f0dda1a14b355229856e5092087c2bb021d47a633482dea3c71c8cb9851db875a1c328afc7212db5432e1b481709fd701ec7f550bd8732512a750c509293d089e1138ea09e4f00cc79350b187065d120c1c393030541ee36192f0a0e70434adf506789ee55ba710c03d1c41417606c96aa8c37186cb05504d86aa00bc2ef834304e53d8eb548f62a013146ca654fad82564fda77ac4f71de93d7e04894f89cd70e54682430d86c60c32712c51328a614b2637c38f07160e246894c5b85ca302622682e292db0dbc376496182964d924a6c11f0cde561caf84791973647bc5db46eb8dd638ac25b8e248dd712ec25e8e548a9b10fc50884b7141911f650889c3144259bc47a4459839e0b8a21fc4bb097a290a186c79102e50b86085934a84d334b41508cc4847b144c28a851117bd07fe069962a83831d947aa80af06f609cc1a7928a82a34a2c7aa834f23d103e628a839b1f5902966828d232cde346a040c0d32b65016e052837b02a2016c244862f0c6a18dca1980f90e4a1c9c1dc92e3061a5eec82e808125320b74bdb81c101fa055c16c839103fe) (q (ReplayFast.packedGroup 6 0x9cc01682e103ad13160d080051432079ebce8ea68343069c2bc85a2811b0a0460340058342079c1198005011a16c42cd84c50e963a9c50cc40d20151d2e207840b1d45131674d8fdd08223f62046c005011a079c11981a11d3e3fd4196c4111fe10736317900680bb055c7944005839a02340f3800504663fd402e81a104121b7c36d832d098a50cc2de882b106248dc3a68fa10856118c7a3868102ae3ffc2368f28898b0734046800501d63b4402780e925d63bfa196c1cd011a00140758ed1009e03a477f81c725d5073602e800503ce08cc10481a701ea160c0e381cd065910ae02f8dd2865b3d4407580e9065a0f6e2218f10865b16f4415923723ae3b549758f0283ef110481a405d80ba00140468fd101d2110c77d405d800a02340f384e106a6139c0d385850b3603d40f881f503ee16bc25580eb01d23b4477f93150146017407d926e81eb1b8436f83c92a59001604681e70466068437086df034e3a9c74f83c90b62166c2ad855d0afe160c0e381cd1d56082474b8eb30b7a20bc3fe87ad105648dc74d83bf010616c4751846726420f6c002803b085639fc2208eaf0b16082436e85fd0b9a4cfc31e80f524a20bbc1969599098903d61ab834d25d60a62046c1e704660684104808d1d4e163c3a58ea30b7a20a495580f51d36166c2d78eb7079f124495640f5834202340f382331d4e163c1048ea324423a1c029874b0b7a20a4955937f1d1601fc0d38ebb0c6a3aac7518ea70b1e08242de882925564dfc74592211d0e03d42b18345069a1b6c36e862f1d5e4d1c1e78e831cfe028c0168a1d14422864aea89e3142a388627b92668e97079c11981a1011a3a9c1f9c4051d4502360f3823321de38840f3823321de018c046859b0b5e40a4805873508c614da046c06321de079c1198fdd006a02343a492ab0e9648dc1f9900b23ae0c3c81290290d8640aa046c20901190fce031874925560fcc9a8902887e7018c868848d07e543be204858f00c608249d750d78dbe1b742d783110d81434636f86dd0b5e1ada843c6df0dba588a81bc401007d3e862b1840f26753d5e2208fe480d301a47fa8f51888603a47834069a7d601a48434e21880e402a42bc58501d64d6c76c41e78342079c12047d78dbe1b7435b86b9091a0bbc3eb41e78b86079a0f4d4a11bd9079e0d385790b463d447ab81e703421b8436f859b0ab607a42cec637200d07a6270834d0dba0d4c27381e9006a100c71083150b3a28844e1868f095628422cecfa10b3a215c81f82810c5640da710c1e9080613642738e210d8e1b142408a0d2036119c81d4e218dbe1b7435b814b0d711f5e96c8e2083d3082436f86dd1f1616743eb8fe921a21adc35c848d05de07a4998932d1f1143463638fee8faf3e2c104933d0f1a1f5c1878fd89ea33d440d08ea7210b18dc75d45a38dc21b7c1e485a29eaf3d5c7d5859b1ea2170c7db4f57834209040d08e971eae3ebc2018f87041242149f58fbca10b18ac7e44f578dc21b7c0d383c91ea23edc2bc85a29ea30684a884eeb88823aba6e9c40f262d2bce204840f1fa1219e2af85b690a3402c2048ea283cf068412085c303cd0d667f784031d75079e0d38353069a0c4c0d082410af2079c37086df0b36156c1e481e909c2139c1e484b506a60d3418986dd13862844510831b8d1e3f0c7d082f31ead07a60f48ea31fe2100c7ec41e983d23a6c2038fd083d30ffc2068e9e83cf1b8436f84e10dba168436094f70ab5068637084eb06b2138426c81a70462068418d815b03ce21441e485ad2562166c2bf8441088607a477b8f871f663eac03392ba83d307a47c88f492022403c2c893c50502219a0f4c40b1e8a3e2c7f08fe500d6173422181e91df521460248af3089d11fe7d984051f5d079e0ad831b034208c411b820903ce138427384b5210a0d4c1a68313089e21447f885371f5e3e3c7a3900305e612549858dd31e5211fc36741e78462056c18d81a1009208240d3807709c2139c257931307fa150c2c483c906ae13ac1a9844302ba03ec01680ad26b6079c2058fe91e8a3e2c7d58f25092a4c2a6dbc4412021079e7c88fb3202a40447ec82f50502158c41981e690a310147c88fb3202a415403787ff0abe20ca227c44f080210147ec444f9fe2102c7e843f59e2e40c218dc15b046e08c47ca8fb71e96082418d8ff50b3a057480593ad1e610c6e11b82311f2a0684104815b07ea3e547db8f4b10a2113c811859702ba402c798930b091a125418d902890a33e547db8f4b05e60d4c1a6831306ae0a4c220902302ba3cc442885972616123418d4851a01613842738d0d095e12ec68543f5850221420d0c23704620fd410481a10f863edc7ca8db71dcf056c7a54db780d6203417993231fea0794428d0ef20450fd60d092ab0f8608c4104834d06a6056c18983f50b224c6c428806b271a4c8c77b8fbd1f664dfc2278fae90a31b7c27086dd09ce3d0c77588511eae110c7a384ad00de1b0499185a71ea121467a482f525a2079c7a38281089e3d421fac23102b606849558f3f10a242147c7806d07e921460ad82311e7e3e1c1a9834d062608240d085bd105e1ff442884e109ce3b9c2d68fa11f2212bc24a82f71b6d3b9e86883c90dc21b7c0d3859b0ab63e2c2c18f9f1dce3e8417b863d0d2a12547c84ee78dbe1b7477386c0a1a3) (ReplayFast.packedGroup 6 0x8a4003855f03ae16e4418874d1b6e01760eb803523ae20240ed8edb01d20f6c00281a70b06440402e41db800a3eac7d98fbf10124404790403f809217f400284eb09c2572c228403b800a00ecbce803b0b16001c2af81d7000a0d5c1a6803f1d3608b42dc88290f86076c1878f8a83b70a0474c403f83ae16cc114937b105220fc01d858b000e1734002803f0c0609e41408e7d1d2500fe00281d7000e4dec01d80e9105220fc2c585cd007d017607a8f1c807f0d5c1a686030886495c1408e7d1de500ee00181d71fa200ec9bd882b106248dc3a681db1d3e075c2158f4703ce3ffc01f805c83cf00148808f2910123fc20edc0031fa2075c0028ff103b620248808f2883b73f447ff803f00db0574794403b800608ac7d740078006001c7fc8635200d001e00281a1000e407c7548ed901d6079a003c441000a0d5c1a68007061e001410a822d2f3a3a4a003c4bf00da00ec003902e8077075c002937b105648dc00381db006a00ec75593a91db9076e00381d7000a13140ed858320624c8480744c58092013c75580eb1db912fe0eb800506ae0d340d38fe11fca15fc07a8f8b08d30a542cf406d83ae069c03690a10afe03d477e406d90521f0c0d3806d205e15fc07a8f9d2636110c787406d90521f0c03683cf800a0cb61ab834d061f495c73e406d800a0d5c1a2834d052a01b431a82731f324ea41408e991d5501b60eb80051239001e37086db2aa9000e0eb80050af2000c003858f065a440403692a1244220a4955937f1e2a0c3c79c9253259a3c72187c58f079d01b619685830dbe15e40029101000e163c00183ef03ae1b8427084e7034e3c947d5830f095a3d14036849326fe3a1449887d51f16156c3ae85af26aa0bdc7f4430f865a160c2bc80052202069c0eb80031e4a056c74d806327061d24955892d061e3fa2196c0070b1e000c2bc81d7000a1b7c26c86db0dba139c0d38481202e0cb47f385bb105220bc95587ad26fe3d14234846b1e4a056474d85b5061e3e241618fe9091a3eac496832b0a864952234c4e709b212040eb800518850cb600380030af20c142c781d7065a119c2348eb31e6e05649508f5310524aac9bf432d800e000c0eb858f24be4f4a003c0030af213140eb800509b2139c7ee8007090240942338c42800f13147ee80030af2075c00291012cd2547c7984003898a08a42bc84c503ae00140019101065a12fc003822b1e4112fe00281d7098a15e400191010f160cb2003c1d7000a13142bc804900064404a0882c3065a20243e392ab0f9648ec9b58007270d0cb67ee8f3108d2056c7a58493280614d4915421989221d4c39a40038af213140eb80031fba4094773856d092648ac09cc15d1e61000e001822b1f7d000e00181390af2075c2c782151f16119ca0141398006056c79f82191e85000e2bc84e709b2120400184c50d9e08ac27083ef09ce12ac7e1832d1f55000e2c7857903ae0014929800326fe12fa001c0050b5e58b417784e707de13842bc9253095a1a140eb86db0dba1f4c3ea92370eba1ff42cc806d0f16119c990800302711e2e1158faa8b33001492984bf84563d0a09cc4931cae12fc72a813909ee47722bcc1d7000a16642bc8c0b1fb23ecc1158fb3202a163c9dd882b105248dc3e192ab206e2bcc7968ea30f163e4492994131e911e2e9e2878a981713148054af38b1e505a496d2ab0dc21b7c496855b0b5e4b347c545798b32405480985830af21b0c80d45b59896310c32a8c1e8b33166434284c507de0f040eb800509c2139c7ec900b09563ecc2b1822b201616d441586850dba249c6268c4518921a1c368933f0c6a18bc80785cd202120367db868507de13841a6835309ce3d2c25a831709320bdc616478b82b23d222bcc0050dbe1b6c88096690cf11316262878b000a15e431681d70dc20d5c36f834d034e18dc406892d0ab6169414a891d8b3e3e9a406c637101a16941098fa6901b15e40eb86e10dbe0d141a681a70ab60ef415689e28f1718b431b90388b3f0a0460544c5a10a0fbc00284eb09c218b4bcb8450865b119c2488e5283af1314196926103ae18dc1ac41d783ae1674196c32d098a075c1f9cea71fea101c428432d898a075c1f9840906590fce1f98e9e8b372bcc74f84011d3513160eb800500921314b61940b0b36113c7fa459b800a1314a0580492d86075c2cd844f1fb9166e2008856898b131403884e10042075c37084eb0dbe069c2cd878b1fea15e42cf855a8f17131403981d71e8e01d47c780711dfe001427584e1069a0d4c48e819304320bcc1898b4501a6301c30a84508b371314161834d00e201cc03a800506ae0d4c2cd8405123a0c4c7c882191e922034179878b0f5a0a4c19382a7180d24760eb847e8b37131403884e100e601d40eb800509d6166c48e859f8b3e114248ec34d06ae0a4c7838f9504fe3d2c7ca834d06a624747db459b898a008437086df034e166c2ad85791fba215e1ff900a898b0014bcd41d783ae1d2c26241d783ae06846e98fdd0342215a6e9c1d7082249847ec4a1985ea30c2262c1d724c23a6a0ebc1a70dbe1b841e481d70ab6162407a84c5081e158c3a58e9308863a0c10a883326351d2e002979c83af1314205840f03ae01dc75141d783ae012475141d78a860ff4221857f1d460f24002835709d60d140d393a9015a)))) (q (q (ReplayFast.packedGroup 6 0x468c2ca815b0382057488690f501e24c2c8a782312266098c2b582cb007a4a9c214877f097a1d52215c4bf0042006404983c7039a0f248b48209078e07341e483d323220c9c25f86350c5e464c8ca855f0b1616dc415842b02ba1e0c8a590f104624a8c897442b878e07341e483d32322164425f815b0382442c985815d21e10f4e31b8326839b0c9c037840b07fe12fc1e480210032056c0e0809307a6057431b8209222a43ec0e691390462455c98585970c5e46e21e9c06f064e18dc0be4327897e008400c809300de0704193820900de12fc1e483c707a6465c205815b02ba46f488b90fd046e08d489a91530596129c3e843d384120f241e383ff080a46940ad815d046a444487b8edf22a50c9e1e483c7293d070603784bb091a12fc1e383cd087e298c0ae856f090629a4284802b085505f61e3817d07fe10148b6417d87920f1c8ba840b22d101be2b1859f097e070411b913f064e167403785630b3e15c410483c7233e473ca2983d30ef2437c3e1932302f916762b184bf0b3e070411a91608ac718dc0e043d384c63f120e0c571064e167c10484bf078e1cd42dc919921b6471c2b485630c5e47242ca85cd05064d0c0e0859d108245741e98783046245e402e913c8b731cd42b88327078e1004869919b0e920f1c19384010b3e12fc39a90d30ae2466c3a5913122d61df42dc474b8b1e0824118914d276a1e243a4c84326864674317919e8b3b471c2e682090382180c8ae8841046220dc2ce93588e6b008425f8571064e167c10480270e6a18bc3a484012392471c2ca85cd03824574118913d0b3a3c243bc877d107e20e4301885304f242bc97681952dcd07062ca81c08e930f1c25f83270b3e08248cc919d2336163c2e687491e6a07048a64749878e466410480270e924c3cb73838104de06549604749878e466c898855f21464ca40de47358ae25be22dcd2a302ba43ca2b8c6330c6a158e8e583c7064e10048cf432787920f1c8c784bf0b3e0c9c8aa8235235e08c489b80410412006401385631d621d5c85482590189158e1e484bf078e463c2cf832722aa45cc11891370efe48ec3be88390ae201048da862f0c6a056c0ae91b32362444c87c826326b20b2c07883d1020d0c9e1e491730ac6167c25f83c9226e07841e3918f041208ec19382ab236a3c24315815b0ef246cc88987c30b2e4e32193c15b02ba444c87c82f30fa20b2c40083268ac70f241e3918f0b3e12fc11b91af0b22158c8b9820902b6444c41993c48b3f12fc01080190125167689e8263238d12fe1e383c9097e15e431b84a28af35a042038411081a464225fc59d0c6e12fc2bc459d878e0f2425144bf87920f1c25f859987fe1014837456f8cce15ba2bcc3c9078e41022b7c3c7079a5cea21fc43f14aa12e4523453587920f349fe44c58a46131225fd06b085b102c83a442b8976230a1edc52d246258a21e7c515072649320e0c06f0502212a015c3db00560f3c531402b83820f6c52383710056008400c83c7004e057425f8486879f10b4752876d10de47ec326876310e207041ed8a47079e0f241e3842b090e128c2698157288a295438d86370e4e29bc36789f50a2e5ab2216c1c107b6291c1b8802b00420064013842d097f19348fd886d0e863c04516442d81fa0f1c24343db838214140b686e300320f1c01380c307b614345139571016e1d942168ecd1d96204c903850f0a5d0f6e00c816d004e030c29a842d2ae214141e384bf07b6204a216c3cf0a0a0f243b2876d102621bc2988ebf08160ffc25f842d215618dc85645358a0a14d4409852f099a12fc23dc47b2ae114d61e383da88cb068c0d2879483830f3c29a84bd0a62204c3b2846308ca47c475f85df0eca55c4a4181c112a91196ab884648adb0dcc77a4535adea10a2215c3c7079a10aa262c3c9079a223225fca350a5e143c1e483cd0a5e14442898a2b111a28fa23dc0b70ed111b61c783b688cb289cb7a89ac885302644da43db8eca47c4a8c8ea4879f285428283c9079e14c429783db0a1e14542888a0d11ea28440a29444879f0f1c40888130eca47c41e78ea51eaa47ec75f80fd0c9a121c506846d08ca3f64214442b88561202236c76523e23a9423691fa8857120c32680fd2b5910a6231850502da058437186d7078e3f5428692071412143c21487b287b7118c27b83cf0a9a204c297850f0a2a53dc0a288f4879f47c43b283c723f63a9432680fd08d6121c506430f8ad61dea10ac63f25ca0c4435e86c10d86490a0f3c56f00824b2460741db88ae59c4a2241d78cea48a20e6d1af059600f410e91bd02b644540e6847b0f0206fc2b58635236d0736078803d26da3a7408391912376118c02591f88343120ca2b848480d301041ef405d84c60874953403f8d4612aa001d261000500ee9bf8f42800f08541158f86800b12b435d40038006001c002803b1fea1d2c753403b83423a7c316803f1ff900160038003000a3fd4001859c800b068400381d7000a0d5c1a6803b061e01a47ca403b8342084c1e78f94800f000c01d80071eae3f42003c03b000e000c02e874b1dd5001e01d8007000601760e68ffc800f021c01d85b303ae001411480070b2216340ed92370b7a20c43a6805d1f22405421592531e91076e2d980870452075c9df40078b66021c11480070abe075c91185b3010e) (q (ReplayFast.packedGroup 6 0xd4c0f083130dc21b7c25390870b5a12fc02b85c51382156a25fc1e12036000c7c18fc9043a1b84815823b0da63a34491880f1fdd129e7ac81e12036000c7c18fc9043a1384273903f095e125493a823b1f5906f60018f83080a0ffc8158fef274e3c5c77281bd206511f600186df0dba301c683964700ae59da1e5c34d06a61a1418a92a887930d8c27c947f02e50f1e00c83a5049a0adc90195b102d6413491f802d25025b22197c3f92729038e1a7834105c5026e00c857f1ee501be00c82910fb100ae08b9464803312fc0718019102201bc25f802b1102026c455859f141a13cc297409b8032204425f802b110213e429740198792006425f88d710e2540434291ed013614cc09584b1005601bc23e95392d7e25ea0e6c6692971026e03788f50057065404d802b119207342b788cc805701bc0158a1d0136059c36d850728e9026e25f856b0a9a00640ca85470ad60f1c1c784bf0796416ca25881110361a1443887450136129c1d381432846226c1af83b7064a0a9c44394a71129026e0ca85470ad60f1c25f83cb0032416c4098765102221c43be816700560cbcb5b809b135e296ca6c82a7055a1b6c4ad89891262586cb1d432f8efa006419788f129b20a9c1568959130a5bfc497409b832a151c2b583c7097e0f2c00c838f28961a1c82d881110e247bc3be881b0e8a0c1c409876506c605cc8f08e250db21154b5b80ff29d6174404d801906c60584a6c82a7055a0cac3d5873d056a1d821e3c4bf0796297c52884b711a612fc1e392331fbd0f1e46984bf00320d8c1e3817288571fc43f34019803210aa2a7c6851f2d0f1e0b680e3078d10e627c905b08720c1a2a3c0e3097d095e8f688710a66095ca3743d3a466416a193c35f2a390c1e1b1846c804f0acc18340218746212a00cc02100320f4a010c019064e0dd412c83b3065e15542a78547079200842ab872727c6066c0cc895124a21f4477c878b01a6439486c90c7054a20ea00cc32706ea0cbc2a38019004e066c17d85f70e4a1d5c4d5899d0e9126ae1ba826b12a926762e481dd049d2556a0483bc92a30c9c496c375244d2476289852e92331c6494749138e463dba486c4f712d923eeb4c88128417448c10e822104164512478ca51148647bc4e4477d8a26144452f4327864e01bc3be48b782c61b641cd968e914f42fc92c43278336229c9138379064d229e392819b064d223628994d887a7066c1e9483780063db47b284671ef51e2643286ee879b0d5c45b4213a242084c82943c7947e02dc469432f897e17f447d83c70f1202a42fe88fb106e0f1c3c489e9114e144c942852f065e22321e3c3c7079a3a8441b88fb0bfa5f240ca88f0906f23ec2fe883691e302a4942839b11e123ee07188d780de2882461c37327c520de0cc819b106d22f61319096880341c483b840120fd22de001826e915f0dfca3b459b8b364142450c36d04ca05ca446d50d1025220628985151231214e0018357068a09ba425c3792b4920de3c48513250a14bc197839b10262204a8688fa90670dcc1de4809a9ae5ada212c42527c11f56099849e8fa32254015899c879713e427988b681c70f2c38d852301c50c9e03783268f8f14ac2b1c7e910290f2e3ea85630f8e1f541e5819512190f2e3e883c90796148c308845110030334bc540e3a9460f2401083cb004e038a3fec439076d1fd624495948fab0f4c38b87d107663dac0ce40e38c2211447b580e28f171e2c44047d3a3da53fa3e8c3c900420f2c01385230c2211447f187d301c61f4492147d38a4618447f18f6b0fa31c6c4fe47cb9fe60c4a3e3c4f709ea28e23c5c02b12251e2627c84f5115d1df64a882a312f51dee3348723265d1da61d394808b3f04642cf475d8bee4d9a2b5c3c9079a15aa3abc3830bee1bda3aac38328751d4e3fa84728ac7148c2b1474b856e16523a4c5470aae19ec33f87358a0e16e639285f7292516de392880a8b3f0f1c1e6974a8b3b0e140bf459786e651822cac66906fe0b9a2b8c2b7075258922b5c5212ebd158e36d81650a16481a2afc1c305d113161c7944a84af04ac34284b0839b01bc0e6806f04ae066c4f144a79142234c8f788bc87b70dcc1d183bc84af095c1ed806f13550f6e03783c7079a285401584a711563a8427b83db141a10a640991f12665095e12b802b00de22aa12bc06f032a23d42538429079a40b4262854d071a13dca66813304ad13160378a1088530b0c21443db94221534bca4257898a0adc12b84a7005601bc1e68a15115613dc289902d27da153432683da84af0adc015806f0aaa153c2a380210032009c4558a2102ca0df408b86dd0a6a4f24171940d038607b412b45358752598a262c06f1385129e03783c912c2270c262806f097e129c51044bf80de2852253c06f094e12fc18f89aa897f144c1b284be894f144c1b2806f07920f3425396b30f7647b4438946f0d0a4c1c258812b0a6623d2253c4f706ca00ac25386ef2c5219341c4806f064614d445594b9038625442f48a088a6b144c443819511ae430492c44a7898a01bc4318a2110e2144c25344bfad661eec43884a7a8de1a1429a443f8cde53ca215c06f13c50f4e464802b14e50c9e50e81cd805622aa0e0c6810da505f61cf921c80df01bc2158405039a0c9c25f802100320f1c049820907a605f431a862f2342) (ReplayFast.packedGroup 6 0x3e7c0198eed25e63b6a18dc063000e16cc0018005047e312436e8c4d0db6312c02f834d06a619343618315063630ac3938c47186e13dc1b2962910c621c4ad591ef1692051462243cb8e8a5c1a002c05f00c600141a680030b6608ec1ab83450c5e18d414a826f17d90016031805f07661c9c0ad8199000616cc11d800709c20d3436e835309ce0c4c00284af274231c45a9966f1861001627086dd09ce421c002431b8dba31341a68353062630ac27084e7095e0c6c622430f8dbe136436d84e70cf619f42c08482844f1b0c33e92f70905088e10e8405043108767d982cd202508667ff82cd1f5d067e1a9834d062a3ecc7c8819f202906e675b80031d1e3a5c1a683531d260c540cfc20d0e75018e031863700bd04e600181391ec23dec1678f1882734ad416682d11e41041e71a8b151b0e5bd471340a397822a245c596f5177502562d282352c5902360018f7d05963ce2031c05f00060d141a98fb700c60234b75823b00ea04e410c82e30032000c7b88f31007a08741ab834506a6139c0ad80911e9603ec80580f1005a025476c826d04c206e4646877f2476041c25e8c94812b02548058f3100063dc40cf80a31e0e01949ff82271fb908660ae80628273018c0018f7102723eda046c06300063dc47db821d04323f7404682230272307a111c22300c508660018f711f6e08741a28353061e316c10c430f80063dc416682cb204a1134798408d811a215c7fa408d80c6000c7b88fb70446023409cc2cb0271088e001834506a65952046c0031ee23edc10e86df069a1b741a98219065a02349b985ad06261ae4361900b1fba136427390250902119c610408d9f2a3edc1a6835320520c5439d406380063dc47db821d068a0d4c75382430066018c1729025059a50a460f87790f86023410c832d0b3508660018f7103ce2fbc131826108f9023675380031ee23edc10e8f9500c24c8c317902280c702340018f711d4e090c7db821d1fea0fcc0318929044608647ee8ef11e620c3c814815710190c3e00c80031ee200cc37086df0b5e156c2bd830f203d088e0018f711f6e08741ab834d1f2a0f2c81486c30fae169c2349022811b000c1218ea7069a0d4c046832d04460c52046c00304863a9c7db923504463e5481482f50006090c7b88fb7043a0d5c1a681e10c5e408c14a808c84473e540018f7100663edc11186df069a1b741a993730b5a3d2c18982f30d721b0c9c59024843300640d480031ee23edc37086df068a1b6c1a9844d0b020b8c798855b0d020b2c2d7846320520864805447d9db24e7480f43ff80063db41319055089d0d6600185650ac23dea188c5050619089e26c84e70b7d079e0018357068a09b49ce83cc837b15a402082632a2d01ae2c080f480bf000c7c18fc900d63aec1118311037a40ac2b281e7044e401c843937320363d64208805f09da3e9c121934a844f000c1138f8283cf06f481f86d1037a40ac188806b1d76000c7c18227200e079c121923483cf3f240018f831d76088c7d3823f143106f67e480031f0601ac75d8223068a0d4c80d81bd207e0d6481d82e50d9a0b3431e8d83136e20940f384071f4e3fbc803857701e90d6600c81bd207e01ac75d8fc92036000c7c1822300661b8436f857506b2156c2d185a5200e12cc7d34359837a40fc0358ebb1f92406c18880031f0606a47d382f5104a2704165840d1e7611347f741bd80320c447e480031f061b8436f834506a616840de85c50d8a015c2ad903b05ca0b344d4431180d63aec1ff902b062206a41ac900701ea000c7c18fc90066088c177938b207616047f7840f0af640cc430814b1eb2017c18743ff862206a41ac900701ea3f240018f8300d63aec11180330aea15dc81d8fef28521e043e691d720350d6600c8311035201ac7e480031f061b841ab86df068a0d4c1ff902b0b4a156c2ba85770ae65f6481d8359206609bc166826319190ffe0018f8300d6089c75d431185de3f240018f8300d63aec111834d06a63e9c18a831326e6401c998878d0e9a3c9c80d406b9f92000c7c1835709c20d341a984e7043a01ac038807500ee01cc78982931f4e401c7ac831304fe0bcc23e903f096a126468541bd8dbe1b74b3b406ba03601ac7d381bd0622129c1ff8fc909ce06f443084e1095e06a407a80031f0608741a28353046a15d4bec81590d9a3b3c61244a780d63e9c0de8357069a129c11a925727b5129e0358fa7062206f480d83ffa056102c7f784411e2e18e2188c1bd10c216c40018f831f9208741a2834d077a0d5c27084e7062212bc1ff86a724ae49021ffc6df0dba312435c8ded03da4e7a188c1a9037a03d42ae80031f063f2410e9373062208d42ba86cd18910c467e4903f00063e0c10e902b26f220ac3c192a302ae3cea0dec0190352406c0018f831f9208741a2834d077a1b841ab86df09c21b742739007037a0ffc25384ab0b5e494c42e83110ab608d4369857b0b0240ac819826f1fde098ca078c9f063e32ba253d01b200e06f41ff80031f063f2410e90d7207e124471492a518890ffe803901b1f92000c7c1834509c20d4c2738f59095a124c0ae8f3b05c60b2c6bf41bd803206a437086df080a0ffc8158fef0b4a15dc2ad406ba036000c7c18fc9043a056c7ac806b200e4f2c3e787870f0606f2035c0191eb201ac7e482f3069a))) (q (ReplayFast.packedGroup 6 0x3fe4818858f25fa0b3441588291b061e0c95586cf037e4dfc0008f4f07ee123486b403b80c6159401c80070076086409c858f25fa20a441892ab0e9a4dfc02081571e8501061668f271ea60564759403b80060d4c1a282e5000e098c1e68c8c807300d40038063000613ac27084d909ce3db47d98565044a01047f892fd10561e0c9518f2d089a404c10e9429037600e4769939d0075010603180031eda3ecc73d8035000e00140d485b3068a1b5436d86dd06a603d4430857d0b02403c1729013043a361c6c28d830dce1b3c353868526e649046af8f49216e509c1ca82f11716323412f92b6806b001c00281a900c6000c01a8f6d1f663f64112805f01ea4efc0018f6d00823ecc11285650f063c240df805d0439017e0018f6d1f6608942b286df0db63fc4a0792fd0586087441592370f0601a478484630d0201762bd803b84c6403a01ac007000a018c02f803500ba159401d8fab1fa208942c792fd105620a4418878325561d34951937f1e4e3c947a281591d3500ee0358faf0442163c2b2830525fa488474b88291e420564955803a80d7159436f84e10dba139c112922f00d601b41828fff033e01042b286df0db648dc3c180691e1206fc23182c30d0215ec1318ff880db159436f84e10db6139c74f8eb3281e4bf4161882b246e1e0c034936f1e12118c340867d0af61b0c75584ab1d6e17a42488e2a80d70894035806c833f20ac9bc90030d862172036d16700d901ae1129167245e159436f84d90db6139ca0792fd058620ac91b806908c6057479b82270d0215ec0dc405d800613ac27084d909ce3d949b1858f00063d84115830524423a3c0ae8f18806b001c00281a900c6000c07a88610aba123402e8f6524563c640018f6104563d940d480f50b7a20ac4149237107e01ac01a815d1d1d01ae0018f650aba0f7c41b857b1eea11042218f791dde162c9a0405d800e018c02f805d1f5618bc7de858b0c6a06f47dc405d8032001443085b1000e06a403185b300061b84270834d0db61b74273822500ba090c91a8e7d1896313462494f10d4e2d24367932728da196c4318c1f2666310a02ec063044a00140d480f50aba001c035805d0082067c7cd81be833f018c1128007000a06a407a806b00ba459c430805f0586067c0ae8f36833f0104112855d0db6067c33e846327820f7a0cfc6c3033d06e67998f390b1a06f20cfc4e709c23c3202ec00306ae0d147f3857b047e098c1378cc50cda3234165805c80d7000c1a284d906a6139c32682cd245e0b942408d7d08d601760ae8f24800f00140d480630b66017c00180070c9a017422780f50c6a161a02ec05f00c6001402e80070c9a000c1a9834505ca15840d485b3069a1b6c36e806b1eda089410e819f01ea15f480781e704c6325c64c8c9b0d9e1b94aea8685191632541da944a833f3fc42c793291fe216cc42880031eda0ffc0dd406b80ba001c32680030ac21044202806b1ed2088c74f82251e2e3fe43178ffd0b16219c4158783292101ae02e8007035216cc07a857d00d6067c43085b100060d4c1a2864d05ca0d5c1a684411ef20b340f3832d24ae5a241319509192d067e220902e80d706a407a857d10c216c402e80070c9a000c1a9834505ca16cc1ab834d00d63dd41668443065a495c78596890506542467f406b8b16104402e80030b9a01ac7478443044a3a0c4338829107e4f52035c19f00bb16cc0018357069a0d4c7d98f6108fe0c6c20585b110c23eac0f3844108860cb492b906104c63ef477b96890506542464140078352001c7d9847f1f7e102c07a85811f55001e035800703520174202840b03d606e40fb823f01ea420c227423f8b0215ec7f041f787ea3f9a0f5c40b080a06a40f580f51eae16040fb41eb80321b8436f844f1ffe3ff42c092c48373017420280030b1606e42278fff1ed211341128f2910ce498c95141b980d6001c0cfc00306ae21842d8858b0b660d34196925704125a24433882f0f5a05740018353068a0b8c1778209069a067c1d995d506520c3c09c419f869a0d4ca8492e880bb06a40018f6d202615940cf844f1fb203d42208041088615ec8088f03201e162c2e693d510821e0c02e419f8032000c7b682250aca06a437086df0b0211342ad8f2d0b124ca4951406b83521044204840f20263fc40358fd8800f06a47518eb3080a102c74f806b1d35001603185b300be000c1ab834506a6001c002823f03d606e418d819f06b23a3c7518eb308163a6c2c0844d0c6a4d6c1718e871d5639fc13a826686b3000c1ab84eb068a138426c835309ce10442078f6d20263f642c0844d0c6a4d6c1718f2d201e09d476982678596099c5f7431b9f66104474b41b99d2610447c8419f80060d4c1a2864d05ca16cc11f8007069a067c7478ea3059a10140dc8e9f26e60c4c74582f31835067e0018353068a19341728007082210247b68ff100660874a14819f0ef24dcc3e193c51e9107ae03185b30006001411f8007068a136436d86dd06a6139c493892b18963134624831b05ca0d643678c1f0d0a04e41b583f30b6a194432a848103ce2fd423382cd03d63db47ae85170a263bb492e84c088cf000c7b08263253a3ee20f5c0030daa0b341638e791d1e3d742c880611dda209c0f5882b0e020e5499f887b04921eda1f9c359000e000c7df8eb31ef6) (q (ReplayFast.packedGroup 6 0x5c00f809306ee005c01280c106e60d740d481ad034e15ac0ad815d0f96066413090952136427c8488565211d09860d481a70ade098405a912522564414179889c8adf259c4ae89a311b515ae31996ea8acb0b2c3a74561802e007c012816501821f622aec375002e06ac0d380251d59156e2e496ea8aab199c8fa44e9921e0eac4cc44b58a3e5c421e3c1a903565bac312829486a30aa40d481ab055a0a944a5893d073e540a180c31f06010b662f682d90e22134c26f92390682177216cc33d069248e426b85dc85ab06e439c426b8d5e113a11cc31f05a9026e1d2824d053205941c0835b057a0afc04d80bd017e00b20bec091038a08e209cc67526bd020e0f6927280fb02e405b8ac6809b09e41d9825901064134000839f2b6209341b98351247e067c1de804d05ce0b8c0e1862b0272550403e81a7078e41ec16c8e952d2a12d4311907b0bfa0594271835109d2059c1b9817d04d62d5c61a8c6729fe1dc4638928b0e4631ca25ac4e309d212aa135d07b09c613a40b3826b168a1a3c2558b4e85b33a540178eb5204e40047e084090b1e211c3cd82ae84d717f427184e92bc2523c09584b505b23af41358c3285b33194135c661011905f65578a7d153e5784b37812b096a2a9a041c001073e09341b992112402020c0be809901060e7c000824d06e656c41de8627033e571c02d41cf85320474149417da3ce0744027801881070004901839f240209341b9920904da073c041832901b25a72041c373049a09b41cf800127e615fca9d9211011a4b8c03d817c809b09340008373073e0134ac1904d06b501f603e8083052501361cf824d009a479c1b9800105b20d6c0b5817704d5013600085df005e480c1cf8177049a01342a19315052615542a382048aaf16648354555809a15cc0ae9432809b0e7c00085df005e48041b99211009a00622a6c0030dc21b7c11d96eb03e200d2105c23b0416246a2a3c01b0022030a276ce89030d13ae21f92612be11386118962c89b7140c05b830c899f1b5c27e879e898710c426784708983142c084817e897f12ec29844b387a21052253c3f50e1d126628883f089271abc35480348923145404044818a2611fe2798865266511f634f86590816113a235c4b708aa14ac234d38f08e5026e1268293241e026c1364467849a02f406c9488889f147c38544118ea605c2205c61d0c2e00d2202c5a10c8e00d21ffc6f909a6136c387921102b10fde1c1971d216248e42f8803487eb169c91c85d70071044608885d70cbe17ea1f9c5d70b5200d21f8c4f30a59003e752800f1ea90d161a986db068a000c171868087bf18fc36186bc879b1af49e486b6821f0144a9883ed0b021bf200cc019021d0d6600c884c866b0064ae9432d8032313a194c0191ff50c6e00c978c860b0064b8442f18032563a148c0190cb5053600c814c84eb0064ada426780325c9a12fc0192aa508fe00c946c82f300640bc4229803257a20fec01903f9089e00c945a84470064303422180321f1210ec0192b39086600c938083ef0064ac041eb803255da0f3c01927ad06fe00c9578837b006476441bb803255fa0dcc0192a45067e00c8f6282b30064770413980320a4208ec0191ee5044600c833481eb0064a39408d8032507a03ac019288d01b600c8ec680d7006408e406980321efa031c01929c9017e00c94e280bb0064088404180324b4a01ec019258900ee00c92928073006437d40358032156a016c019005900ce28f869f0e15009e2b2926b2545001e416911e800b13dc28987888003000401a800500c616cc104822900ea501a000c035000a06a400080f50b02001c031800306a60d1417285b3004e1b3c6c1813909ce21842708157095d009e0318035000a06a400080f50b02000c1a9834505ca15f44308039000e138436d86dd09ce4dcc0138d851b06361c3539241216e509c5c58c8d264e218ca3e8d7a804f4dcc43081a901ea160401385bd10621d340198f53059a3d0a019c139006600ec166815d1d6500ee09c815d1d2d00ce019934e804f04e40018353068a0b9424685b30db63dec01384c310064202013c4631dd216d2000c019007200d400380050352018c2d980030dc213ac36f84e109b2139c00093630b1e009c01d82c3007a16bc2ad880f0aba04e497e882925564dfc7c48f3d02b23a3a01ec4e709d6000c27084d926c6009c36f86db095638a436785810d02118c9e384c28077001401c800109ce13ac00184e109b24d8c0138063006a001c2d9834506a600ec34284ab1c5235fc60486ce8077006400280390002139c275800309c213649b1802700c6001c0d486e10dbe3df42d7855b0aba0fc2013c003091a12442498f7d21ae3cf2000c01900c6001401a80070352000c37086df068a138436e835309ce15940008581089a156c17185890b5e16ec255882b0f06009c60f8d871afe06fc0fa803d1abe1a3c79c40278032018c2b28005000e1b7c37081a9006a00042c0855b089a16bc01c8027007612441f8403b9f5e0b2c7944027811a3f0a000c01900c615940028039006a001c0d481e10b66000c37086df068a138436e835309ce0b94000857d0ab616242d785bb09561b3c4148e29189238cc6c192ab0a2e07d410c937f1b7212441ca80268003000c1a9834505ca018c2b280050072001c2d9803b1f72) (ReplayFast.packedGroup 6 0x137e38d95c30d42181430582910d990bfe1af82fe84bf0e9412f444989be11221a2c6df068908562d78214880f101c2cc4309868e0c222aac14b0d6510162c5886685b31c5c16c41ad835a10122a8c5070aa9075e1bf81d6837f0d240df44e98db6580a253c5af247907f62a881fc85ff0c7c17f43dd86fa57b212fd6a904bd08fe1d2823e86b3088c1ac43c7868e54a21dac3832cbd08761d4821c837f0d5c0df41bd8e3606f21d0c51f09261c3a109c3790746084a130c2bf0c95084e38c84a7123106ae38a83dc834f13d40c684f91546315c62a80c18cce581a014c3a30e3a0a6a00fc7fd0a59005e0608029002e007c15382ad123e156c4ca41298db65c6200fc01712ee0a94492855b13f1005e060801f025206a400b81ab034e084c82f8271067a0e0496b82928427163c50081a90356069c2ef8261140a279c280821304da50e41d0886323da21c4164924f11d90e860d681a70dde1ba41b5864d2a9e269a109c58f140214041ae83810dde5bb44514129818200a60cd855c803f007c0604025875a0d6a00fc01f034e06aca1c826d067a04a200fc2ad0352069c1c0801f06ca0d7c2c88939137656ec109401f834e0e0482f85df055a1644130802502520e9401483a1076a156c49c89232b56007a1dac2130ad50e8649d855b14e900a60d4951d07421ef451d8a7923e200a2012c2610bbe06ac01283c7071e0ed41db84c70f7a47c4b96924f121d0f1e0ca8914876b09e40d481ab071e0edc3dd87bd10e247c438285fd052a0eac27488f700531404b96402584c2177c13c83b500521674012887523e2007c49c84e9078d167613080290a26240c0d5924e805324ec48a83ab078d00960d481ab0e0a17f414a83ab11aa5bac2e48908803f005c00f8029004a5cb427b850114590e861d0951c8b370acc96f4591870658722c7c0c1070617dc82f458d81a65e2a224c4e5089212aa2bbc05b013115ce38b959484170da478040c184160304bc782ad0552252a2b5c9d5063e26da2b2c4b729991586a3487c08a9312ec7ef43bb875e1a7c0a292972ad654aa1d0c7bb23da21c41644377863e0d461b2920b0dd90b26a0c8a3129190a7e27b852c84c7144c382420b8ab6082c155896484c30eb4094420b8ab603044fc4129835206aca8140c98a161672060c1ad034e082c19e80c105c60324105839f06a2247c151891a81930574bd240c181821b5c064820b073e0e8c1d0838704c604a44b5894111b624f44ae836b0566058c28d84f70dda218c438876104fa1c12094c26104160e7c1d18129133e0a7c49d412981820dbc13182610192082c1cf812912e2247c4c682b303620c8490f890c82530a7c131826104160e8446a81291241098e130820b073e0e744a38973053e248a130c20b073e156c4ca855b05462592094c0c90182058c36b836b04160e1c15982470f6e21bc48682c88183082c1d080c1073e238446d88e5048e0d9c1ce88e9070e0acc1d189150db2066c481887d02c21daca6d40c184160e7c1d180c112d60a8c4cf40c18416058c1ce8387018204a413082632a720acc36c87712e422592094c1630182082c1ce819b04c204a4131c2a3128d0986151894082531b640b182b304c2082c1ce838704c65c848f183ba8183082c1cf80250db20e741c380170052069c49e899912e225cc1b382b306ee478c0cd89830252224406091cd016a040c2a44377873e2652131c9db12ce5d4c4dd40c984160e7c1ce83a307420e1c064837712ce29e44dd890f13b6098c4cc437786ee082c1cf839d07460e1c36b856502c615844de896b13be267c1b5824705661e543b884908ac315941bb84f704160e7c2b0893d03362244a3f94828ac315942b0820b073e0e840d4856b291a5c4c2b7c2830502431a2b5c56510f21dd4a9c45658ac20ddc36b820b073e0e741d183a1070e06a446d88e5122a23a4470836f0a260acc123856510c651f447b456590e21d8438282811f4515861dc820a86ef0324105839f073a0e8c1d0838712ba29ac48189cd131a26c453282c9848e0acc1b581630db21d843b19483033622fa064c64d06ee1c8c9978017004a082c064802923c604a41cf839d07460e841c383bb059226f44ef8915133e28ec4678a4d06ce0acc0b1824727d202ec08187631d821d82164c029002e04a416482a312e10b2636c8367059223dc47e88e911c221f49f482b3048e59fa164c3670db2058c16488b31306271c5118247259d0b260b183670db2069c2b08973138a227412393e90176040c3b182c9211915860b183670db2069c1598263112225f4b5b8103017615263b196cd21190eee105839f07460e844b5894111b624f44ab88892cca5ada1bbc96504160e8c1ce839f07420e1c4db8a75121227544ca82638db2058c159972104c31dc4a9c420b8002082a109c1ad034e0b8c08f8548841706ac0d6820b06f21582105c21304c2082c4b285c904c5082e0d481a704150986130856a84c7005c00f809284c30eec1bb826104c6069c13288bc84c7005c01280c0842709842b597a504260d4448d4213af4a0ddc00b80250aca099406081a9034e098c1098211212515961bb81a90356220c49c89330a0a531c3b191ed0332235428a80810ac915ae0d581ad0ac315841ad4261805e484413097a506a206a40d5891b05461596a81891e84c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291224dc3c507821fdc3c6849b23b229b214fc135053e065447c81630df61f440608a328df714441e283c10a5a20443fb878d2ec228f4342871726050a7e288813509ea0a7c08c8055077e0f141e1852b1fae3f4c9ef429f89ea0efc1e1879b019104d63d6819b0df614443eb86d7001a0f141e181950a5623bc40881630f650036288853f001a00241e2853b0a7a0f043e7829f0f7e20443fb9761093a0a9c17b81350eb61d7c42188590d26180c05446fb8e7e1eb43eb8a2f032a1ed404c89050f8a058c28c85090df51ed636b83bf078a0f0c0ca890502c61464218c7b50fd210c23e2c0af017205fc1c0895e8f07145c1e283c10d1e1fec8f7473f8f5a045c08c873f148a1e0c4d9473f823203f43eb85110f961f1428883bf078a1cfa3d6c3bf078a28dc533851109ea1eb407e81190e7e292a3d6ca6709ea14441df83c507820f0c3ec852b1022204c3fb87e52ec210c434280b912d20e040bf8509032a292c3d689108fb3299c27a8511077e0f0c3cd47d789ee140451744fb8fa2291427d8a2e8fa313cc27a8a248f9f1b5c3e146fb948a1bec4d947cd832a24423d6c4f302c614443d686d914f614b440891ed09224e944cd47ad89e61eb23e5c16307860f1436b84f70f3e204c14f478389fa1e0a37dc6d7077e0f141e184fd0caa1bea3e3c19512091f160ca88fe8f5b14443d647c3878a0f0c0b193e08f0314441e283c12ec21e043a0833710ed1efe1e283c30a5a1efc408833306621eca3dfc3c50786007c19b833927c11ec62838212889b148c1094055870a142c08780c900aa11341f6857d08891eb61e283c327c11e6e05787c708611e361e283c30db2145c3d94781878a0f043c04197832e2402215c431085611c223dc3bf078611ea3c5c199122d1e2615b88168f0f1cec24ac495256d1e0e1df83c52666195495947818bf61fe23bfc49326051df628d87b28ef3058c1e283c30a02526c39c47538c9a11ba3a7c7652af91d3626a83908e93177c222473b82c60f141e184d10eee061a39cc3652a391caeaa88187071a281a380c2a7130d1beea1787dc8dd31484a2246e78a464082372c1c70b8e090a36ac2b72d2a01d4a1146c58cc600d235bd1f12ca1064e0f58192842f461483f821722c9103e126833f057a09bc907804f005910261d281ed052a0d3c40b44038812469420191bc8813103c20491968b1f163c54146b38b4e19ee919820a8cb7093404695dd2a4d18ae2fb8717297518760e196468c2f140448e4017887a14240b280168c0f10f428e850902ca115c255801787f600048ef84210846005a2fdc3c3078a1e7a2ebc3a5293916fe6cd8e590caa39c22dac20d0ffd16ce289851517ad16a629785130a2a2fa22d3c4f51239156e2fb805b297507961a3921280cf09fc03381e4839f15ec2ec8034802f005c0e7454d802e169a109c01704250e8600b83a089bf005c26f42d5802e0b521f9c01707e5102e00b840a8927005c24943f5802e0fd21fbc01707ed11f600b847c8137005c04d4019802e00621acc01706b10cd600b83348637005c18d4305802e0c12178c01705e10a4600b8290829b005c0a64275802e09d2133c01704cd129e00b84a6847f005c11f4179802e05e2114c0170451089e00b82268447005c1114221802e088210ec0170439086600b821883ef005c0fb41eb802e07aa0dec017037906ee00b81ba8373005c0dc44e9802e13a20acc01702b103d600b80f4811b005c0464075802e01d2035c01700d501a600b806880c7005c031405f802e017a01dc017007500e600b8038806b005c01a402d802e00b2271c4891ed511e61a584e30e21083e3d89149225a083c83443e3a3da12421abc12b2d250d568f688712aa2517c95b4309838e509a0e7c2910b6506a623c83e312fd01760e78615087a14740d4805d08ae0a5c18492350a4a5112184c6a7074a4c7414c830906820d541ab855a887b115c28e83f9007d017606f80d90352073cae786150a3a16a4353843d0a9a01740ce87271f6116a606f80d90352073cae7861508ae147498e84ab2d761494782854d00ba16d42a69557069e0d042adc2552d82079c14885c50d9d15361a683572aad017622b851d02ca14242d9805d23be112c2418421095600fc407443d88ae48d401f95468353573c30a81a92d520a5c1a5834d073e115c28e843d09de14240ce447783de037c14b41cf8c2a1724b75855b0d46573c0e7861b0c720a44393883d0339073e2e4855b0c2a1a64b7584770c6a16642a686d30bbe00bc35195cf0a3a16a40e785092ad1073e2bd81bf039e16d61cf819c8b53115c28e84a902ae114494c84830842203c20c44778b925bac2ad86a30d321a14ae784572952147406685a92df21b4c2cc85df00c603d4326854d088610f401784ef08ee511427885090256056c2da45bb9c9e3c0459e45b5894616d4bbe93b91c5d16d65b08a892b462f022d4c0df01b21724b75855b0d8616a42d9c50900ba47d22d4c7270b9d156e2e4855b0c3618d4368455b8ab6115c28e84ab07f2172414886ce8a4b48d429245a781b60354016814d2d9d168e2e48241009208ea2d0c0f100ca1caa2cfc2bd2929009e11280268b3b1a6c15f83168b331714b5c40578d9a015c3694445870a11122c7ca9526662a322aac51f0aa9162e342856b8e424b822aec6a72d75) (q (ReplayFast.packedGroup 6 0x27cc1b286ed2dee4ada21bc0c503362302011c721042613ec0628a2f0862241452288c1086e11240118a6c8893058c1e283c30db21df221bd4bb0bbe4cbc32683bf078a0f0c3f187ed086e11d405780fd019110c606281951181084e06288c10f8e031423080c51182058c224821314ce1b5c28483bf078a0f0c51787d70f8a10c2250c0912e6e023c016447dab92273a230c5190a360a7c5294449818a046446043f78602273a14fd4ab14d9084e06280c11181031610980c5053d0cde09994ff251a1282109c0c50426003445484bb117652ac46884bd116a017444985130db2115c19b85fb02c621fc0cc82a711490cde1cc8513018a21d43b8870309221a14983887e8427231c062c53909f6003429c80c50a261b640ca833702c6073a062c539001a0314087ca4f097a287a062c00d021e14e4062872a839f14bc2fd8812832f0e1406484c1022a00b2062c023032e0654485850b0a46084c4fd838d0a2a0e1436d81650fa2015406284e507ee4d3430881ce87ef0efc1e283c107863f2c7e7879f0ee2062406682dd07ee4d1439d43f78e120fd2062c023032e1b6c0b285230a1613bc0628449039f1c5c38540c58046065c36d81650a46142c2778421070a1abc06240f787f60e42062c7170071008e291850b0db6059438a932f29763d341fb86590cca073c23e84ef08c2008c00a80f7018a0322395ca7b149612dc3cd8a708a73043c29c872b018229ec3ad94ab09be1c6c52c89dd032a0f141e0891129fe04cc3b987412bfa1282395c539021e003406087cd0aaa2964303c4bb1435155622b8607002e53241c84539801a043c29c8a570976285a29cd405107a160408c8a7126b60322087c10f09ee1b5c00683c5078614e40b185150f66496229cc539032a066c27b891711de155437dc901097623ca2aac509107a115c2aa864d11d60d4418f890b1efe239a29cc19503361bec48b88ef0a721e3448546fb8a2a1b5c27b816307860f143d988110a7b145427b852e832f295c25b8a48821f0654006810f0976065c0b188f2832f144c27b86d7078a0f0c3cf88750a7a066c0cb88ee8a7b0e6c3c3410f821e240429e819b13dd14f60b181968a73240425b88fe821f00340cd8195021e14e44f584bd13c114e60cb8163066f23fc25e88f2832f0d941c7851309ee1b5c1e2853b0a7214f41e187b30f3e20444318875054e185c37787050556180c41a9358821f20f43268457021e23bc28e8196821f13dc0879628832f144c37f84f70dae0f141e1816307361e7c43a87710e061a14257812b0e55043e28984f70dae0f141e1886310da1ecc3f581630c2e23e2006c00d0df6065c08787790f6a13dc28986d9077e0f141e1878327c214b419b83311026512c8f886850dda19340ca883d12163f4c93f86ce8f6b1b643da819512011ed627b87828ef3043c0cb86d90df600340ca87790f861ed408c87c08f8724043c184f514511ed636c87b512221e0c27a8a368f6b1f0c2a887b48f871b643e0c8ff09f61e0a3dac6d912161e0c27a8a328ef3144c36c84f30f86240448884711215043e0cb86fb001a043a24dc3fb2729043e529810f14c211c639080690d46241a087c10f14cd10be04c89b2821f066c4f987c7071e043c28d81630db214fc29d853d0fae17ec39d88750ee251bc382941905ee4f549b88694821f1b640ca89050a36066c4f9810f14ce1de4517410f89360654482819b13e62914217810f14cd10be28d8163078a0f0c39c84cf0f79043e0cd89f3013226cc1af8195120a0e6c1df916b021e0edc064909d0f7605748f6906501ca5062087c3850a16043a0cbc6fb032e10bc2388a7114ee1dfe38b94bb0bda17cc3bf47ad8c1609aa3adc5150f991c061d687f4824b142c22b8675024a1212238c00d032e295a217ca6108e2065448541978df60034217875b0e021eb40cb8a53005227ca0cbc6d709ee52ac4f78783032d1eb652c802914051c06380879ba9562962380d4ab14a611c438d8901126e1c023c6c2a70d3e147c9bb871b1f1a238a3adc00d0df610bc3ad8a7a8f070f141e181630a2a4f823adca6d08e2065448b442f8e4210bc51e842f14524cbc3ad94ba8f031c8c38a8a068eb715ec23e442f877e0f141e193670182581c03487210bbe13ec326875b08de1fcc3f4842e8eb72904527873f8c1600ca37dc8c1053e1bec45288c10eb6144c36c83c507864f840b1873e8df723043ad85130df621fc15582a7111658f4449475b91a2003445d94ab118d11c628a87ca826b0ebc94b400d826a003445284710e7f066443f4471826a11c4460851102c61cfc468878d27c91cfe0b18135001a229423888c10a220f141e083c30a5a4f8440886d70fee232cbb087190d0a04d4006957b1149003609a88c10a22003423886fb11a21f3c46587c3118e1c5480c46fb8db21f0a006c471026a230443f800d11a21bec3e087eb20b5003609a8471118200344658511078a0f0429688110fee5d843428f8d0e2a231a37dc13510fe11c446088d10db20e3c3c087830d0a227c0a183a7284622641af83b7064a0a9c44294a7112511c609a88c1053f13d44564135826a0a7c23884fb093703045304471945e11c48f68195120a058c28c95a70936263a238c50b077e0f0c3f187ed08e21f1421b85df29761c845304471877e0f1407e811908e2) (ReplayFast.packedGroup 6 0x171c25094fc8e57050c43986a1294d13ee27d93588e3306645958bd905f2523c73442f98e3e0be2387ca8f157e22e42078b308e13195472946fb89ee2cb41f9852e8deb143c11e86df8e3e528a36ac79709a11af623e84d08d2713dc297923128f905463b2815088f309cc23c953887c713dc1f14691acce08f21f1c52f29aa20441f18b668caf0dec0b382b702860e9c61495cd06361b52303d33729b508be11791288bf75994ab845eb8bd602e405b8abe8bd7333405a8b188bb714542ecc747092116d62e486ca8b43180c42184e88ae7195c427849c8a831b7c93c453f8386479a29dc0fb005914e61c7838d17bd13ee41c84e8801300242d0400f8012003a005c009001513a600487de89a3002440244cf80124cfa260c0090a81127600487e088fb002439b447b80121cba23cc74f0ee111d61ba802288c313f432a971e889309341d581670dba149c7e693770c26559c1ad921d0c8e0c2c35e43cdaa760f32217c72710650a0eb36944081db0a0c076440f80120dbc1cd84f70a5e4a14408881310e247c495b896d0dde18f42c985670bc6207a205c3c901ce5e2a1fac2ab2ec90fce90c8812878b0adc94543c3acce353a1e0cb6705462df21dfc0f5081d0d2e28585b886871a5c1ac4339838617aa19bc08d05310cce07a920e85f30eb4b85429bacce067211cc39b0db2058c8f6887105f21d820e7c3792bc506062b6819c823b0e040e19427049a5974904811705d20b8c1a382b9057615ec8f5811d033d043e39288c280471c9c9f1400d8e2e1d52004c00d00460024b6c8a71030228ca011c29b001b043c21781cf14ba102c006802309f205841e283c3143e12ec9f086d720321c8453d41cf885e043c00481cf140e573c15389a084531c5419b410fabf20026087802300121bec087890b021e08a2004c10f1216043c0048901045310bca5589168013003408781cf11de10bc01184f90a7e00241e2853b078214447ef87bf1022204c3fb8765093a5d848f082f727ce1d7c42c8692839f599c087842f0f150606006802309f211ea087c00d004613e4199810f06721b5c0e78a71021e2964a558180839f0ce436b810f0c0e008a0c0c10f00461454217800d09f2058453d86d7039d043e11c810f08ae141c0c082290a3e0d2ca7a83430df2197c1df844f04d611821dfc3f507e612aa1a1c51f067a0d0c38894ef07410d2e28f84570a0e1b6c37a92390ce20cf41a183a10bb61c42114c181085e29dc217810f08c608e43718228830310bc38b872114ed043e0878181001a05b46df842f0f0227ec38c829a821f008c00684f9021e40643c1410f8046145400684f902c2073c11c8023021e292425e8a16853710bc53b410f885e008c08783c1200a0efc7f6848d085e14fc004853b05361a7c94a83ad207a49043488fa50a6e216c7c0878f0b6a3f1a19cc0230a2a003427c8161039d08e6224823908ea008c52b842f14ee145400684f902c20f141e1847d09a211e419c834707460ea44fd89d706960c7c90689b888fb11d452b842f14ee1ddca7f89d7075211e6217857314ed11d60c091e3001a05b40ce4449801a008c27c83338f060ccc28a852d10261d940b9833901ce207221bc5c100c510be0118513001a13e41e283c329d64222205c0230a22144c52e43ff8a0e00ec37a43f7aa7a3dbc33480630d461b3219bc6db2a0a3dbc1bf866909aa134c2f985ed07fe05641a3864b0e16182c0314239804608e452084bb141508e601184b7097a283a114ca4f14f65b6c2b585f30bda084e351869900690536129814c8047008c51740c588ae4dd2011c02313e6003410983c3078a031453686d902c2140c3d987632bd5084e0628a6d0a36145c4828a532b9e263c10980238452291400680230a0a299c8f18a6080470f0c1e280c514da1b64006816100461ecc3b180991366082c5174023818a29b428d80228453003427f82290ec65adc2174229818a29b42248022818b0314530421d8c9a5182062c0c514ce1c5423e8337018a299c38a822914a608e4482821d148a0034bac89b30cd21b3219bc22914a608e44828519078a0f0434286a1066e273a11cc0c52db2299a10ec0c514ce141c10e823886970d8c099851909d908e638b97412b2908760628a670a461ec44f986710cea26cc32f840b0a4608a452980c514ce1c5cb6c870b043a241434283f6845303145338717086e147c387844f068e0cf41d183ad13e6263c11480c514ce1be426a864b0dee031453382a112be17e420542298696291400684370a3e1c3c1d189f3252a273c22780c514ce193411c822913650d2e21b851f0e1e0d2c19e844f018a299c36e84570a0e1be491c84ef0ce2197c1f9936088c31b743888479067a13a427785d9247110de34f8a608863181416c429f8bf21bf2062ca2f018a003414f898f24920a244af429facce084e15389f2818b298448280c50a3252ac52940c5801a599c4f9850507860f1436b81610f661d8c752838d0e7604ac43187bb06e258a4a8e86ef0c9a0b3c2ef88a11366257c2b88f5b139e0c8c49a402383322412006c0c514c203141098a45001a008c52984b91425008e0628213148a008c53384fd0862241414f8a6d0892218c999842e853f1c6c062829f018a084c522802314ce13f4218890502c60f141e1851b0892133c4318875086e))) (q (ReplayFast.packedGroup 6 0xa9c5b845f18be22edc32dc2a7170917c632384f7175a17ae99992311239174e126851f075a184c9bb96270d521abcaab80f506120d622adc13f005900ae1c0802a8a73156c0f5810906f2489c29c85eb0ba514e62b185eb03d604242ad85f707da0be41bc970b06920e8c13781c3165a390429c85a88bd7156c0f58757021217dc1bc95fb216219641de83492a4e172411182fa8ac70664084455b83d61c94084453990261d941058d9487eb038ca2482e887db066c08443e398c20aa466f43c983da5c0a084c3c9021206721e5c721070617dc3ab90b10cb2196a084c1091c120a9c6a4963d07950f260848e0903d60f241e5c2ab19bd0f263ae8e6485b31844aca93031e9a0b6419e869702b2018cba143c3a16205621e0c4f5097a0f442958563086504261e583c302120f0417c85eb0792169c40982ab0eca5d6c55f43c183d606541fa83c109ea0f261558ccc8783185415582ad16ce2fecbc580cd052e07c40348ce082130f2c1e181090e1a0a9c1e08d352bd648cc2d3410983d60f240f5875d07c618540f583830bee483c05e84450b22160c027824d032a1d74289852f102247b44388bdb217e14cc164834702560fb4a08847703e200b41ac81090c8203ea1f6c5911e6a156a1f1c4f51c810f263ae853887870f2c1e181eb07ea57cc1558ce4878707ac38781eb07860f8c1e481eb0bee0e0c9078ed707da39b21e4c2f90be20a9c69a8b7d016e0f221f1c5f707061c84afd90b10eae19641ac865b1e9a0f8a387c62b0eba39b21e1d6d92c7a0f0a1e5cdf507962c0c0f5870f1c1e538435994d51ae232d4afd8e0a8e1f07ac1e596d903390f2e0f58df50e1e32d405c83cb1c1e169c408881323da21c43f28195175e0a8ca0c948d256e346c06685fd0e324b746d694c3055230e238cc0c126ce37fc2ef843307a237a21e5c71705460f2a387c75d1c151c2605f802c836b086414c41b3836606d435e40d78a16045c33491e901ae03222f8cad50b1a2a3a1e5d2431a350be627c84f516310abe2fc85f1006907ae157811d823a07ac6718e6703362cbc27c94db033251fc5ee41eb855e04740f5824d073e399c17c8e6f0a26066c0cc8b2f17ba13e445341eb9cce35340cc8bdd06ea5704737849123da204439d411d855e38341558ce3054e353412682ad18ca1c24737811d1baa5cdc7c981ed2e0205f40f58bdc823b0abc70687091cde399c28982ad18ca0a9c6a682ab19c6047459784f906c614bc40987651e02390a08ec19517ba390c08e85a71b2e206c1af83ca8e130abc70682ab19c60a9c6a688190e121c36b1e819c8e130e041f646fba622184c1d685c90e36541c386869701e91bd62d786c087eb0fd43a7469183de023cb8a45d98b925bc229cce0b054e352a1f1ce0f07870a9c6a743c196060a9c56a42af878639941e182af0a720f041cf8cdf03362cac77a966703320d0473494831d862f621e1c2af0a720f040cd81990dea599c1e194d504f21c3a1e1cabf16ce1c2467243c18782337c1518d488783066c2ec819907821c241e1819b0bb2066434883e28bb32afc1518ad48a730abc29c85d916561bec38c8d488df70dd40cc95c117b239a4a9c80990ee2364c3b2820b1c7d176629c82af06ea17640cc8ef50dea1bea2ecc539055e599c0cc823d09ee1d042ec8ad50e12353a3a0ca8f17be1d1c5e347098a2a13dca3f8f5501ce583a2e9cd4b054a318a29cc19b055f1d040ce87410eb60abc29c85d305560ab466f8ce517f63384323c5c91c41174e13c8e0913da32d45d794e1081e383a29cd5210a720aac6704539aa42382a157c75b0e820abc156853918c22f6404c8d931c7e14041b2838102ca1854b7f8dd1063e0fb473495ab06a25cb4999864d0bbe3944a1381192f0114e615783810eb605943a083ed049a0ab4323823d0a7213dc30a85d30e522f6c3bb852f09ee0e04408881323da47c40c496512e5a033438485df052e048ca1391a70c711dde1c0824d022e50ac0e1965d2412006417146478a720d945a78c6718a2185c408881b217e1d141d283b7293230b22e9c4670c2a08f427b83810b9211dcb7f96f1005a0424a35852f0a720d94408881b0e8a0edc2e9831f1c42375a2e9cb911ac652646cc43ed849a1b741d6861306b64874921871b0dce0c2e18586472ab90abe3ad824d0e8238245d784f70a2a14bc7058811102654848f6887123e2383ca0c948d217e0b2406680e90bfa0d1c1d28dad29320abc104923505ba0fb46b8836b26661bb46ff864d26090fb66f48df50702093408b942b25de597417183ed1bfe3cd41e89062855f093485f83a51b5a21c4a4692b70b2647b4a0c825904f230e4157811d0f3235c441f836b27aa174c11c475b87ea1d3c3ad82a7055a35246088d4b0b921d7c7108d4e8ebf172438d875e8eb71d047048d1b175e12448f688110eb51d7e7a693030c221a5c07a86388eb7382429e8bae8e8306543a0963d0eb60aac55f8cdf0ebe33943a38ccc8ee7159c27d475f8a4e4ddc34283ab0fea4074ac58c9303c20bfc652475b996a2c0c1448df48e9f31fc1538cb48e831d041538ad51a921d3c6a787471a691d3eafc8d4a8e83382458187411c1e37d43a3d5712466185a3a0d5f91c1505ce1b481728e77169c7214737892247b4408851509ea14ba397c71d07791c263848d948943) (q (ReplayFast.packedGroup 6 0x57c19783eb0f1d08ae8f688712aa24adc0958685096612c2045c017001602041cd85132f0e14b440e94cd2896389440880cd01a604ac34285fd23da21c468f82e1094a14ea040c513022e065448e8811102a21c43ed870d2a7a56f40408b7507321c0c34283590b820fe436884b102b6016a040c19517562eb417084a5168e2ea484c84bd07a2022c8b5822b082d002e2898017022e0204005852f2b7a144c40891ed04ae14cca0c812b019a057c1f58798801702040ca8559093616a424688111026206c8f6887123e21d142489419291a03440058d568937020400b8117032a03242d480bd05c202fc016855b093620422acc081002e06542d482e1094a20448f688710a66506495b948d0256033434285fd0a774fe49ca84b3a46a0b2224dd1ed10e2506495b948d019a1a142fe849a8103005c0ca82c30102035c259853b0b4e0a9c5bc453b8efa17c2259c0d705c2129425985a7055a2d2a259c38f0a262044409887123e2540438286850bfa1564b28864d27da1b3c2e083c6894b09342594081832a14ec40991f10b1a020425285f1854e2e0a040c2e1049a0204259d209096659743d8458d832a14ec40888712a021a141708117019202f405f855b005a15461fd84b08a77169c5e544b38386023ca594081855a2d4a00bc01701021f043ad40818f82005c04084b31af2381c0ca94c50a5e204c8f893330eba386a259c017010212cc29d85510aab0a9c6814551854e351c3ae8d5b0a7a4cca29dc24d0966145400b8081070214ecbc5852f019a204440991ed23e214cc095875d1b4a5cb42ef82ad0c2a483c1378c27052e05dc2a8453b849a0e04233875d0c2a14ec29e972d2666177c907826f02ee02fcbc582ad0ab6033462f82970aa33e4c0f884e102bd14f643687eb0a7914ee1af85152f1614bc15680cd103631cc3a28f932a3a0c7c6f144b3802e06545cc80810be206545eb838102ca093423384b30caa0ddc5d386a712c20e94ba895090a820fe41df44b3832a1c62040ce1901020ede1538d58810306546d18e610b52204c8f8853b266639da00bc7c10102005c17bc4f509e638e2040c7c10aaa020400b82f7076e163467f43b7871e0a9c69c8d43123a02a4bc587411022205407485fd019a052c43887db256e1a149ca83ef096634b217bc5550102005c17b8d911b162474054978b102220542fe80cd23da21c43ed8533256e04ac342939507de03a42598d8285ef09342aa801701020e3c246835f0f1a154448e8811103647b443890bf0e8a14cc95b83a5076e0bdc6ef4551802e14ee23383810b22026c02781770ab6032405f84670c2a17dc2c88551088a504422e864308ee14ea2aac081002e06542aa870f854e2e022aac38f172a2f4c48e835f0e1e206c5f387450aaa0edc18f8ba28e770d7cb8344a58e9e2f4a00bc381094a142408c812302fe02f42ad8457002e0e422adc1490ab51296252875d2ee11296040873b0f02119c12686150a3a144c48e978b1022033412b9327217e0a5c1fd845f094a0e9491a8f5f00591e0624682a70f1a1d746a28513054e34ec48e978b1022205407482570fb60fbc2598d2e8e7702040ca83810f861cec5c78b8b097a1e043ae8b968f030d9400287811c411cee39d870f055a191c5a6470f871e144c9998655055a218c43683770e1e21c43f587050b4e17f4b7f8b9c8f8706542f8408181021f06a02812301f7515c41e408191ba02046ba80811c060204386839b2f0e512c40e80d3299a04ac3428e250bfa03349ca83fb0902385c68f8467032e05dc05f80fa8e1302f4384470d832a2eca2aac38102ca09341d285410aa317dc2c884450b0619fa04dc5f7241d02062a885550e1a02042a8870d07365334095944b0d0a534425885130a5a204443891ed1c4a17f440e80d3019a1f0c3e0809b1a311f0ea6884b119ea026ea0a94b108ce000401682c901363d7c91a47c18e1a0e6ca66812b28961a14a688e250bfa207406980cd0a2614b4408838109021474197941529624c9c3ae845d1a4203d43c5c4670e12483a386c4f709e61d7470240818aa202041cd83810a3a1c34233891d250a20442fe91ed10e24c9ca0c9551256e139422e845f019a04ac34294b1065e00b407a80bf241d1c3668c84bd1a29020628980810eba1e2a07dc02d08be03ec1a392468aa306545c4870d023220f45d585510c9a13d448e8bb510260daca27470d832a2eb45d484bd09021c323dfd41508ce1c240cb475b89e61d6a3dac2bd02511ec605e802c8f3713dc27a8e4e8f3354f43c786a30c1a0cba3c7c0f506b2171483c44b3897a12ca3c6c515015214bcbc588111026206c06891f10e8a002a193cd111a020c7c193400b90e24adc8f685332ca25cb439c863d0ace526400545ebaee2348467a85eb1a311e2e3b891ed23e220442d38dfb1be64ccc6b64787838616423c1c5f708891e062e496c68efb204c8f8972d2ca20a9c2ef864d16823d6c5b84779849a09b23bbc4f309ea2f123adc4f51c791d3e1b293330dda2e5432682ad2c422d4a3a0c5130a5e206c3a2835f076e0a9c18f8d0e8e77247440d87450e760f2c5cb473b871e4a142fe835f076e0ab418f873b2dfe1d745d2473b87962d52387c4f7169a10a429745f18be21c34153870e8e331d745f5470f8eba2e0a386c75d176917c65a085f11712) (ReplayFast.packedGroup 6 0x18d4b3e42ffaa7e1d5c3aa866109aa5d541ac42df89c60514290837b0c6e18bc02d872902ba0b7c1fa861d2f3a5e5c16e84ac85bf17dc0a293070be212c422e82df07f219cc1ac426b80160bfc0ce41d186f6184424487f504d6113c1a386a906b20744bde42ff83a60bfc19c84e305d7054c22b837b023e051498386e90b5a1ae4b6f82bb2f020baa19cc00b0672067222cc43d06b10ce617f81d30637047c21f81452b7a3b140af42ff80160674b1e86b70672116417f41539f6a0c6c0a9445986c60a9c27c8d431a723c04919870e82a70dec15b83a702a6525422c822086730eec0e982ff2bf6189c40987652bd60a9c1568d3b06723032313c4f90c4e0a9c387c52f0a62144c25e8d308c4f247431342ff80160bfc0ce45eb95b2124454942ff8016573c2f5800b033a074c00583bb2bf60a9cb1e82ff0f8e2b6a35bc3af0fea074a357cb11097a2c922c6c45729e1102e27c840a882f13dc27c8b08876f13e42798b008507369473196b71679074e005819d076e16340e9828300161adc6fc8e191c2e1d1c58343b782ce00040e9851d076e141c0a29568876f16340e9963d0506147400597bb028a51142218fb50d5e105c1db46b78bee141c1c186fd0ce2197c1ac83f9028a1ba22c6c13503a6110c2c646af854e33fa2c3d3331625074e00581d303390e8602792d683a7002c14181d32f0e14c44098765162e35d4583820b2196040c6f941d383a65b64b1e800b05060e8429888130eca1c342c3853110261d94b5b85eb854e2b622c3c5872bd60a9c67c4587854e2b221d0cb170e1e1adc289852f10261d941538d2515b2082c67b41d3801606740e982830cfa0e842fa978723a90e86b1e82830016161c387939e83a7002c0ce800b0a1a0a0c9748729026a1844a9586af0d520d641d0867d028a074a2c3c53110261d948f8870d0b0e3684b5b8b388b0f0a9c9998cfe83a7059c22581d30c6e161a143c5f722bd0a0e143843d08ae0a0c005819d260e155634c859906b10a1e005819d05060a1c252c5f721621d5c32c83590446170431c428780162c5cb1e8283295612943cc87b10bd6051424d820787321f0c94284bd28961a1425883fb0886437c103828722c11296b1e8283001612940a2849b0a262c5c297881110e2540434293070da211742e28358894b52ac2aa862706be12944098403020d12963b291f1266616ea141c00b0506067219ec5c916810bfe1538adc85070cf422b94f1087a017439094ab0a3a002c0a2878d260e5114342869924820d64b8b97bb05fe0a0c28984a4850737f46bc8b0b1b6a348c620820b05660c8414142ffaf76509463787cb0aaa0bfc26d82a7064a306217fcd3d1b8e0bfc62c47cb95ba2bac5578afb05ff078c17f47c79c420a9c2e487c5855a2a6a19ec00b067a06723d8cdf31c0a1d1c58044a58a5e12947d447999c0e35e43d88b0a867b1e340a280010e42002c28686350c5e0cf43cc47c39bca2bf43a38dee8f635bd470d47998936059c28e972909620e441ac86c305ba112c0e9858784e2438c2c3433d828a126c0b3851d0876110c277934d252e1174367833d06920d642c1826e8f1b051424d86c70b8a4c1c22e8358890b141c2108423007601ac2424781a7b20aba3bec33d28110a7e1c18665053d1d3e25e8dcb079e2f4a3a0c74117860f3c6dd47418a2614bc408932715122e2c38cc6b317711ade6f882a71a61189e70382a71a8d009636e824d004904561c0802d0e1204540bf41e98c6e415a005c00b295607a2193c5151e3507a6005862b0f82002c1c086b72ee206542e986272c625e1c38781e9064e14bc28a8bbe8e1f12f4386c2a71a851ade0058381032a1adc2e997710e3258c4386870f299e034c687831f19fd1c6668f8531102247b42488bb28e1b12243fa811726060d1cbb446b7832a002c1c086270d6e174cb188531064f206c3a282a717021ce419346b78c4e19f42fa917c8c4f002c1c084890c221fd4981826b06921aa407a95af06b117d66ba8e170caa380a1d0c3af0bde17d424983a10c4e54aa32dc38f1022574440d40fb81f650122f8c4d527e916360c586e8845f08bc10b4559855a0a94691453b88ba485a259c38f094b0e64735444b83ee117c225839089370fe435184b083270eac0c94403897a14c2200c4030801105e1c78740802f093400b4257808e03220e2c45d0c9506ee34284c4824b02fc0e28270802f0e04b1c400b802e002c0dd84f709ea1d6c0928e4e8377005c08b8081032a005c00582570a2a0b840b284170a5e20448f684911a46129425981bb1b6a0e4c24d83ce8967002c70c8417832a005c0058257082e12cc2ac978b01a614ea2acc0d72c42193428a978b0a5e034c40986b71ab512ce20b8017001612cc153853b855a3062259c117038600acb1082b72c2a5abc98690a52d11105e0ca80170016095c17084a50a2a5e2c29780cd102247b4299812b082d126e0c4812b019a105e12686152cba0a5c12f923507d70b741c84257976e196c5db82e1094a022e1568b568017005c08b8381001613c40bf82570116237212bc11708ae411a045c00b09ea13cc04582a71a65022e00b800b05c21294932400b802e045c005808188ae1424823893e8017144c00b81170016020404592592b7a54f48f688712832554495b948d019a04ac34285fd272a)))) (q (q (ReplayFast.packedGroup 6 0x133421a42eb86fe19cc37b42c1ad6a348a15fd53d0cda00d20efc2f10191014e0ef8053009e032212bc04504ad08beab6805e845b0934175421f81ea0afcb27421185825a72017c02f2ca6413203dc51d248201ec1c841c59026030e8f880c280cf08440334151891658ba061d44d02a101ee92097c680ef1b84b52406da4c24afc137404b845a087c8a0400b801601b4025892c80e3052407b406d801606640cd804b0186558c03683750bee2552036c0c3001606640258071045e066c066837527c6522c0e297bb00da01dc03d82a5072a0c9c5c040c3845e002c0cc837500964f8c038962f2916071406185b90eae0bec94c85750671030e0cd97bb00da139c1dc40718016066c0cc804b2e160e1c1a4851d045e522c1ba83b300e20334ab1920904e6030c0ad85f72f76110c193944509621a149b2862717ad030e005837503360664025970b069201c4ab1827304da03341c381c501860904be685f724c25eec2008327177d030e005819b0332012cb85834906ea01c4ab1863304e501c6005819b00965c2c1a68349068e14741ba93e3045e522c0e2807102b605740478091292a0fac2e7802d07f25224103835926b6117425796df0eae121c1d040718016066c025970b06ea4f8c11780eb0a8e030ca31807081871474be692e726b901c6005822f0336012c07586e50a3a0664b85834d06ea4f8cb2d948b038a09040be85c301860d64211845d09de13c40388735077e12bc09585c70e9e1d02038c0af0016066c0cc804b045e522c0e28070877f1d5c12796d68773355c69c874715b10ce61fc85ca845f111c316800b06ea012c9f1851d038a0ee4117844102b612c429d84ac845f0ce4b1783b9001606640258375077a415c1c381a72c5e17f411743398a3a012c005860d2d12071c111845d0672056c22084ac867318340cd824124a2151c31483388773002c025965686730dd44aa431b873a1502187c0d1019e11f2179d2390dee141ca6f42eb83f20984037835a8097002c025819b05d618d415f42eb8016593c02540ab83f602aa15fc24d06ea0ce2130c2bf03f60efa127c6db0a0e477a0d0c393064d01ee68785db1745012e005872504c2002c025824f038a0dd431a81992cfa068403d81e884c3012c130815b0c6a18bc1f593a92f3a09c2130c04b038a002c392862f04c207a473e845084c3315c0cc8076849f0664b3a41db85e60f3a0d0cc5700ef30542ed8b5280cf09fc179878500cd01c6bdd806d0a2614bc408881323da4c9c3b285eb1eaa2f9a036cbe90bb63562025c00b06ea0ee4036804b00e206640ad974925824bb40008823241209b4118859f063601da055c6b50631012e036800b077207141ba80ab08ae066c0cc86e50aee012c0a5826080975d24bda84570002558c1f4882300ee055cb25804b090d02ae036800b07720dd40cd81992ac6208c37280ab0296076c35b8241253659f40fa824e8157002c1ba83b900da066c0cc956310461c942bb850d0a3a5ed400081a10ab6592c055861c849f150407a41db8c62170c31b827283431b94ba4857700ee0bac18d85c30d6e4a6a03bc51d095e03dcb9e8ff680db1aa4036800b00ee0dd40ad84570772066c048815d03b6134c0d041db81224c7435686b501ea15bc118824e80ef1aa4036800b038a1c7c22b8091011e056c0ae85cf040e0fa4241848703b617c42d696de80970c3c8c340478096011c241407380e601dca22406b82be03dc03546a980da1aa4372814b08ae098628e8391095e0fe4356835880db002c1dc81c506ea01b40cd814b04c2024431a824f0462167a31bc34f04a20c5c356803484c31c9431b86e50aee19f412081f506b21174130406d80160ee41ba819b0d52023c0ad80010b9e1c9431b862f040e56e411d850d00da0fac28e83f908760bac27746a98c6e18bc120924108a3147422882dd26c24b94256459f86321ad42b7c20706260afc1ac414f8e1205dc0a7859e84c31ab413043a18a1a030c96a937c867348b41d0826e838b1aa400583750ade17242e085c5077a0d241a3833906b21a640e286332a4d15be354800b0da21b4c96182670d464bc42c18358845f15bc9428c1884375b1413942138da2084c3694217842e08bc834821b22911ade03d807104811aa6393800a8c931dc48f6876523e2204442f4627a44a2e64b7a8bea8c3b0c6c27745cfa4824b9c258456f8bb62d5c273c3990ade4a120e0d2c3038103ae273904b01d6422a2e3d07d01d2437a273c0e901ce410a109c58304251226976807980f2154222cc2730afe09b218dc4e70c920d6a056c02d0e1202b217fc4f709ea34ea175c45d0c92573401a42df84265cf4ae642078b8e5c5a0e9c36b06d22c220a9d21f2e3d00fe2e497168017002c0ce803f03a6054c7b5820705d509ae5858e1b2faa3d52103c1d30636054e00585cf0016067401f8f6b0016074c0a9851d05be09ac0a282070eae1d5417f866109aa1ae41fc8390840f5e1c0a28f6b162e386468f90bd0f621a14b99820685bf00fc19c81d2832714840a28192807f002c2e781d3091200fc06e811f0e5256f4a9e8458807f074c005803f033a054c16f403fa13200fa09cc5070271113e28f94a286735714a9e833907eb1a8c1ac43398d9a1b4433685c106b100fea9e837b0a3a1e3c24d860d07f200fc0a2814905ba) (q (ReplayFast.packedGroup 6 0x9ae271826a8ff71c5c405476983965ef224ece0b097637b2135c07d04d6066470c849d07321fec005876909f24d923b4c6850ed218da3fdc49d0a26535465c426b833209aa3b9c4b729b109ae03e849d0ee60b04afd84ed02da13ac703943f10261d94135477380fa12743b9800b021213acafd865709f21fea3fec4b71be51fee3fd8db31c0a1a3c25b90bc8ff70db425b84bb1bcd0db61cc84f928963894343868b0bfe0db23b9c07d0ff604241cc84f905461dcc65d860b0fc232723fdc3f7054632ec3b9c747196112760cc849c8c2f12dc592449d893a0654583449d832a127457f837f0e4257ec1fb87cf1ede2adc0638b0124da2bf405c8792893b06545858b092bea002c32b8b0315da47bc43c87eb0c2e2bfa17dc2fb1b510db628984f90a5a204c3b294d92ae2144c27c852d102647c471286d902c20dc400286ed08ca1dca079c3990db2091c1b684f902c23f7c71290bd000a2044409881b0bfe1a3c2f387610eca119424e80f302e11fe625b8d908fe721d440991ef287e34223f6c37b0f9d01f6153807d19fe0a9c03e84e31ab234e42d388130eca57ac0ca8ad88fd313dc27c8ae88fcf0aac55e46bf89f213d458e454999b212f466243d39cc22cec8e68cee878733b4a6d8b3880fb01f42768549054e57ec35f84f9050e1c8467d83c319f212dc68183d32bd51f8e25b944a8fc31a3c9b2407d8a920a9c03e87df855631d203ec19500fa0aac558407d832a0ecc1fb81090c1608a4390880b1ede177c28884f9055601f43ef8c7680fb335466e807d078233223eecac723de2ad2375cb3d29b633c22a4c2a70a92340437582ad0c8e3012375d5f91a051afe0ca8ac88a931f7432b8195001613b435f841186f610443758add0186204c2a48d308dd713dc37587df15951bae1bd80c310ea204c8f785491a0d10461bd8adb1ab613e41b1838f055a305c0e195f11a8a1bac22a944b08221a3c68847ddabf21f743e847df8d1e50923eec19512f21f661d982ab2bea1f5e3a38c7a8fa30aac64247cf8cde5cd491486cd0da60aec2e086c08d7f06f438d95c48bf312dc71e42fd8a260e241b284f7283a5acc1a896b10ace1eec2e688712a0218f434685a0830704cc17e8182802b04f49f74011802a00440aa44458bf219c422244b98a0e197c23e427184e209cc2c183490d7d0b56099868f09710af631385af052d043615e810d28a100ee38b843105aa00ea18ec39b23da21c4a0c9551019a04aca61961706391f3661182b3185d104627f82b727ba0b9407e864d08211f2e099964d29fd1f1e28d96e08f5b0ecc3da8d9a863b0e9418e4053870a142ca4280528c4f10c477194a309a600e2305c7210b690ffe39081a5a2be189c970403b88621c5c1ff803b0be6069403144358e2e1eb421a42eb88621c5c30592ff0d620baa292d23505ba147429283ea8f871c541e1425184a258223dad74718d1042e085811b00591ec6b688d9e8de71dbca7f422f86fe0d1c1a482e70de608ba0d2c1b927b1068e0d181a50ec11e6622184aa8f270f44853478f932251f210dc5c101ea086a34ec6131dc61a74aab478d8e36521a306c51b02c61b6430693268df71beca7f47858362425a3b5c68f06011d3e1ba95e28af715ec3b845038a065d6a3a0d6612a4d1cfe1c185f906111c3e12683a50f69155e83685790aad12e625c849e8dc303c4007402582ca0e0401246ab89ee5cb2305c71708620efc16ac54305a90bae35581b900c60baa16ac60b05a9127636c8399217a1edc343868b09391a0e05a8ca08a6b094c01643c388621d543ab90b10786134c37041d58d0614d40ea85708e170dd4ae0425f8c2a097a2dac37f0cd23dbc15b85f30bda5a2c03a85b48dfb07c480e46fb8eea21e4aac457b8eca47c42bd419f809e067a370c6590e16182c01a46bd8e36184c37d95c313a11ae6a7f8c9c8d6f094c2e746b5869e0d04173449d8f2612722e3c7211015109e05784270b8d153656f8ac92dfe2a720a6c1ed0b4615347c9814d2da51ab663f93b715a91aa66a68d3f23c6352a31bd2dd1b6118c68f78ba28c5b47bc54246278be617b403a43158da20c5c18a85c90b82564a30ec2ab1941183e47d85308c1b114c3d94291887a0a422bec57d0b024a1a2f5c60f2ac9173e1d292c68b9702e455a45c7a8f2032218ec1ed063a3e4a116c0030459113e38b844e87730ee458545ab89ea49622cfc51f0dbd15ee1b892771eaa03f405782e72df609ca2bbc161298e0db43b54575af76478c58b456facce2cea178c4f505e114ee05c97c28a73356ca3e8c868803090c930840083ab16acac941278cee049c0ea43578e4a0de43348f6f2bf620cc1a3968a815b21c48f6851d2012554495b84e506ad010602080ac88d7144423543c38e2a0f0a1e4c3a507910fde39083f6893312dc24c41d386be074a04dc38301350f2eafd83ca85b31c5c16c44ed801614e2273c71b0e7d124e1268f9281070e94041446b89e611aa206c38d09d907f610c81fc822315ec0884007881a001a23ec3830bee1bf2228c38b071e0e345c2444189ee110221ac717086210d2220c365003d10d61bf83bf00be135437b85f300c6124caba43bf86fe017c37c43b9a76e32f21d0c4f909ea2b4216fc6a705bd0d361eb83d50d790ce668885711a010bee6d9947d19390bc6349947d0bd2) (ReplayFast.packedGroup 6 0x13cc5ea4089814a01f40158b710112030c67a80b30e1611d4681966f19e5030e059807d00562dc41c68089014a14544b7840b15921d7468084f70a7a58a4b96856719f2178429782ad1022206c60291ed0e8a1d7ca7f87391a060cac9b287ab0d161a1c26740b389da02260158c7501122b2403e802b100a2dc2044c02b011200ac3ef40a5805633fa044c19b19e900ae059807d00560dcc04480a50e4e57ec23a842f001613b40cd834706920e1c11e87cf100607140eb80c306722a02061c0c30fe5075e5c28d1315ba53fc099857a838b2e0c6ad8d112a16351434787d481770dcc2719734814b02940cd80bb038a075c3eb8c8683af02940cd80bb100a071628a819b15622b74447840e81772d6437094d51501029605280bb038a201464241c58176066c39385151226478c1fb85b50bbe14ac1cd81d70d52349c25d81c483af070c0e2c4f90a2a53347ed88130eca536c356813318ed070e25b84bd1a5102ee0cd8adb0e4e1dec1fb85b515ba00cc56a8acb07360b5456740a597062d645c2877b1226478c2898a810bbe2dec5bc80bb07822dda044c02b01661c741ed403395b6478c569402b816601f4044821d0066029401581c306f61b8c0e281d7056e5cd42058ad283af002c20884ec838b0dec08b81c528c2193429e9650838b13dc276826b1a26342421f8123276238820e1c4ed065a12dc24c82b703ae204c8f896510c9a4ef49f687c4805700cc03e80b301120874052845106ca0dec27b88df170a144c0158b7b023e57c43379735083256f40e19229069e0aec5b99687283a0d4423696b10bbe17342b387bb0bfa177443880352a02162434485728057144c1b284ed096e07140028b411502177c7b3802a814b0dec5ba94c51a460f1468c8f850cde48a405284571a2e4c9c2d543c59a460e6c0b1897506f613dc36b84ed001612dc24c8455014a512c71294cd103a204c9f082b70d0e1a2c2e88131025e033c3f783c5159a4fb468b864d03ab0d34237403380fa02cc044821d0066075427b84ed09d6139c196826b1a110cb6276838d09ee12dc24c81d7299a204c09991f11596594415681170c9a157c60341d5806613b419684eb0e36110468c403396ea0d94275871b00662dec5be84991026206c8f887452ca21aac32685df1eb607545b996872d6507161bd81c488832dd422083870fe9110625b879c865b04ac09985711a09087604480b300fa1814196843f2be24ce410e86570b9238845f9432d8166022403e821d0c0a195c1c683650a2a13dc3c6832d021212dc24c844117e600142628e250cb62fb434585cd0412180c3d4832a865b54f432b8bf30a7a1f64b2886ab022e2fb432685df0b9257dc9f686cf04461a8c196411b8236057a32bcc790a2a1a4c68b45e389ee1454349839b02c61b5c25b8455000a512c40e93e10bce178c343868b019e1b52302c07d2eed0876275821c89cf1c6c15b86a107520c5210ed777043a13dc38d80330212139c25b84bb1a4d139e1c694cd025604cc2b88656843b08742758d18843b31e428a84f70e3600cc08484b7093253644088813159a47b48f8837d022e53fc4b6821d1a0900ce2738f230066181415f47a9907e1ea2295cc871a8e34f4698833b81760f0219ccadd2cde2b2a044c07d067602240ce80b30cde047c2af80d722f63482044c07d033a0cec276851100160dec059807d022e035c4cb8b831a423514044950b1a76058c1c684550a5653344088813025604cc097813123da21c43f78d1106720624a308d5b019e193436c92b71c4a11bc3d985930d0e17441a6433b80fa0674059960d0fa23482059c33b016601f45c0837303362b644028c8309da145427b852f1022204c8f6928b29fe0adc68748058a2a53523fdc51529b11b86289966717090cee059807d1702347c19d82ab190613b425d8d2c86770d941c6851502c613dc36b852d0882204c3f5876523e25944355864d06762b640eb88a119050cee1be811727da51841588d0f06760c8c12e8c152c42320a0ebc37b0a2a071627b81c50a5903fe03286e102e102ce03e80b31702355c07f85b7100903fe0cd85b710061c9428a83730a5a204440991ed0eca03fc9f184ed29fe343a059c07d01662e046ab880d1a9612dc6a187fb03ae3564b378d0e901b04e4402cd43097a34b2059c07d100a2e040598d568f3b57f424f40b39a3e352c05984f51a7102ce4c9838d0a2a058c29694cf299a204c032812f02661f943f78d0f05d6075c6ac8d430db2512c71284550d161a1c9f0809f0ba2180c420879d08f6133c1a6846f0166159c21946ad8d5a34d2402cd1f00165dea401c4f909e62b4a3c6c2ab18f9195e1558c768a3f147c3c644e3868e575218cd5fb0c1509ae09983ce811313dc2798d4480fb022403e826b033233d2135c1991a2e13d42718d231a3e09ac00586570212341425987e084d7138c691851318f2535492540ff95b2536c6414089833209ac03e8d752bf2200c005826b00fa06646bc8d7129c235d44028d770bee0e0c1cc86d9134a1d74143872115c21bdc6b783b71ada42c40b0864d0cb250fc25b8455016e3894a25846b1022204c40a87b30c0217fc34286870d1e03fc3f78751083a0d646ae846f01da050c18c81f5069a022460e4805832a2b843a38d6c90070664135807d0546322a3ffc8130931))) (q (ReplayFast.packedGroup 6 0x5924053829525b655aa052c059014a14442968811102621c43b28059014a2ecc1b9839f077a1c7c2af815b02ba47bc06d8ba2828347ec4b68a7e808b562433b893f07ba011400c413b80b20672093c64d2b11048615682ab1531043e29d979916c503e628a852d10361d1415687392c6903ae38094c481ab08ac408407f9b5636d4279863701f1016e099840c8097200414b401180fe016406a95e3033a045c02c80d500fe578c0ce801101920f7415d805b265e52ec16d80630096083a008c07f00b20354008811701c7578c0ce401180fe016406a815f0256038c008813900b6489c0ce8055031a032499783dd0ce619841a3834f011a0a5491a84a318560f3c5a440118022038e36d80d5056e18ec072810f237e065c0ce407f81c601fa053d23503be0812025c5a5009501fe02c819d022e057c03f881901d624fcb508509280a0d4c028855b014e477a075c70100b2067403f872901aa1854075834f078e0d1c30a82950b4a250c31c40eb8a3a045c9f683dd2ed2564407586410f3101fe02c819d022e057c090801181aa0044b4f8347057201fa090c12101c7016406a80e282430adc31d83a500b203543808819033a045c9f683dd2d42057cb4a83450cf205fcbb4814b0b9e5c0c7dd828b24f61ca431c92752531046e15b863b01ca042a03fc01102aa5a7cb3d807f257103960b586b681c7016c91340db874a0adc9fc863b25ea07eca3093dd2d2a18fc001806f80de079a06ac37d24d1032e40e94cf07260bea02cc0d500b20384065872b075621540a0815705d21ad4b4e95f705320a4c30c823302b21b3a065c65d019503560ca805901aa0664070925a81ab016406d837f0242046c06a8855027605040ab80e301ca54ac30f861900be138c17482bb0a69039642a815706fe54d42a580e5024e590c21a805e824f050409d83ab02ce09d42538253079903961bf8527075657bc0d684e281c721541bf83ab044e19cc330817908d9036e02c80e50242046c06a885502ae036c2f5893728ce0f7c35a40db80b2035442a815702360394090854b2a6a0eaca2e834f0682038c35a969f2ed218fc09381790b5a089206ac0d501b6042cbc94121856e050c31d88552f26035408540e58a4e4dda02cc1952b16031c0c790b72c3e41740ad82752c860164072866f213103960c790b7018e417413a96432c3e056c02c85810392038c32695cf01c204840cc83ab01ca198c19b411b828a046c2da418fac3e063c35a94dc831f066409090b702b6016cb0f95cf0652253428697bb0cda19741a2818f084200d42e081090a221b4410a8217041a14ba194c1212f760664ae781090a2216ac1dc852e844b0b7494c97b8841b204c3b2881110e215cc60191ef17e102568c0913f044a08348e5809522c1039608485110e5215ec19490df01ca41f22dac2e103250ca6bd583290a5916ae62b85ab0a5d048636d837f0b6a0adc0a1863b02424bd412981fb0216138a2dac5b50cd21774b2190b72c3e09d42ca95f700324172304cdfd23de36a22eec5b50cd20dfc1d580e1216e04ec0a082268b6b16d41bf961f249e1bf41a784e28b6b0664ae785b50af6047c33a95888b6b573c0cc81090a6216ac1dcc8130eca204443883b923de0ab46d843b9855a0ee46fe45ab90261d942b98bfe8b5313cc24c8455272115ee08493cd096e15e61558cd88ae7536c1558aa089d302dc341441f9c4a512c40e92152999027e0b1852d102247b4409839b1c4a512ca0c955108ca17342c98687092e13a49f0809f083d15c66da94a91b59153e095854e8abf2a5ca638b6e8aaf59bc5854545965259bc578416f89f2535c0b741df8b5e12c206cc0d901be077a216d4591025101e83685570af2101c21640cb8cda032a21fc7151edd032e21f8179019508fe99a823e8097012cb1b45438dea1b4221fc66d0cba1b0c21f4535839605e2113d69d08820d3cb3c403d8bd60df429582930532182401e8677044d110629a969c8653204c1948440866b18d4317833504aa0a62295c34f0ed206fa121d6550485139e33b86630119049eb3c81270d89063e0b3818e8653204c3b2881110e213e4a638f55195647bc67841df83be0ca41ee44e38756059c99a805f05cd11b6be0952a88a307ec9b44441a3e21d941e1896d158510fe0bc952a886b07c48f9442f86e6489a1edc5450a861b02196ce632cde3732061c4ed065a030c044807d03360be617c9667047a176c5b394d5151d0cb6061832d00fa022439b842f0016599c0cd83db078a144ca6a874716d910be0cd83f7086a002c549841110261d949db8b6a882313d42d443db854629fa196c089065a030c1ed819b2f76176a1edc19b0b6e0cee58b85da865b030c044807d065a00a40058bcf16c6144c0cd80bb15162f14a6c84bd17710cb600582a316d5087610e94d88187030c08441d186fe19a4afd87212c1a202c37b8cb5160637fc2ef833b1bd1030e044807d03a20cb439b80c2878b2fac5b78289152d0d4670d8b0b051232f2196c2a707ee2eacac285da83a30744153808885ab38e425e8e1c83a30cb416a8515010237e41a881d10b56031470c435186a22c1c1448cb886a304e470b4081823e0202196c08905aa23742ed42d580fa030a10ec51317d1075e1b88648838b13dc27c8a948187002cbbb40b389f213cc54640a589ee) (q (ReplayFast.packedGroup 6 0x21c657834d0829012e022801100961c0405985150a9233bc296878919da0d9432d8ca8808b00dcb06801100be0fb40238045026e0e34a6794cd019a04ac09996d31951017e02f813789e613d4665405f889e017a08dc50b297617b41df405f806e045cb06854900960e34a66812b0a2a14b4408801106fa057c677887123da017c1648347046208d4121410b822e0df40b282b7074a08fca304097806e0fb40cd8cbd012e0e6ca25966f299a1a141078c9c81fb066cbeb40d9822e142c0648669039a16548f496a30afe0062059c4f709e6336a025c037008b066c65c403780b2046c01b80d900b2046c01b8b65016601140e78b5f071e012c1fb821d16ce1a143f1404b8236063401bc04500960834022804b021619a401b811b07ee1c840788057198612dcb378ca281e3337425b8ce4812f32cc25b8cb48097046c2a480378a2a046c022803707ee182c114821d162e1a14296881123da21c495b8ce529fe32b201bc11b008a2b0c0e7851506fe13e4296881123da00dc3098717089e0bac3138ee30b5e012c10240378a2a13e429688130eca20448f681cf06fe00dc65c853323c206ec09580fd042a32a201bc51509f214b44098765102247b40e7848d1972533c29991e12eb606ec03280f1006e025c09b875912c611ea0ddc3630cb633ba0d6d4fb1979046e0228059035a02cc08d8a8d03762a4c25b83f7151d06ee02c81cf150e2a4c114821d03762a5a08dc1ad008a016415581d080df0dfc36d811b28c2198415b969527ba18ec1d2814b015601ba0e8c1cf175a07445d984b707ee2eba0e8c1cf0e025314a6c41ad808a0dfc0d681d083df145429684c510222cc43e98afa83a3074435781d1164a074410b83610a2a01141bf84f307e2533c40880cd03de2cec32d96bf15ed085e02281cf042e0fdc30582291606155c5764217839e2c1a0d6c66907ee182c3908229043a1bdc1ed85ed0da617240d6968a83a3102c0e84215856e0e94a3093f908a20c4a0f7c6130e2e0af48ed41d1808a073c0f781d11c0e08541fb860b1bfe59bc6d54215839e380a0e8c4f9008a073c28a82150736085c1fb821d0d0a512c25b81d1022508761bf87210cd21be426a86f70d9655d421b4217808a073cbc387fa842b01140f781cf0ff612dc70c83f71c1d07be27c85150452113c0ac93cd0a5a204c3b293b71bf1042e1bf86db02361d2a02fc87123da42fc164825304aa07c40f7805f02161ad2107c12b27f105ae1d2816a841b0eb438a86692a0a10fc26987110c4a1b4a102c6b91969077e1d686130e3651ecaee869c82f354f434f93990c3e18640bc82bf214a1b3a09dc6171659044e3fe8df4808b016408981810089044e0898549022604ec35741138226077c1028abd097a2ae2102c40b0ada32cc0fec4bd195d077e09d81130ada077c0f3c2ab1611077e28a81a18d260aac57f413b900a044e089856d0275044e02c8be716d62a4c071c28917950116bd58011008a0e7c07185150a5a20444098765022653640ac83d307861e241b794ed15ed05ae0f690b282272b0cbd580e30a2a14b440991f10eca20448f68045073e0dcc008811303d60b84676837125163d5475291fb0dde0d3c15d80af01fa19342ef964305d2186c0fe81cb0069056638f842e8227004421794ff0e3e33bc3c48ca8808b038c28a8045055605aa071c0592fa2144c06c80e30e022a5a071c701043903663808b6e81070adc041854f2409011e0ac8ce0808b32e42058ac28023004402286db06fe011c0718117019246fc1a3834f2c92095c06c40e3808a01261bf805901c5011e15b81de808b0044024811f008a011a039c19b0939011e024811f008e01cc28a95890c9a044ca6a8b38822713dc053d24512d901ce0238049023e0164ac4864d17ce568c54940478092047c008818d02760dcc1cf80a702265624310864d069e065c27381e703d6115c28e80c700e64174016804709ae0a7406681a11951079e5618ced19521bcc8fd419789ee13e4562412783365e1a024c049024e397c25e8e30824f012409385490a2a1a4c16a4159896e3362053c373014e0042093c05916d60aa45a940498022012408f804500924e5c008805902b2065c28a812719da536459c41278a2a047c27b852d102647c40f3812712d9079e28a84f70a5a204c08f83730c420adc1a7839f03ce0e4c40e80cd2c91079e3b28ab509d23d520cbc059032e2d541548b6c832f0164024811f272e05640c681970a1e144cac4864d2b461b7c54b4197a9b22a4a0c6c05916d5056620b86450a2a065c0ac85150a5a204c3b280a5956e55c46584049a72e06340cd8e17014a145427b852d102647c440891ed002206340f393970e0232e44b6864d040a0b840f3811706fa1884a5c86b5068e012410c9648840b0fb4a7f807e83cf045c1be82b70c41063605285152f5614b44098765031a0f0a0efc11b0c41065e58494d9197506360528515272e00440b5818d06e65154bd58393103a0334177839f069e59220c7c30f049506361cf83730a2a5eac296881323e220440c694d912da193457b82b70b2e0b94001811a831b32a415b91070c4233bc36e811a82d732e40acd4d9160d02969cb80a502ab016406dc19b1765029e15b9454814b00449cb80a503d601643228373073e0ef40ad815d0c420d3c15b82bb2a82) (ReplayFast.packedGroup 6 0x13c4023c721115d00f601b80110586003c01583970186123402385c7045208743058685007a151425b849f03de04cc576403d891a00f4a1f8058807b0a8401e40598542012603f8daa808f0044161800f0186011c25d84b70b8e3302023c2c3001e00ac1cb8011018653340998229043a182c34290bd195900de00887230cd21b4c2e4835680230b0c007807d0022011c02480110586003c03e80371526038c5f3404783365dda01bc2c3008e004600882c3001e030c02c848d00560a9c03940118586003c06180110056020401b82a7160d0206161800f0186020c02cc01100920b0c007802b00b213dc00cc2a3054e32ea008c04900320b0c0cd800f01860204ad4837300560e5c2318511014a48a43268011006e2ce44b680b38ede569a008cced15860dc400891fa814b066c041803715ee59bc2b7408389763312040c2c303360124007802b00b20a8c0cb40498586003c01582a300920b0c007802b054e32e2024c5b700330064024806f8586003c30240198586003c03e804900320202024c0490586003c061848d005601bc15393cc80df0b0c007802b0546016427980490586003c01582a719650166161800f03fe00aa024c19b162e0b0c007802b018600640cd848d027607fa023c00f00fa2daa01bc6072b4d0066161800f01861444246807d00325e44be740198586003c01580c309f20a8c246804703fd003e02c8037009201bc007894d2be2072c0e4856d00322a1c1558a7e80df0164024816d0301012602482ab001e01640378bb3001e0164040c19b152501be03780d503d61444a6a804880df01bc02c8037001e020409c8083033602cc5da4083952a2a2c08782f0810329fc0cd8b5e80df1c04024816d006e04e4007805929aa144c1e28bce8093003c0c6403d9022204c4388765276e18246fa401190c621b48f68743030e47b436b81630312068c07f400f806e003c33795f1129a0bb40e58011003324fc00c92ee8023016401b800f129a0674af881cb023e19bc35a82ed06e60e7cb9a82bb057201ba007c049014a003c8e884f7055633b2007c0a5071a003c04083ed006e047c008808306fa012428a8811102647b48f894ff031203342f580d928ce1aec0c8803d068e4fb43269651055632aa052c00f0102066c0248515014a039427b8e1681cb01cc29640a5801e02041f68037023e0044041819b102247b4a7f8db0810300dc040800f80b236fc02495a923a2003c02c819d006e204c8f8876510220044024811f02b20294375947d29b62c82052c39f06e621c48f690bf059207c406c400f809214540cb852f0022012428a881123da003c0f580a5056e0e940f697370c760c4cb9f802d0256094cb658184814b53fc654400f90261d940248011058600dc0b58ced001e0564052400f90261d9440891ed0a2a118c0628393030e06245618963001d03160628cac801f0194096800e81070df4041800327b902960528cba81b314ac33186b4809300dc02480c101ab00dc33a811f00220bb490695db0d6a0d1c15d82b9039601ba065c4bb162101be04681b4808b2e945f591ef17b900de06582ab01960164022803700de03640858b6d16ca2d7406a83ed0932204443891ef2a422dba06ac10b16ba236408b827902f22dbc17e83230c8e2cfa065c04500b200dc03780d903362ed45af80b381d61a4c5d5408386fa0adcb9b80e50c765804016406f80de011402c978880df01140aa803680971c6ca514045806e0114037960d00960aac07e404b806e01bc0cd810b2c1a012c1f680452a420aac03f8db31b5626fc6da836f0bc501fe1c9966f02661594703406f85ee011415580370022066c02583ed0a2a4f34296881123da1fdca7f8701279a01fc3c480831c0d012e02282ab091a011401b804b07ee042c0cd80fd00de02cc065839b072615c2065c03707ee03f406580cd064d032e30a810b0a4a0a5a059c3f701fa042c0598da7097a36aa059c5c901960b8410c80b281970724b7740b3aa7a045c08581ba80df045c0bc819b07ee0df403785150a5a20448f680b30736512caa88685025612c42f8815f275205fa059c515012f386c3498dfc80df1454296881323e254f40cd810b07ee045c1be95f7019603342f58137037e057cbe28336809701140258701006e03f40cd806f024e00da037c51504f214b440991f11c32385ca3e805f8a2a2794207404b806e00440cd806f11ba066c6d8819b2f0e0e4c08b881d019a17ac08d850b0c2a08bc19a4045806e0b0c022805f07da012c08580970e020e34059851501aa32ac4a28ca3195a14f41b296292e5a12dc2628e25003e159c327868b0b9a13043d782ad06550356b37813301e2533204bc05f008a02cc380809680bf01140598037022e012c085819b2a7a05e402f80f901aa328c25e8c9e81ab00dc08b80450166012c085819b02f2017c0e6851503a2035429741d1855a300a0e6c037008a02cc025953d022e05e4085819b00be200401b8117021602cc0ddc37d026e057c09583ce81f30e340858515022e0df429694cf299a2044066812b02be04dc07c81bb055a2fc20ddc3232932300a09bd5f70bd606fc0468337052e0d1c27082e280bf32cc64e8cbd03fa14741c989490a2a14b4a66881d2896389440888150256019409680cf0d1a1a2430680ad0fb6057c2e883ef1962))))) (q (q (q (ReplayFast.packedGroup 6 0x14546478cd3054e14f463d933319961854a90805d19aa042402d861d055a10245fb40d581f20354082c4710211035607c80c101aa042c09e82ab01f20d7c28a805b09ea14bcbc58811103603348f687450a6654740958325020a176c651814d97f25b4c63e41058a2a13d4297881123da14cc097835f10361d14a8e978b001e014c1c68163096e115439096070c9a11ac2d482cb058a04141e88f810ec2253c9f0809d0baa09ec0c7413d829a04f4084414d855603e4085851501aa0d7c1538c7b2c22335402d8ca12d7e204424c80c119950356085838d0a2a0aac07c800f191e13d42ed978b0a5e022406688112c2247b44388c9b0a66098ca80812b0bfa1a1406a810902670cbc03440d58216145400782ab191e13d4297881123da14cc2ed80892c22326c09980d4821b32ac07f8ca282170aac01b8b6b055600dc08685130a22042c5b7410d855600dc5b1800f16b613d4297881b0e8a1cec1538b5d16b20434a3d8b6e821b0e3c9b2810d015104f623880f8803f144c00f413b89ea0f4425e813b102614a426684cb085504ee3f287ef098504e61c281aa807310c438b932f29be00e49814137896e38e209ad6bf10c5049e06080f882431c8403485c10d4a1b4208fcda500b6378a08dc5d10c061e5c424410f83da52da086c6850bfa175c322410ba956042207fc4290931007e1c7801e81fb0e6c1cb8d2281f300dc0ce40f7827a0432079caf926662bc2078c5150141036643a87711026036429640eb85665a34a7f40738db212ec03940e5801e325a071c14702bd03868f6887101b31254aa840d5ad7e322202dc31f00b5030e9998ac4807b2a1cb5b8bac806f06640ca800f007a00dc06195f92db203840c5807d08861ba42b180d5097609a424e40d58a225eec29488130eca57d410594d519a1030e30883af0dce5b64afc8527185204d442a953502ae4be420c9762806f066406a8037007a059c0848521028a065422b84ad263a16b407b95cf01865eec34285130a5e50949b2881309661d9435397a881ab066401b81092b9e035465e82a7190d03560b3803d006e042422b8521028a12b498e85ad01ee030cae7819501aa536c3b6886f01b20d44153853881b30aac6fe40d585462b72061c457090a093a01bc195006d02ee0088cab1c420ab42e48bf080ff00446e1406f8232142498284830cd64d6a01bc199006e01fc288800f014a01bc64b86b319a101be01e800f017601bc359801119420ab41538bf7029a31ea05dc4f9191e322c3a394250b163262052c4f9001e335464d80a18cf614ba01bc07f158e06640078ab3156e00445618ab5006e57d203fc51129aa0664050851129aa0664288803d00fe06840f3407f8ad61c8434281a500fe0aac57f8aed09ea4e6a050c2ab160d027e583808380222bda03fc2ab161501be0078cb10d66322a02cccb12e42345a01ec1950079011e63e8d330d26351201ec04700b200f40cc8e02807b57e401e405980b2011c0504059808e01bc02c819919650166041804700de1444a6a805880df011c2bc8fcd0079011e01e8047033201bcae783bb297901be03f8047007a01bc03e83bb2dea0a9cb6c8d5680ff0664afa806fab9e011e023807f0ac6144424c88130eca5adc037407f833257d4023803d0332003c03f81090932204c8f8933316125844583407f83322b82023c03d001e0ecc0848511096e12644098765008e5adca6c8c971f9a01f2023c3b32bea0ecc0848499102647c401e804726660aac8068ac4808f003c1558ab2807b00f4023819900fe027c28980a129aa32ca04fc09f1c0d01feae7807f008e00f40cc800f1c0e35bc3598df280ff00f41d9810900fe028615582a718f9027e66e82a11a8d01fe01e800f00fe0aac64880112b16328a03fc2ab19b9011e01e804700b3066458040478fce00f6279803d008e0164289807f29a65ada041d5cf0ac501fe02c807f2b9e01f203fc51300df066400781090ee6322a02cc05903320b0202cd5cf001e01643b288130932158a023c03d02c213cc1d98363008e01f4b5b81030ec61d9c3b288710f461ef4409873b093204240a28bf30db2144c1c7950104c61a142c9930708a61ecc2e8806f074e0c5c1588761014209f43018841108a1cf4403825b0d2a18f416b406f85560a9c63b4047807a562c1d98047001e1264408881310e21d94b5b805923de0aac6444059ad6e473464d403d807a0664afa403d833200f4023d5cf021100f60cc8499102221c4ac587dd0556006201bc14d0241006658591ef15d900468f791e50e75003e01b84f100320044161800f00fa011c2644037806e0064037403786e6004402c801101760b0c00780c3006e12dc25d801900fa2eea01bc19b0586003c06185110a5a204c8f88765006e00f400c801100fa00ac2af872700fe03cc4868a890c9a015a03fd4d9152900f600c82c3001e01f4bbb80190586003c03e801106e600f45b7805987461cba01ec0190586004400780c300fa00ac05d819b16ca29fc25b836d217a2db4342821c80330b0c007802b007a01fc02c84f703360062040ce1b2cde36ca03fc03d2f760162039c0050bce027a02cc0590586003c151802a80b30b0c007802b0022030c27581ff097612dc660403d80220b0c00780c3091a00ac01e811703365a6c3a582a3054e06b201ec011007a) (q (ReplayFast.packedGroup 6 0x5eac59380552cce2ca202ac8b10175011ebd58a8d29b61d94b3388130b6614ba019c031001200dc00786e306f23bd4023851529aa2c5c2ed8032808f2e3c5468bc50d66599c5eb40318012066c0238037006212f43578805177d00c6023805509e6183c04a8515012e11fc0184097801e2b9a04ac03715250156279800900aa031c3078725161a02e485a40558012011c279872500aa183c06392710f262c7202ac7250afa0f9201dc4f3020600ea023c0090336011a028c247116d011e01b8047097a12dc004800f0e4e01440f58029020e028c02a809523da21c4aa892b702561a1436686d10b8a1a043209392812b1d8c43196b70b0d01560078ae31b0a1d1c6bd40518012003c01b8047097a13cc1bc95e300a200a402a851529aa01ce2ed8ace80bf176c044405595122e2c38c8bc280a300dc25b800905f2070a023c0090336002401b804700aa07ac014805100be566cb5b405f801e1fec4468b9880a30024393804700aa07ac8c0802909e60ecc01b800f00e6025428a852d1022204c3b291f126662c4c37581ff15b60144a4c831d01e50146556805100bd02569128481152901ce5748897150602ec575405f836244fa02ac0470a22536424c881323e21d9440891ed09e600dc007858f29fe015407f80f303fe2b6ca3d96bf0dd5015624c881123da53fc2798ae9112e2b7c1b781ff0bc60224a3d8aea808f002439384f306f2578c063805f216a015405a804680ab1c9c2e486d1258609943518063239d011e06390b5001246041bc8037001e07640a8848b22c2011c02a81db14f9017e00483792bc613cc01b805f00e65adc3b288130a5a0b6411e407380120de4af1872709e60ecc01b93e3004208f4296881110e201cc0ff833915a901ce912862d151d017e0048037001e022402c82f90a22536202cc5db150501562e58aee80a34bec9e8886b2802413c0af86cf0952101a023c095261100ee28a842d0a5900e685f93e480631454bd58b391012397a013c0cd0bfa50b2004c047004e32e401c8515012e13d429788110d2603e402380270012046401b8e17019200c4084940500a203ea01cc027008e00dc5d94031a3da2ecc28a86931c2e13d42ed8d1f29fe36c401d82a91c320c7461e4009804e011cbc3804711ba009c0078097001217d405c82f10a623814409969107a237ba004c097001e00dc07c804711ba015401380590a5a20543ed88130fca20448f68bb313ee380c05c80391c320e6c71295512832033c05683ef1bda027403982a92bca104c20a8031001220a42024055812e011c46e8027006e017c296881323e251f470b8047012e009c07c800f00a6015201cc3850a1600e202ac055021235d47018ded013a02e409d85a905a244c204ece0307a237b204bc047004e37e2039ce03027637b202cc77f2989009e02380f9006e003c0138cb116be322c27a85150bb614bc63c8811102647b48f8805919760dac99986ed1966193408c9305083220f426e8cb5040a012c65e839b20120384430841e80b3011c01b802716be145465884f50a5e20448f685db18f203e4b088cbd07364a149b2955128325afc2fe8685025603340998204804f016401380b905e1009e013805909ea011c01b800f176a35dc4ff851506ce176c2978d211022204c8f687a1055230fc0398db3072653fc1e783270212019409680cf2952025c9b2823929321a342e486850d1209240d986cf0c9a0b4a039c51509ea14bc40885db1a4251ec18e809680bf144428a8bae804f03e4082805909ea011c07c80370a2203049b385df00be02e401385db0a5e346440896111c0e5afc024402781f2581c32680690b8216249b385df0e421444007805309ea126425b84550782204c3f78473227e472c013918080bf14445d680b907822ea202cc047006e2eac28a809d1bf6561402c8da900e6147c04b85db00bd01ce02380371756027402c8da90a2a37ecac2800f1ada0d9c6fa80ff1be6137c04b80731bc902ee28a80ba80b314546fd86d72b0a27940078d6d00b20424a5580970177176c207405985660e4c0b194ff2cde1dc46fe952100b1027602380f9013a36a40938471008e37d401b8bab11ba37cc089849903fe204468b96112d7e37f204ec0f9008e00dc5d5810529fe59bc8f68dfd102204e424c8df2808f0aac0238cd1008e042c28a82ab09ea027405d852f06be13d41c685151022206c8f687450a660624a8e812b019a32a419285db17fe5b4c641409d808e0aac07240478216145415580d5027a13d429782ab0216003c06a9301027a055404e810901760e3428a80f91022204c40d91ed23e21d1429981892a3a04ac0668325008e20f425a864d018a59440ac404789ea145408681592666176c5fc96d3008d04366559333194502ee27a85150ac21cea04ec2ab0216035409e84f50a2a14bc00780d52602042c28a82ab027a055402d838d02c603e44088813103647b48f887450a660624a8e812b019a0c94086811902be02ec0ac86d72ca21aac32682c7059e0b342f084870f6e4bec9d9809d04f61cb487490eb105212ec2de40bb801e4c0428a815500b613d42ed80bb18ee5484656410d89ea04340ac93330bb605320acc4f51802176cb698c8482ab13d400793010a2a176c297978b01120ab4066861517de5484a618c9b0cb6322209ec00f2602) (ReplayFast.packedGroup 6 0x1d6cb3981ff1ab102761cd86d90a2a058c27984b708aa512c40e8e2527c21a2c067811a812f022456d80ff15a5010e06780d10b4e204c27a839b0db2058c1af801f08ca039c07493d5108211ec267873d07b206dc3ca82c50085003604e800d001e0dec0058097089201f204bc00d0e02027404482a7013a0224006800f2cce13b4288809709ee050438d852f102247b42488bab00e62a1c08b8126812f02740449667001a003c0a095fb176a1cdc6fd400d813a00340b5807c801b0274004800d0d7a025c0788b9508162b9a078c00d00121af40058138812f003400486bd013a599c6ba405987021e2a006c09d0112002400682a7013a599cac285db171100362768511013a18ac38b84310f8600342fb875707060bcc18280970ff2134c27880890a5a0164408881323da1d940bc80f12eb505e604e966709222e220bac40b15d105ae924800882d32a1c39b8afe808f12dc02341598932115425b8468813b0274004871b26061a5c7a6861101ea0d642e28638814304ec08485110d7e2c1c0508df882ab1d943ff414d95da082c6d4409d829a5b6404e41518c9a1d24219414d80120274315829a80534e9431180290529051e00a8709027b051ca60413b8016002204ec009001604f404e8139870200940b283ad0275027609e809d2cce002400581090a2213dc09c814d0a5e206c3a2873b15ee5c341568aaa829b13dc039840b24922f2a09cc09d2cce002400581090a2213dc09c8b06827b05340ca813d013a599c004800b0212144427b82a715b201cc69c414d827a0274b3380090016042407f851106d613dc0a683810e1a04141538b810a7a016c3778d0f055a177c2918611075203dc74082510e261c240dc81f3040d053609e82a71702102c56c413dacce347c09e8b07032a05066fc8737176504f6b33809d0012002c084851109ee04e60398df8813b002409c809d054e49246ab409d82720d7cb33800b021214445f3805b1bbe0ea41538d5708162ce4012862308ce027490e413ba74a188c014921c8273599c70b413389da0022096caf904163712093c2a316be56f49818f4d0685044e40987ef08de0f4457e41118eae196485885f72e160d2401982232bb9043636986d1296e591cb2292e51d72057a085d6470da1041e14280fc820b1424ba740eb82c603aa07ec2b307261f2a07cc55b292e00b2078c0af04e1039604496f51a3103561438008819302246a396f51ab5031e5ea849917b90316409881b01861d943a296b70e763732061c3691026546c40d4097870617dc38b82f3012d00e628984f9007102b60f182b3064202b205dc4b70b5102b61c98182814f0e9499540a5869e1d02051c3b30f6902760fc82608053434401440978e2e189a04ac38d01f9017e28a87c680af05a43874055811233f2018c259006100ae161802a80770d3c108403782ce112a019c3832e0900a61a7830a8013015c0188009006e066c02a803b0a2a00cc014805f00e714bc40987652ae1015e0188009006e066c02a803b0a2a00cc014805f001e2acc1b5852f102647c43768ac30c9a1c9c02b8ab88077599c01d405f801e2b145b680f119310156018803716c614540148cd30012066c55d8033197e33442978727102651c402b4029806200240148507089a066c01b803b23c600cc28a852f10261d940078cd11586082c64b403b801e2d6c53f8b630d662dba019c4f909ea2aea018c0310a2a535401d8009033600cc01885150d262c3201dc03309ee00c4004819b0076231405d856e807700cc27b80310a2a002439380570c9a029a019c0310012066c0198b1306f21c9458684f5244e01ca019c009033600ec0198b39001200c4014819b001e0de439285072bc60ef437c9493070e197c03185c3296e16c4088840102ba3c5c24182dd019a0c9c15183a0806700ec004819b006600240cd800f00aa0aa454e405580120de4392819b001e07640638aab24e21e1201dc009005200c40cd91e30e4e00cc2e486d10d0a00ecb338b3c80770e6c2ba936480670aa455640318012066c01b805f00aa002402f803b0052066c01b91e30e4e1724369864d006200ccad18a8880632a540188bea80bf599c004403b8012066c01b803b00ab2a4c0188be8807700dc004802923c600ec01982a9169100ce0048029033600dc8f181c50e4e015c019864d10da050201dc2a916a900ce004819b006e07143a187eb0a5e131c289855e8063144ca6a4029806200dc0148b650a2a003c6488009199613d429788130eca066c1058abc805300c400480330052066c02a805f007612f455c96f5198d00ee02f851509e6002404a852d1dea204c1ae91f10076030a02fc51509e600240078c9915660dc40eb849101120e7c77a83410a5e204440990bf23e2326c37785df03bd00a6004819b006200cc28a84f300be00a49388ac329a605d2014c031006600241bc85151dea025425e8029012e13cc04e86b3197d02762ed8ab0805300c4019800906f23bd404a84b7006e00a417c8c7e812f029456340958a2a13cc29688130eca5adc0ff8ab080bf00241bc800f192e3bd402f4055801e325c67696f51585011e1b4803a806700c4004819b006e003c5ad8a7f2d6e1d94409840316c100c6004819b006600c401b8bd30a2a535459240338012066c0188009006e00cc023851529aa))) (q (ReplayFast.packedGroup 6 0x346b58787055a30d206ac511001a0d7c02d8de0816309341d28541011a02c2063c0090702059401580c70193119c30a80b0818f04cc0cd800d04d636d2058c24d074a150490e81fb045a03d4137409780560f2c004405788ce142c126838102ca0e9402b85410252045404681f901be079203ec1f923d500f62fb847d049a5bfca93402b8266031c2888097019202c4015807d007a1acc68b8d3b071e030c25f8d24807b00f405883a1005601f45668ad915b6004456594251c4230a434285c91fd65c3a064c03d0162036204bc02b012e02c403e80d50012032407886b31a71032605880c8812f04cc01e80e7001200ac058807d0226044404b4113807a039c058802b00fa03c4088c6b301b634ca078c03d0162039456c40e7816200ac03e800d1a8e036c56e40b1818e0a9c01e80b101ce13dc015807d001213b4018851301e21acc4f28111097e3792088c36b07322044409887123e21c1438186ed0dde18042ff86870ca613ea078c02b00fa002427680e7014202c407f80ed09ee0dac1cc82c315fe169c9b288130d0a1a3c8f88aed0dda0e9c614814301ee1674326831703ee1b3c19f834f0bb2086a076cdf30d662c02073c2a7001202c4015807d01ce03b43598dfb050e0282076cb09050e2c1a073c02b00fa02c400484ed0a260edc297881301421d9407386b32d6e37ca073c3b715fe2c24580872108aa12dc3ab864d0225039639084a480e70034371813b03d6144427b8e3d00e62ca2058c2a70161036e0aa96b6816300f405840c7833200aa058c00909da1444015807d0332021a044c00d09f213d45904087801a2c2cbea84f929a605ca023c511001a2c2c70397d5020612dc0b7403d832a00ae01e802b001a2e140448047005600f40438b83170200345c2819b16ea0cf47104087801200ac01e8b81001a2e14044875d008f2a043598b78807b011c015803d010e0e6427b800909da144404e80b108ea031c3a387e11739031e3f08a84816302c43a382a7175502c61538168813b13dc5e580731525021e01e84f7001213b428880470056003454b8073179d00f600480870016011c015800d007a02741438a95179a1acc1538b97176a1c9c3f6409d95262f2c5f386b301ba2e5201ec02b008e002404384ed013a02c4408887123de00f4afd80f1174900f6004803d08ea1c9c0888ba4807b00f41538b888163169c24c8bc4807b204c3b282a7007902760158009010e13b40068bcb17ce1044153838310222ecc438872527c618c2043c4ed008e00ac0068a9717d62f3c2fb84f90a22003415380b70a5e2edc40987350e4a4a1c5eb864d096e5a441e88bc2808f0274015800909da011c27b80b1054e00241c08105015e04640cd83991756169c9429365102a1a3c3a88b9b01da03dc04380e48163011c00484ed0012144c36c80b1018e0a9c0cd8499102647c4408887101fe12dc22a84f700120e04006879117562e2408b94610c9a1bb495780bb06621092063c4f707324d943478b9f054e11d45d640b1854e036a023c0b10336039c060804681630024005800d01622f9c063881110e20114078c47501cf0a9c5da40b186961d74023409d82da00ac00682a7244900ae015809d0a2a002427680b10112039c1cd80f109ee04e2078d66f15b634442058d2108ea355a073c51501b3003456e8d5b09f201cc69e40b1801213b4015809d0e6e0364b3780e702c60e5c39b84910ee21b6400484ed01a64ee434586870eea21e428a87050bfe13dc0ff848f0f3e02c48f68811097e2c32058d1f10eca0dc47aa91fb1d7e119405840e78012392c6e28b1f08ea102c6fd40d9892247b440884bf0e6e003470f40958a2a0362015c09d0056039c0448515001a00240cd84ed05fe0254078966f024e04e6297800586d61b6428a81631022204c43880e1034647c43828703000a1bb434586870b9a194c2d041278a1200241c0811902fe066c69d8d211a22169c07b88110e120ab41aa81f3182d03c6006819b012a0bfc00481230232022428a8d5b1a4614f41b5965100b60c9c2ac864d1a26033460c841901ee0104071c08f01c5039e073819b09221cdc8f68811097e0a9c6f240e581c61c2204ec02b013a039406a80f102031cd400440f195b2102c68f40e5801200ac39a8287008d027601580c1070a027407240e782760fb2072c00d0012066c08284ed012a0324b378d1f1a72343c27a80f726ca0ab43848685027a3a02064c00d1ab1027601580c10336011e1538140805700ac04e80e70192011c5698d450816039400484ed06ea59bc08080231a11011e0998089008e025a064c00d01922b72073c02b013a5eac2ed40b18162159c36a409d805604ec0f580f10062066c044977101ce0e6c04e8d33130234646a2853d0d56594494293650bca178432885930b410276044839b0db214540b1809d08aa12dc07f93e1103a5334a258e251a421744097868b0d0e010a078d7710bb5039ebb8800d01ce02246ad80ff1a8d039e00687370bf207fa015c0e7001213b419d802b01e204060448ad9008e350a078c72102220672073c13b07da142c28a8163001a00241a5875d08fa025432680e70db203c4044828d1a8634e44c98d1f096e115405d8159299e509471293e107aa0f5c080868b0d0e174418784d081e31cdc069813705ee2072073c13b001a) (q (ReplayFast.packedGroup 6 0x371a00cc1330a2200ac004824d0006010c00c839f006213dc296881110e242fc8f78199150900c6004802b073e06640184019808604cc2888003001a074c02384f70a5a2044409887123e247bc00c86ed15ee1314156864d0d0a2a7c2e486ce808f2c240088af8808704cc2888003001a2bec59e84f70a5a204440d91ed0e8a53fc39d9224807300ac276837507e63f7a017c04300560e9400a8009026609341ba8199005e0da47ef88130eca486402380390d662f32023c003001a16ea017c02b001206640998511074a000c017803109ee14b440896bf08ea2a4a018c02b049a000c54a90bf1022169c58f402f8012000c00684751675005600a8101005e011c01580090266012427c803080930024099800300560f2c04f4047808e002400a8735001200bc00a850700920ffc1c78383000600ac35f807f1c4901260048383000600ac57f84f52b162a1c1cd91dd083e2c1c34281fb0cce1e04948402f805e011e015800909f204cc018cfdf10261d940b980af013500be00a8003001a04cc0188811103600bc8f688710e8a2bec39d94ff0032066454b40318266144400180890a5900be0178009000600ac00682ad155e1cfcb7f84b9011900be0048003001a1cd4585401f8006067200ac003005604ec58b801503d614442968811102621c43b291f1005e47bc004803106be0e3c00f8e25064a17f402396ff018a03ca023c04701b6030c62e404780062a9407f8aac806300ac00a8003162e04ec0f585110a5a204c3b2802f00120934408887123de47c40068047073e00c41ba80f3217e4864022c1990089011e09d81eb005e000c07680db01fe2c22018c13b03d61d9401791f1000600ac00483752d7e06642c792190d66036c71d402f8006003414180ff00e500560018b17005600c4289852d10261d940998047071e131471286850bfa0054004809b079602bc0b98082802b00ac05381fb074a002400a8383049a00bc2a082af04e6067c1374047801200ac001874f07960282021c0032bae00aa018c003162e00ac00481330a2214b440d8745000a011c39d80430136164402782ad25ae124c01840438006003457d80db1b9d00c6001800d155e036c62f400580121d3c0154003800a00c40218009032a04cc02484c90102000c1c78511005609349b2852f0d1e204c5c38ba523e21aac15685df0a7e2d12001c08100860e3c0158009032a0124264824d0702000c15692852e362d0a001c16500050206021813300120654024801101aa2e945d182ad1c4217245a2404980120654024808109ea1ddc06e8b8c810302040248043071e00240ca813326ca1a3c5d180d7170d0206024850b0db6010c1c7802b001206541c0816524062e3427a928500ff17f401e4049808604cc0158009032a004402483cb17450126161850b00120e04005802b074a1d542c8847d013600f402794112712051a001c11727ba000c2e74043832a04cc06c819b001a2eac3c892830b4d00c60028195001a2f3c00281330a2200ac0048195049a0e0400684f50a5e204c40d91f10e8a066c5db803117d61aacb1485df0c9a483c05e826f00862e6429f808a808700ac0048195070204cc0b2800d0e7603fc5d38bd7016204642c2848680630034002802b0012065409984f50a2214bc0cd8bb710361d141c081650a16164423e809b0b0602f415680b116ae2e9c3c3873b173100160998009000a13d427984f7006259bc0218dbd1b8a066c6d480c101ba01fc6b0404380860014018800900565c0415681a6808700ac004819b000a561446e844500ad00c600284f5001204cc015800d0f361d6c0cd84451bfa00c46e394ff23da39343dd80d70e763632018c057001100160b181330a2200ac004824d070200c413c800d018e1b641cd966f012a1fbc06c8049010202ec05494252f1614bc00285fd0b261a1c06680cf10220a648f680e1068e554409784970f66174408d860310820ad439e876106ca35a44ec811725de133c173832d07aa1d4a002c1332cde0e6c36c81630a2200c4015827901525094bc5852f0b261a1c408800523da03846e29551025e125c02185d10f6502ee040804901b204cc063809523e20e6cb378009005609e46e18ddf0b4e58a4002864d055a359cb108c308103012406c8133018e02543f787e52cde1b640b18511001200c401582790eba370c2d380a9284a5e2c40885930d0e034406791ed01c2554409784970f66174402180ba80930364004802b0266031c04a87ef073659bc36c81630a22093413c800d01be039c0cd89bf1b5202042d3832726ca4a14408800501a2033c345868723da038485f8d5d2aa20d1c097849725de4fb43d980490c9a17440ea40e782660e6cb378009005609e46e18ddf1b62169c02680051acd037e3ae874f1b61036600480d5819200aa05dc13300121e0c6e189d31ace19d46e5834d084e054405d4013822a004c02040c7805600241268133018e036406480d504d600346f18d6b06ca14f437785df055a14fc61a40d58056002406380d9019204cc288800d05860d7c02d80d5023e14f407f96291b9e1934bc582ad0232048c9828419019a30d422d8691008103261c08165019103660638009070204cc0b2802b0a16026c2c8847d0eba02f42c180b101aa09ac015816500120e0404d80bd0b22142c23e85830162) (ReplayFast.packedGroup 6 0x160018017000a06545c98019004a3594b3795211b3d0096001819528f6066c5c98d9f1ae6545400197012a1d006600480178336011400c802f004a001400b802d2a4206540018ba116d22f243c78be4805b000c1b585190091005e00181950d7a005c5f280111741005e001836b0a32016c1568c2f0006005c34886bd0a320dac02d8ddd1b82272c0ca954d0702119c01680ef00963724082845b00dd012e280851902c61b5c22a86552666218c43491ed10e203843d987f1030e51bc237841d083604c434586870699011600180050032065401780c9008a011e1558b68808b51ec30a82ab000633ac156840917f900f6155800319d6335c09a93328033000c00c802f004a0dac6ec819517c2146402d4019800600bc01286e3007a16fcac6800301ee00141d28381032a00640828be11ce601f4384403d805e00f415580438006339a01ec003000a0e94017802506d605941c0824d032a00642a09757007a028c8fe85011c8900f6b7f81ed040e0232017c003007a0014012800b005e32dc6fb80031b5e010c32686551c024c1426e804b0f1e3852021c0031b5e4d2443188712a4247bc70a403d800600bc65b80050016000c1548043187500be001800b004a00141c0824d0d7a38546fb8501007a36bc017864d0caa380408c806d090d00be1b5802e807b03240024039adfe07b401f808c8053184c1d681ed0bae5dbc14a86b104a612840df4025800600140128029007a00e40228ddb0ed65812022c0032886010eb9b81ed0b46097a01cc03d005200940028039008a065402980690b82013432280030086011a026c5c129d1012602d80478556329a022c0250796001201ec1950079010e001868f0b3603f4b5381e1047500f6001803d1b5e2ec4b378028807b000c709803982420092014c003004a001401480391cea5814001835f0a3251ec02d8dda8073065400180052c220d7c5f285190072016c6ee403980065844aef850b053e015a014c0031c26584470a4025832a00940158003005200c6ac6800a8053000c28b86ff091a00a4b72800d00620d7cbab94308063000c6d7859b176100ae0018e7080530e040b28005074a09342a0850b02521e0c2fb8591007a02940e3808c804b000c01280292bbe3852014c0031ce257cc0024025800639cc00cc005004a0eb41268381091a059401440058006001400c819b005500be4c886ec8057000c00280990029006604c8054802b000c1538d72801f000c04c40098006366a002c1950006001400a8008800b000c0158005001200640178d552cde3434aa480030766003ca97402f80060ecc26f871b1a1a0c0434294b52a5d00160018009071a14640b180050dae00ac4c58d4108aa195427e802f1aaa4ccc431886923da21c43d980e10fe2544c0c3948d256e11bc06880cf025e17443458687069a34da017c003000a00240158d410032000c32a84fd0e360ddcae48d0c80570a9c004401f838e070200cc0030e66002200ac2a716fd00260cd8008801b000c7bb4009800600145d8800b00063474b428003001a385468e839706d61b5c0048e012a5e003c6d780eb04fa1bea007c381020a046407b80e30e1100360018d1d2d0a000c68e80d30012380426f8daf00061d7c0568c3a8013000c0048d1c8017000c708400981664cca002c003001200146a98d510eba5522004c2a7000b066c0018e131a3a142c00287552d0900164f880038056000c007963d0006003c015804d003d000e001802b001204cc288801500161d3c1ba8ef5001a0664002948f013900160028da0801b002c015800906ea3bd43a78015000a00346d2802f0071002e00a80090032002c3a38005005635b4205963d1719002e0048005000600ac0058d7702ea58f45cb400b805600241e58019000a002c3b288130b4e362a005c02b00120f2c00a80050015006600a802b001200140068d79081658f45cc4015805600240028003002a0dd477a8ae6802b00140018ae1002a1fa41568003001a00145758133001200ac13c80a9284a17f4347854c802b000c002800900560f2c573400b9b1657ac6ba400580120014015800b001200acb1e801e80170dd477a400580320014005802b0012005401781330a22000c018948f03320272018c6b31c9500be09984bb005d006600c800b026612ec0178133000600ac05080110d66102c6e1958b179500be0068e328033002c00ac003019604ca002c00500320054017802b001204cc1e580110006020c3598dc2805f025c0174019805600241e5800b026600241c18019002a00ac018850708fa12e401e8671011900c63598136805f000c0504019826600ac00483cb0706002c00a800300562c1c30b85070d7e01fc0544015802a00640158009079600346f08e1907120c7c26d8e4c8033000c015800d00120f2c59d4015812e0054015800d2b162fa200ac00b002a00ac00483cb001a102c70c40158006003409984bb1629002e00a802f0056003400481330016093400c8fdf102221c40188043073e00e485f8044808704cc00c8fdf102221c401891ef10261d94001804323fe10e40a64043826600647ef881110e200c48f788130eca000c0964031803204cc7ef881110e247b4004800b001a00c401c8de329fe0112018c01902663f7c409876510361d141b485111e02000c00680870e76)))) (q (q (ReplayFast.packedGroup 6 0x5600a80548033006406a406b816e02e40534047808e049415480b0808f0a8c075403f8db21b5c03e403580ea00d41c784db00330a9c04640018332000400580012b9e006201ac2a700f100761b195eb02e2033c08180fe80370354067831f022500060008fb508862582000c1450936573c0cc8521006a4c7434c80010b3203da000c0352b9e0664000803f00390006ae78145006a0004290931d0d8e1b0c22b807b00e2011c93083e107d2006cb238092803701ac00d815e808f121c0ae81e904820a9c05840378192029407c96f501ad00d60a280350e62080c1f34035828a00d4272843b072100d60ca80350e421434ae781990002051424d852102ce13bc22e80f7032a00d4390850d027a000400780472b9e05140cc81670b8a1b3c9a68407027e00dc0488128827f18bc1f5413d806a1c8400781450936573c0cc852102ce1b0c36485f129a21e9c2c19689025100d6ae78199006a17240944035828a126cae7819925861b4c09e80630cca00d4111956d06920d049e7923908861d3209ec6d30da2003c0e085832c8e04a207bc359004900fe0a2849b2c7a148422b931d00f61a641ac803f025103ae15280ac81b311d41ff80d709be020c07b855d01d6001409e80d9074e050cac582210bb204a206cc0a506e20364a0c87710eca3c0406a413d819a30a406c80d3011209341d294ac807300e434d83c8825f0e7c1ba83bd010b1c9c02d40418082067203ac075001e04ba03ac00b001e010409e819d2e4a0062035c45700d5011e042804700e9000e00187b0827b000c3d6413b80063caa09cc0030f9904de00183e2826b000cb53413380065c8a098c0032dc504be00196e4825b000cb974129800654ba093c0030f9104960018c808247000c5bf41218006354a08fc0031c8d046e0018b348233000c72241178006343208ac00315e9044e0018dc08223000c6d7410780063762082c0031bb504060018ddc81ff000c71b40fd80062f4207dc0031b9103e60018e0081eb000c6a040f380063962078c0031cb503be0018e5c81db000c59540eb80063822073c0031cd1038e0018bbc81c3000c54840df80062f2206ec0031741036e0018b9281b3000c5d840d78006384a06ac0031bed03460018c94819f000c6c440cb8006363a064c0031ae5031e0018d9c818b000c6cf40c38006329a060c00319d102fe0018b68817b000c66740bb8006335a059c003184502c60018c12815b000c5fe40ab80062d42054c00318d5029e0018ac0814b000c58240a380062cda050c0031635027e0018ae4813b000c5914099800631b204bc003155102560018c52811f000c634408d800634da045c00315ad02260018d1c810f000c5f14085800638b2041c0031c2902060018be480ff000c724407d800639d203cc0031aa901de0018cea80eb000c6c04073871e0c4200dc01b084606a2037d5972ae101b603a970e80d3000c739405b80062f8202cc0031665015e00180990025014e347839701d6041c37d404d8006329c3478cde80971934acf40498b920432023c003161e5bd4711403d808200141f68165007a142441e8077052100f60018049002600f465b8d731c0237ac7098df70caa02e42f493490f72579201ec049032a00141f68041002600f40018046807b52ac01e87bd23e2000c155804a807b000c15582a7192a33a4640873b007a329a025cc9519d24ccc66b4049800a0fb42388040808b000caa24041802600c600180308077000c74840258006552a00ec0032abd004e0cd800507da00941c081650026007401d8267241e214c0bd80bf017a156c28e82192ef20a3a01dc01d049a004c00283ed004a0e0403c803b008201140ab813f0e1201643bc845902fe177c26a84d309e212ac00181af049a086430a83f906b21764b539557068e192c3268049055a000c6358c230f9a0d940a94049800635cc7098daf06d60acc0a94045800a0fb403c85f1008901061c0814b029e0e94055859d066500ee00283ed002601e43df801d800a0fb4012801d0d4e004c78f869f02ca0e040ca974907620b7c01f85c52f6a03ec1f396750076110c203403b800637ac1538d2a803b004c0ca97492f6a00141f680250702059424480792536012c00e814b02ae0ec40bf84d906b6450c367826d0b925b0a00ec4430961004e0128381000a0fb400986a70d32099c00e8041049a483c02c826f017e05dc09f9495068e00ec18483368083000c00e8013000a0fb401286a725ce1a643518359007e54ba00ec025000a0fb400982670702052400e920f02ee154c0af401d800a0fb41fd8003002600940b28381003a00141f6804b0d4e06541d882df02920104047952e808302143728200802700141f68025070201240208013027e1c2402c87790bde18cc31a82128083000c00283ed004a01241c0804d02ae04fc384817f09ae01042ec952e809b00141f68049002714740094049800a01241f6404b800a0fb4a558024809305242a84013895e53442f8845f00250116233941502290096001804500921ca4012800507da0324b7287c10b7e19f48c64049804a0e0400285d307d90116012800507da09341c084670f0617dc2c886152a4e04942c1847701f619fc32180f8805f0a9c005402d80063542012c00b0033000c39940058006026400240178b92567ca5b92c30a85) (q (ReplayFast.packedGroup 6 0x4c4051807f0006136a02ac1712b5a1d8c326887100a35ab4367404f8332003c0038051009d014e12e857680a3003c064972502220acc7e68083072a007c0528161007e00ac06a82451e01013e0cc803bac7a00ea005c08f055a0aa4005801300850136b338076808f0dc41b780a6807b1c6c01e4045abd602e2020c7272bb900f61d6869c806b13f4282809c8067066c053401f8dc60014b74801f063200f200fc19d003e17dc2f685f3074e050c036859d00c607d401d401f8e42007cb7486390b92039401d401f803e19643328222803f18a49b387210dc64a1c002844718520672009c19b006a1c2c0cc8013003e00ca01ac0130e3e00d4019824d0026066c0cc839d06ea02148f581fb2cb60c6c10f4033802600cc15280448067066438580330132003c0cd8097002602ac02382790081011e05980b1073e093485f876304160252019c0350066004c0cd8199001e0106392808500820116393802c808354e43b887270eca016402080c70416047a020d571023100d6009872700d100ce12680331f265cdc0f6817d043100ce009819b0332007e09780050e4e01a4a4780588027599c00f8033001e004c1ba93e3000a06640288ef52e1601e4091834706920e1c026851b00821a142cc803525e21df4057804f1eaa03e40ee40358dc6099c046806f03d500ce1ba93e3022e3bd4083401f80260dd49f180050332599c00f80dd020217ec089401f83320dd49f196670026001400f806900b617ec08c401facce003c009837527c600140cc970b003e00cc02380c480670d241a3837527c609e400280130a0a0dc400781990b9200d4040803301ce5d64a7f80ef0ee2010436991f12586193437896190bbe577201ac5c906920d1c1ba93e3000a004c1b8800f0dc61b5c0cc804d00824b0c2cc83f503d6014c022401f83320dd49f19667000a004c15280ab013217ec04a4013801e007c00996670145007e1ba93e3000a1b5c0cc800f0026038408a809f00b20dac77a970b01160d1c1a4953900a61dc407687a123e2007c04e80350081007e04f836b0dc6118c32a84610bbe4bc40d782d30642025c2e4801e809b0dd49f180050332003c03280610012036c77a970b009a0152032c19906ea4f8c00280f301fa3bd4b8580f5009b0d24026847880c30dd49f1800506e20664b5b8021020619543b187670bbe47b43d180611dea4bc40d782d705660374a9c811680c35adc3b191ed00b654e4028c92d005901361ba93e3000a06642ef800f008e008407e85fb01fd011e06d85fb019d011600285c92b3e4b0c32696192bba177cb4180de80831b44b6085c9043500d621e85548067172496186d1020a042a010d6b72436118200bc341067e0e7c28d839b23da21c40c394190256033418b96172859001600b8005001e00841c180350e4a4a240194035802e00140078021002617dc1c1813502520f2c04d8591049a02bc2a396fd009e549c96b844108fa0e1c278800b061a0ab404b402b805603241b1809e80570d7c1b480a4804300ec1bc802100863bd402340218552003c05980ad02720d9c04880210332073c04c80ab00a202c2003c19b0079001600280172cce0b640158040800b00ac00b80050e4a073c00780070b920394086400d817e0a8c0914007802e00ac0028007039e00b41518042800f005c0158005001e0de439283bd0692073c0cd86db04b21cd42dc85f7076a1d5c13984d509a6135c17996d70a8e4bb4b7e935724a214dc1d98209006a01a4006802d008a431c140804d000e09da026c2f5286e0372022c0e901a609fc82c80df01fa0f440714007a1aa42ec86290490ad2018400390dc801b08240ad82371e1a00341fe8045009a435486e90bb024e4382026c06700ca45648a893d322c501168879119223a049c8734035841200d402282371e1a0034876916f228e45fc9d19182808b03a483440358412432486790cd2172430c2b4800d1e1a411403080072ed5001600280350083003c020403588e20672002c109000a0672015c01703320004084800501e200ac06b805880575b6400781990002042400280f7019613fc00e87630f4a011403a800d006a0c0c0154045adb2003c072807b009a0112065c00f2db2032c07f80fb2bd6013407280f281ef0664b6c81310236003c283875501ee01ea08dc72100ea136c08c40f78a0e06640008109000a5b643aa80f700ea0464015804d2bd503de2e496dc809b0c7c3b187a50556009403b804d060503c600b81990002042400296d90222035405280830172254c3b140d785560a9c05383cb011500ae098811509b6044a00bc0f70056005c0cc809381ae024c15381208127035c00b963d0556030200bc00f010e024c2e4800f0e4e005c078810b0da24b0c0868105838e0fd2078c00f018e066c08d8369020a0474a7f87710eca3c0408f40178e4e04141c9800f248624b400b8727001e490c03e851b125a03040cd811b0b92567c36892c30d0a01740789739239a03e6aee87630bfa21c438340f7815200ac07c80f70e4e0e7cb8582a9018103e605482a5024103de15680d680f7032415580d0808b044415580c28077011401d406b80d601ec05e40eb801e024a05cc00f0416032201bc00f006d024e01e819c81230aac12c803a80f702e405a80a080e301c40448399010501c61c7838b00f1) (ReplayFast.packedGroup 4 0x3c282801b018a01dc08080b50566014c7a0401b8a3601ac00d8f54803b02d4a41801b9e821d8c2ef88712c26010200cc00f0006004c00080bf0246036c15480ab039e066c04380e10dae141405a805b0b921c9ca9086d30022020432680dd1e820acc1ca8052801b000c009800104f20034151801b0ee20064019401baa72013200cc2a30006004c00780d106d21d9400acf01017900462e48039021e567a004c0c105460aa409081cf010e01f4b6a80a8800f00d436b800f00b2010c079800900b6041c01081330566014a001c0eb000306640038003004a04a40009641037a20841034001800e007c01f8011054e020c001802500ae0a9c0528161000e003c00a802b003201143b188710002042400d811127e209f4aac401b80ae007c06c80368023000c03880250252003c00a80570056001c2e4801f0112022c09080790a0a5bd407a8019008a136c3b6812d10de16348fd8109059e145c02a4007800600b40cc802e80070664001963d0061000e0cc803b009e0aac0cc800f000e000cb1e80a68007003c7e697250006007c04990670b92004400d80b70a061d8c3b6887110de58a432680010212145c0284011801e3f34b928003003e024c8338131060e01cc26d87bd00d6044c067876524321764008801d067e042483981928007))) (q (ReplayFast.packedGroup 3 0x940138077002e1d8c00a40278552520c04c80170ec50076b19801900060e74011833f2a12017c000801f002600240cd8727024a022c03c831505520e6c34280b10096007200dc0030e4e003c00680130036049415480490161006e002800303361c9c0068019001e004c77a8341003600f4012802701a2030c03b80ad05660c842cd9435026e017405d40278a0a04cc36b800f055202d4a41813901321d942bb802104ba1a14b5e8f40804b029c15480968037000c77a83410026066c00287270b925484acf86d102661934342801b014e028c01091f126920282010c51b10ea1dc438380272831006e09980050dae) (q (ReplayFast.packedGroup 2 0x60018009001a002c00286e3005a0e7c1de834103360064a41876323da00042cf81eb29fe041a000c76323da1d940018013000204cc00380690042554434296590275002e004800d003200b400596d5005201a2005c00b0013003400c800f0006004c000801f0e4e066c00d9633004600241ae801d0022) (ReplayFast.packedGroup 1 0xc00480130086000c004800b001a00140cd80590026011c00c80b5290600043b1871f1e5e09740348239020d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39823 : (runProg 6 (evenMask 217) (s39823,get4 s39823 0) p39823).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h76 h80 h92 h103 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39823 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z6594,(R u1 Z3 1)⟩,⟨Z984,Z4546,Z984,Z984⟩,⟨Z1821,Z5325,Z1821,Z1821⟩,⟨Z2805,(R Z5733 u112 112),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z129 65),Z4124,Z6876,(R u65 Z129 65)⟩,⟨(R u24 Z1155 24),Z5059,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2183 u108 108),(R Z5426 u112 112),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,Z5958,Z2997,Z2997⟩⟩,⟨⟨Z469,Z4231,Z7285,Z469⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R u45 Z2337 45),Z5519,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),(R Z6142 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,Z4393,(R (R (R Z7717 u64 64) u92 92) u108 108),Z724⟩,⟨(R u93 Z1534 93),(R Z5232 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R (R Z5612 u100 100) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z6399 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3769,Z6658,(R u65 Z27 65)⟩,⟨(R u24 Z1002 24),(R Z4588 u100 100),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5345,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R Z5768 u100 100),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z213 1),Z4144,(R (R Z6991 u64 64) u92 92),(R u1 Z213 1)⟩,⟨(R u24 Z1203 24),Z5077,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2215,(R Z5445 u102 102),Z2215,Z2215⟩,⟨Z3032,(R Z6002 u108 108),Z3032,Z3032⟩⟩,⟨⟨Z502,Z4262,(R Z7490 u92 92),Z502⟩,⟨Z1415,(R Z5164 u102 102),Z1415,Z1415⟩,⟨(R u109 Z2421 109),Z5540,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3301 120),(R Z6192 u92 92),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4419,Z7754,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5253 u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2603 113),(R Z5650 u60 60),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,Z6444,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R Z6724 u108 108),(R u1 Z45 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4651,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5372,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2927 113),(R (R Z5804 u60 60) u102 102),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4171 u112 112),Z7066,(R Z294 u72 72)⟩,⟨Z1304,(R Z5097 u112 112),Z1304,Z1304⟩,⟨(R Z2264 u12 12),(R Z5466 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3051,Z6035,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z543 76),Z4318,(R Z7556 u64 64),(R u76 Z543 76)⟩,⟨(R u93 Z1486 93),Z5194,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z5567 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,(R Z6250 u92 92),Z3333,Z3333⟩⟩,⟨⟨Z908,(R Z4474 u100 100),(R Z7790 u64 64),Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5275 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2659 120),(R (R Z5675 u102 102) u112 112),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3618,(R Z6526 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R Z6817 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1107 24),(R (R Z4699 u60 60) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2133,(R Z5403 u112 112),Z2133,Z2133⟩,⟨Z2979,(R Z5851 u60 60),Z2979,Z2979⟩⟩,⟨⟨(R u103 Z346 103),Z4198,Z7161,(R u103 Z346 103)⟩,⟨Z1353,Z5116,Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R Z5496 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6094,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4352 u112 112),(R (R Z7617 u64 64) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5212 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2524 49),(R Z5589 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3430,(R Z6360 u92 92),Z3430,Z3430⟩⟩,⟨⟨Z936,(R Z4515 u100 100),Z936,Z936⟩,⟨Z1737,(R (R Z5304 u60 60) u112 112),Z1737,Z1737⟩,⟨Z2742,(R Z5706 u60 60),Z2742,Z2742⟩,⟨Z3668,Z6552,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R Z6630 u108 108),(R u1 Z11 1)⟩,⟨Z989,(R (R Z4556 u100 100) u102 102),Z989,Z989⟩,⟨Z1828,Z5329,Z1828,Z1828⟩,⟨(R u120 Z2817 120),(R Z5738 u112 112),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u8 Z147 8),Z4130,(R Z6894 u108 108),(R u8 Z147 8)⟩,⟨Z1186,(R Z5063 u100 100),Z1186,Z1186⟩,⟨Z2187,Z5431,Z2187,Z2187⟩,⟨Z3012,Z5966,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z486 76),(R Z4242 u60 60),(R (R Z7352 u64 64) u92 92),(R u76 Z486 76)⟩,⟨Z1400,Z5146,Z1400,Z1400⟩,⟨(R u109 Z2362 109),Z5525,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3242,Z6150,Z3242,Z3242⟩⟩,⟨⟨(R Z748 u16 16),Z4400,(R (R Z7726 u64 64) u92 92),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5236,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R Z5620 u102 102) u112 112),Z2575,Z2575⟩,⟨Z3501,Z6410,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,Z6668,(R u65 Z31 65)⟩,⟨(R u24 Z1006 24),(R Z4599 u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1934,Z5352,Z1934,Z1934⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z5776 u60 60) u100 100),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4151 u100 100),(R Z7002 u108 108),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5083 u112 112),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2235,(R Z5451 u60 60),Z2235,Z2235⟩,⟨Z3037,Z6010,Z3037,Z3037⟩⟩,⟨⟨Z510,(R Z4274 u100 100),(R Z7516 u92 92),Z510⟩,⟨(R Z1435 u60 60),Z5177,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5545 u100 100),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3313 u112 112),Z6200,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4430 u100 100),(R Z7762 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5258 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2613 113),(R Z5654 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3581,(R Z6494 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,Z6746,(R u65 Z64 65)⟩,⟨(R u29 Z1051 29),(R Z4663 u60 60),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2015 103),(R (R Z5379 u60 60) u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2939 113),(R (R Z5810 u102 102) u112 112),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4180 u60 60),(R Z7118 u92 92),(R Z298 u102 102)⟩,⟨Z1316,Z5102,Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R Z5472 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3089,(R Z6058 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z547 76),Z4325,(R (R Z7587 u64 64) u92 92),(R u76 Z547 76)⟩,⟨(R u93 Z1490 93),(R Z5198 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R Z5572 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3351,(R Z6268 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z923,Z4488,(R Z7819 u108 108),Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5280 u102 102) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2672 120),(R Z5688 u112 112),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3633,(R (R Z6532 u64 64) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R Z6838 u64 64) u92 92),(R u1 Z101 1)⟩,⟨Z1127,(R Z4704 u112 112),Z1127,Z1127⟩,⟨Z2151,(R (R Z5409 u60 60) u112 112),Z2151,Z2151⟩,⟨Z2985,(R Z5856 u112 112),Z2985,Z2985⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4206,(R Z7208 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1357 u92 92),Z5125,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2324 109),(R Z5501 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3179 u64 64),Z6106,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4363,(R Z7688 u92 92),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5217 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),Z5596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,Z6368,Z3455,Z3455⟩⟩,⟨⟨Z959,(R Z4520 u102 102),Z959,Z959⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5311 u60 60),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2754,(R Z5711 u100 100),Z2754,Z2754⟩,⟨Z3675,Z6564,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R Z6640 u108 108),(R u65 Z19 65)⟩,⟨(R u24 Z994 24),(R Z4568 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1838,Z5334,Z1838,Z1838⟩,⟨(R u120 (R u103 Z2821 103) 120),(R (R Z5744 u60 60) u112 112),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u76 Z181 76),Z4134,Z6927,(R u76 Z181 76)⟩,⟨Z1193,(R Z5068 u112 112),Z1193,Z1193⟩,⟨Z2197,Z5436,Z2197,Z2197⟩,⟨(R Z3020 u60 60),Z5978,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z492,Z4247,(R Z7361 u64 64),Z492⟩,⟨Z1406,(R (R Z5154 u60 60) u100 100),Z1406,Z1406⟩,⟨(R u45 Z2383 45),Z5530,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3261,Z6160,Z3261,Z3261⟩⟩,⟨⟨(R u80 Z758 80),(R Z4404 u112 112),Z7735,(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5241,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R Z5635 u60 60),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,(R Z6424 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,Z6680,(R u1 Z37 1)⟩,⟨Z1018,(R (R Z4604 u102 102) u112 112),Z1018,Z1018⟩,⟨(R Z1946 u40 40),(R Z5360 u60 60),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2877 120),(R (R Z5786 u60 60) u100 100),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u8 Z249 8),Z4161,(R Z7017 u108 108),(R u8 Z249 8)⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨(R Z2239 u108 108),(R Z5455 u102 102),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3043,Z6018,Z3043,Z3043⟩⟩,⟨⟨Z530,Z4292,(R Z7524 u108 108),Z530⟩,⟨(R u29 Z1471 29),Z5182,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5550 u100 100),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3320,Z6212,Z3320,Z3320⟩⟩,⟨⟨Z894,(R Z4450 u112 112),(R Z7777 u108 108),Z894⟩,⟨Z1604,(R Z5263 u112 112),Z1604,Z1604⟩,⟨(R u113 Z2617 113),(R Z5660 u60 60),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R (R Z6506 u92 92) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3850,(R Z6778 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z4672,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2029 103),(R Z5384 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2953,(R Z5838 u112 112),Z2953,Z2953⟩⟩,⟨⟨(R u8 Z305 8),Z4187,(R (R Z7127 u64 64) u92 92),(R u8 Z305 8)⟩,⟨Z1327,(R Z5106 u102 102),Z1327,Z1327⟩,⟨(R u45 Z2312 45),(R (R Z5478 u60 60) u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6068,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z555,(R Z4332 u100 100),Z7595,Z555⟩,⟨(R u93 Z1494 93),(R Z5203 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R (R Z5578 u60 60) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3395,Z6280,Z3395,Z3395⟩⟩,⟨⟨Z927,(R Z4496 u112 112),(R Z7828 u108 108),Z927⟩,⟨Z1723,(R Z5293 u112 112),Z1723,Z1723⟩,⟨(R u49 Z2693 49),(R Z5693 u112 112),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3642,Z6536,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z6847 u64 64),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R Z4723 u60 60),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2158,(R Z5416 u60 60),Z2158,Z2158⟩,⟨Z2989,(R (R Z5866 u60 60) u112 112),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z4212,Z7248,(R u1 Z408 1)⟩,⟨Z1363,Z5131,Z1363,Z1363⟩,⟨Z2329,Z5508,Z2329,Z2329⟩,⟨Z3183,Z6118,Z3183,Z3183⟩⟩,⟨⟨(R Z694 u16 16),Z4370,(R (R Z7696 u64 64) u92 92),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),Z5222,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z5602,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,Z6380,Z3462,Z3462⟩⟩,⟨⟨Z969,(R Z4534 u112 112),Z969,Z969⟩,⟨(R Z1786 u39 39),Z5315,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2769,(R Z5716 u100 100),Z2769,Z2769⟩,⟨Z3710,(R Z6576 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R (R Z6651 u64 64) u108 108),(R u65 Z23 65)⟩,⟨Z998,(R (R Z4580 u60 60) u100 100),Z998,Z998⟩,⟨Z1871,Z5339,Z1871,Z1871⟩,⟨Z2828,(R Z5751 u60 60),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z200 1),Z4139,(R Z6964 u108 108),(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),Z5073,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,Z5441,Z2209,Z2209⟩,⟨Z3028,Z5990,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z498 76),Z4252,(R Z7381 u108 108),(R u76 Z498 76)⟩,⟨(R Z1410 u92 92),(R Z5159 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2395 45),Z5535,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3294,Z6180,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4414,(R Z7748 u108 108),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1568 29),Z5246,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2589 49),Z5642,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3545,Z6432,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z6700 u64 64),(R u1 Z41 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4616 u102 102),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1950 u40 40),Z5367,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z5799 u60 60) u102 102),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u8 Z263 8),Z4165,(R Z7042 u92 92),(R u8 Z263 8)⟩,⟨(R u93 Z1286 93),(R Z5092 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2244,(R Z5461 u60 60),Z2244,Z2244⟩,⟨Z3047,(R Z6026 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z538,Z4306,Z7533,Z538⟩,⟨(R u29 Z1476 29),(R Z5190 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2493 49),(R (R Z5556 u60 60) u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3326,Z6228,Z3326,Z3326⟩⟩,⟨⟨Z904,(R Z4459 u60 60),Z7783,Z904⟩,⟨(R u80 Z1642 80),(R (R Z5268 u100 100) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2651 u56 56),(R (R Z5669 u60 60) u100 100),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3613,(R Z6516 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z87,Z3856,Z6808,Z87⟩,⟨Z1095,Z4687,Z1095,Z1095⟩,⟨(R u109 Z2115 109),(R Z5389 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2973,(R (R Z5844 u60 60) u112 112),Z2973,Z2973⟩⟩,⟨⟨(R u103 Z342 103),Z4193,(R Z7144 u64 64),(R u103 Z342 103)⟩,⟨Z1341,(R Z5112 u60 60),Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R Z5491 u60 60),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6080,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u76 Z593 76),Z4344,Z7603,(R u76 Z593 76)⟩,⟨(R u93 Z1498 93),Z5208,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2519 113),(R Z5585 u60 60),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3424,(R Z6292 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z931,Z4505,Z7844,Z931⟩,⟨Z1731,(R Z5298 u112 112),Z1731,Z1731⟩,⟨(R u113 Z2713 113),(R (R Z5699 u60 60) u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3651,(R Z6544 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R Z6863 u108 108),(R u65 Z125 65)⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨Z2171,Z5420,Z2171,Z2171⟩,⟨Z2993,Z5898,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z447 65),(R Z4219 u102 102),(R Z7258 u108 108),(R u65 Z447 65)⟩,⟨Z1376,Z5136,Z1376,Z1376⟩,⟨(R u45 Z2333 45),(R Z5512 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,Z6130,Z3207,Z3207⟩⟩,⟨⟨(R u80 Z710 80),Z4380,(R (R Z7712 u92 92) u108 108),(R u80 Z710 80)⟩,⟨(R u93 Z1530 93),(R Z5226 u102 102),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),Z5607,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z6388,Z3488,Z3488⟩⟩,⟨⟨Z979,(R Z4542 u60 60),Z979,Z979⟩,⟨(R u103 Z1808 103),Z5320,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2778,(R (R Z5722 u60 60) u102 102),Z2778,Z2778⟩,⟨Z3718,Z6584,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3730,Z6596,(R u1 Z5 1)⟩,⟨Z985,Z4547,Z985,Z985⟩,⟨Z1822,Z5326,Z1822,Z1822⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z5735 u60 60),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z4126,(R Z6877 u64 64),(R u65 Z130 65)⟩,⟨(R u24 Z1158 24),Z5060,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2184 u108 108),(R Z5428 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2998,Z5960,Z2998,Z2998⟩⟩,⟨⟨Z478,(R Z4234 u112 112),(R Z7291 u64 64),Z478⟩,⟨Z1384,Z5142,Z1384,Z1384⟩,⟨(R u45 Z2338 45),Z5520,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),(R Z6144 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4394,(R Z7721 u92 92),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5233,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z5614 u60 60) u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z6400 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3771,Z6660,(R u65 Z28 65)⟩,⟨Z1003,(R Z4594 u102 102),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5347 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),(R (R Z5769 u100 100) u112 112),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4146,(R Z6994 u108 108),(R u65 Z221 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5079 u102 102),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2229,Z5447,Z2229,Z2229⟩,⟨Z3033,(R Z6004 u108 108),Z3033,Z3033⟩⟩,⟨⟨Z503,Z4266,Z7495,Z503⟩,⟨Z1418,(R Z5173 u112 112),Z1418,Z1418⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5541,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3303,Z6194,Z3303,Z3303⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4422,Z7755,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5255 u60 60),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2604 113),(R Z5651 u60 60),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3566,(R Z6445 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z61,Z3821,(R Z6730 u64 64),Z61⟩,⟨(R (R Z1041 u88 88) u92 92),Z4652,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5375 u100 100),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2928 113),(R Z5805 u102 102),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4172 u112 112),(R Z7096 u92 92),(R (R Z295 u72 72) u102 102)⟩,⟨Z1307,(R Z5099 u60 60),Z1307,Z1307⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5467 u100 100),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3079,Z6038,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z544 76),Z4319,Z7559,(R u76 Z544 76)⟩,⟨(R u93 Z1487 93),Z5195,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R Z5569 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z6252 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z920,(R Z4476 u100 100),(R Z7793 u64 64),Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5276 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2661 120),(R (R Z5677 u60 60) u102 102),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3619,(R Z6528 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z6829 u92 92),(R u1 Z92 1)⟩,⟨(R u24 Z1108 24),(R (R Z4700 u60 60) u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2136,(R Z5405 u60 60),Z2136,Z2136⟩,⟨Z2982,Z5852,Z2982,Z2982⟩⟩,⟨⟨(R Z347 u72 72),Z4199,Z7165,(R Z347 u72 72)⟩,⟨(R Z1354 u92 92),(R Z5117 u100 100),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2321 109),Z5497,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z6098 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4357 u60 60),Z7621,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5213 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2525 49),Z5592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,Z6362,Z3451,Z3451⟩⟩,⟨⟨Z941,(R Z4516 u100 100),Z941,Z941⟩,⟨Z1758,(R Z5305 u112 112),Z1758,Z1758⟩,⟨Z2743,Z5707,Z2743,Z2743⟩,⟨Z3671,Z6554,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z6632 u108 108),(R u1 Z15 1)⟩,⟨(R u24 Z990 24),(R Z4563 u100 100),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1832,(R Z5330 u100 100),Z1832,Z1832⟩,⟨(R u120 Z2818 120),(R Z5740 u60 60),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u8 Z160 8),Z4131,(R Z6900 u64 64),(R u8 Z160 8)⟩,⟨Z1187,(R Z5064 u102 102),Z1187,Z1187⟩,⟨(R Z2188 u108 108),Z5432,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3016,Z5968,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z488 76),(R Z4243 u60 60),Z7353,(R u76 Z488 76)⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨(R u109 Z2365 109),Z5526,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3258,Z6152,Z3258,Z3258⟩⟩,⟨⟨(R u80 Z755 80),(R Z4401 u112 112),(R (R Z7729 u64 64) u92 92),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),(R Z5237 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R (R Z5622 u60 60) u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3503,Z6412,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R Z6672 u64 64),(R u65 Z32 65)⟩,⟨(R u24 Z1007 24),(R Z4600 u102 102),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1941,(R Z5353 u100 100),Z1941,Z1941⟩,⟨(R u120 Z2871 120),(R Z5777 u100 100),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u100 100),Z7003,(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5085 u60 60),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2236 u108 108),Z5452,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3038,Z6012,Z3038,Z3038⟩⟩,⟨⟨Z512,(R Z4275 u100 100),(R Z7517 u92 92),Z512⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5178 u112 112),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5546 u100 100) u112 112),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3317,(R Z6206 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4432 u100 100),(R Z7765 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5259 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),Z5656,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,(R Z6496 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R Z6747 u64 64),(R u65 Z65 65)⟩,⟨Z1065,Z4667,Z1065,Z1065⟩,⟨(R u103 Z2016 103),(R Z5380 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2942,(R (R Z5814 u60 60) u102 102),Z2942,Z2942⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4183,(R (R Z7121 u92 92) u108 108),(R (R Z299 u72 72) u102 102)⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨(R u45 Z2302 45),(R Z5474 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3100 u92 92),Z6062,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u76 Z548 76),Z4326,Z7588,(R u76 Z548 76)⟩,⟨(R u93 Z1491 93),(R Z5199 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R Z5574 u60 60),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3352,Z6272,Z3352,Z3352⟩⟩,⟨⟨Z924,(R Z4493 u112 112),(R (R Z7822 u64 64) u108 108),Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5282 u60 60) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2678 u100 100),(R Z5690 u60 60),(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3637,Z6533,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,Z6839,(R u1 Z102 1)⟩,⟨Z1140,(R Z4706 u112 112),Z1140,Z1140⟩,⟨Z2152,(R Z5410 u112 112),Z2152,Z2152⟩,⟨Z2986,(R Z5860 u60 60),Z2986,Z2986⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4207,Z7209,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1358,Z5126,Z1358,Z1358⟩,⟨(R u109 Z2325 109),(R Z5502 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z6108,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4366,(R (R Z7690 u92 92) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5219 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z5597,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,(R Z6374 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z960,Z4527,Z960,Z960⟩,⟨(R Z1762 u100 100),Z5312,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2757 u56 56),(R (R Z5712 u100 100) u112 112),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3677,(R Z6566 u64 64),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z6644 u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z995 24),(R (R Z4571 u100 100) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1839 u40 40),(R Z5335 u112 112),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u120 Z2822 120),(R Z5745 u112 112),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z4135,Z6946,(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1195 u88 88),(R Z5070 u60 60),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2198,Z5437,Z2198,Z2198⟩,⟨(R Z3021 u60 60),Z5980,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z495,Z4248,(R Z7363 u108 108),Z495⟩,⟨(R Z1407 u92 92),(R Z5155 u100 100),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2385 45),Z5531,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,(R Z6168 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z776,(R Z4409 u60 60),Z7736,Z776⟩,⟨(R u29 Z1565 29),(R Z5242 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),(R Z5638 u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3519,Z6426,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R Z6688 u64 64),(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4611 u60 60) u102 102),Z1019,Z1019⟩,⟨(R Z1947 u40 40),Z5361,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z5787 u60 60) u100 100),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u8 Z260 8),Z4162,(R Z7018 u108 108),(R u8 Z260 8)⟩,⟨(R u29 Z1255 29),Z5089,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u108 108),Z5457,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3044,Z6020,Z3044,Z3044⟩⟩,⟨⟨Z531,(R Z4294 u112 112),Z7525,Z531⟩,⟨(R u29 Z1472 29),(R (R Z5184 u60 60) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5552 u102 102),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3323,Z6216,Z3323,Z3323⟩⟩,⟨⟨Z900,(R Z4451 u112 112),(R Z7778 u108 108),Z900⟩,⟨Z1606,(R Z5265 u60 60),Z1606,Z1606⟩,⟨Z2628,Z5661,Z2628,Z2628⟩,⟨Z3591,(R (R Z6508 u92 92) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3852,(R Z6795 u92 92),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z4675 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,(R (R Z5385 u102 102) u112 112),Z2083,Z2083⟩,⟨Z2964,(R Z5840 u60 60),Z2964,Z2964⟩⟩,⟨⟨(R u8 Z308 8),Z4188,(R Z7130 u108 108),(R u8 Z308 8)⟩,⟨Z1329,Z5108,Z1329,Z1329⟩,⟨(R u109 Z2313 109),(R Z5479 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6074 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z557,(R Z4334 u102 102),(R Z7596 u64 64),Z557⟩,⟨(R u93 Z1495 93),(R Z5205 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z5579 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3413,Z6284,Z3413,Z3413⟩⟩,⟨⟨Z928,(R Z4501 u60 60),(R (R Z7829 u64 64) u108 108),Z928⟩,⟨Z1725,(R Z5295 u60 60),Z1725,Z1725⟩,⟨(R u49 Z2694 49),(R Z5695 u60 60),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3644,(R Z6541 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R Z6849 u108 108),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R Z4724 u60 60),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2159,Z5417,Z2159,Z2159⟩,⟨Z2990,(R (R Z5867 u60 60) u112 112),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),(R Z4215 u100 100),(R Z7250 u108 108),(R u1 Z414 1)⟩,⟨Z1368,Z5132,Z1368,Z1368⟩,⟨(R u45 Z2330 45),Z5509,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,Z6120,Z3195,Z3195⟩⟩,⟨⟨(R Z695 u16 16),Z4374,(R (R Z7698 u92 92) u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1527 93),Z5223,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),(R Z5603 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,Z6382,Z3463,Z3463⟩⟩,⟨⟨Z970,(R Z4535 u112 112),Z970,Z970⟩,⟨(R Z1787 u39 39),Z5316,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2771 120),(R Z5718 u102 102),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3712,Z6578,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R (R Z6652 u64 64) u108 108),(R u65 Z24 65)⟩,⟨Z999,(R Z4583 u100 100),Z999,Z999⟩,⟨(R u45 Z1879 45),Z5340,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2829 103),Z5752,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u1 Z201 1),Z4140,Z6966,(R u1 Z201 1)⟩,⟨(R Z1199 u88 88),Z5074,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,Z5442,Z2210,Z2210⟩,⟨Z3029,Z5992,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z499 76),Z4254,(R (R Z7382 u64 64) u108 108),(R u76 Z499 76)⟩,⟨(R Z1411 u92 92),(R (R Z5160 u102 102) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2398 45),Z5536,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u120 Z3295 120),Z6182,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4415,(R Z7749 u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1569 29),Z5247,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2590 49),(R (R Z5644 u60 60) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,Z6434,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R Z6708 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4618 u102 102),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5368 u112 112),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2893,(R Z5800 u102 102),Z2893,Z2893⟩⟩,⟨⟨Z267,Z4167,Z7051,Z267⟩,⟨(R u93 Z1287 93),(R Z5093 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2247,Z5462,Z2247,Z2247⟩,⟨Z3048,(R Z6028 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z539 76),Z4310,(R Z7538 u64 64),(R u76 Z539 76)⟩,⟨(R u29 Z1483 29),(R Z5191 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2497 49),(R Z5557 u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R Z6232 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z905,Z4462,Z7784,Z905⟩,⟨(R u80 Z1648 80),(R Z5270 u100 100),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2652 u60 60),(R Z5671 u100 100),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3614,(R Z6518 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3857,Z6809,Z88⟩,⟨(R u24 Z1096 24),Z4688,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2116 109),Z5397,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2975,(R Z5845 u112 112),Z2975,Z2975⟩⟩,⟨⟨Z343,Z4194,(R Z7152 u108 108),Z343⟩,⟨Z1342,Z5113,Z1342,Z1342⟩,⟨(R u109 Z2317 109),Z5492,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6082,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4348,(R Z7604 u64 64),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1499 93),Z5209,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2521 113),Z5586,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3425,Z6350,Z3425,Z3425⟩⟩,⟨⟨Z932,Z4506,Z7846,Z932⟩,⟨Z1733,(R Z5300 u60 60),Z1733,Z1733⟩,⟨(R u113 Z2719 113),(R Z5700 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3656,Z6546,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z6865 u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1151 24),Z4731,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2179,(R Z5422 u102 102),Z2179,Z2179⟩,⟨Z2994,(R Z5926 u108 108),Z2994,Z2994⟩⟩,⟨⟨Z455,(R Z4220 u102 102),Z7259,Z455⟩,⟨Z1380,Z5137,Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z5514,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,Z6132,Z3208,Z3208⟩⟩,⟨⟨(R u80 Z712 80),(R Z4384 u100 100),(R (R Z7714 u92 92) u108 108),(R u80 Z712 80)⟩,⟨(R u93 Z1531 93),Z5228,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R (R Z5608 u100 100) u102 102),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z6392,Z3489,Z3489⟩⟩,⟨⟨Z980,(R Z4543 u60 60),Z980,Z980⟩,⟨(R u103 Z1809 103),Z5321,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2785 u102 102),(R Z5723 u102 102),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3719,Z6586,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z6599 u64 64),(R u1 Z6 1)⟩,⟨Z986,Z4550,Z986,Z986⟩,⟨Z1826,Z5327,Z1826,Z1826⟩,⟨(R u120 Z2815 120),Z5736,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z139,Z4127,(R Z6880 u64 64),Z139⟩,⟨Z1161,Z5061,Z1161,Z1161⟩,⟨(R Z2185 u108 108),Z5429,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2999,Z5962,Z2999,Z2999⟩⟩,⟨⟨Z479,(R Z4235 u112 112),Z7315,Z479⟩,⟨Z1385,(R Z5143 u112 112),Z1385,Z1385⟩,⟨(R u45 Z2339 45),Z5521,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),Z6146,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4396,(R (R Z7722 u64 64) u92 92),(R Z746 u16 16)⟩,⟨(R u93 Z1536 93),Z5234,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),(R Z5615 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z6406 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3773,Z6664,(R u65 Z29 65)⟩,⟨Z1004,(R Z4595 u102 102),Z1004,Z1004⟩,⟨Z1930,(R Z5349 u60 60),Z1930,Z1930⟩,⟨(R u120 Z2867 120),(R Z5772 u100 100),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4147,Z6996,(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5081,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2230,Z5448,Z2230,Z2230⟩,⟨Z3034,Z6006,Z3034,Z3034⟩⟩,⟨⟨Z504,Z4270,Z7496,Z504⟩,⟨Z1424,(R Z5175 u60 60),Z1424,Z1424⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5542 u100 100) u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u120 Z3305 120),Z6196,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4425,(R Z7758 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5256,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z5652,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,(R Z6447 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3822,(R Z6737 u92 92),(R u65 Z62 65)⟩,⟨Z1042,(R Z4655 u112 112),Z1042,Z1042⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5376 u100 100),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2933 113),(R (R (R Z5808 u60 60) u102 102) u112 112),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4177 u60 60),Z7105,(R (R Z296 u72 72) u102 102)⟩,⟨Z1310,Z5100,Z1310,Z1310⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5470 u60 60) u100 100),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3080,Z6046,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z545 76),Z4321,(R Z7582 u92 92),(R u76 Z545 76)⟩,⟨(R u93 Z1488 93),Z5196,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z5570,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z6256,Z3339,Z3339⟩⟩,⟨⟨Z921,(R Z4478 u102 102),(R Z7795 u64 64),Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5278 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2665 120),(R Z5678 u102 102),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3620,(R (R Z6530 u64 64) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,(R (R Z6832 u92 92) u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1111 24),(R Z4702 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2146,Z5406,Z2146,Z2146⟩,⟨Z2983,(R (R Z5854 u60 60) u112 112),Z2983,Z2983⟩⟩,⟨⟨(R u8 Z354 8),Z4202,(R Z7169 u64 64),(R u8 Z354 8)⟩,⟨(R Z1355 u92 92),(R Z5122 u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2322 109),Z5498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3175,(R Z6100 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4358 u60 60),(R Z7622 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),Z5215,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),(R Z5593 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,Z6364,Z3452,Z3452⟩⟩,⟨⟨Z957,(R Z4517 u102 102),Z957,Z957⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5306 u112 112),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2751,(R (R Z5708 u100 100) u102 102),Z2751,Z2751⟩,⟨Z3672,Z6556,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z6634 u108 108),(R u1 Z16 1)⟩,⟨Z991,(R Z4564 u100 100),Z991,Z991⟩,⟨Z1833,(R Z5331 u102 102),Z1833,Z1833⟩,⟨(R u120 (R u103 Z2819 103) 120),Z5741,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z165 u12 12),Z4132,Z6903,(R Z165 u12 12)⟩,⟨Z1191,Z5066,Z1191,Z1191⟩,⟨Z2189,(R Z5433 u100 100),Z2189,Z2189⟩,⟨Z3017,Z5974,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z489 76),(R Z4244 u60 60),Z7356,(R u76 Z489 76)⟩,⟨Z1403,(R (R Z5148 u100 100) u102 102),Z1403,Z1403⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z5527 u112 112),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3259,Z6154,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z756 80),(R Z4402 u112 112),(R (R Z7731 u64 64) u92 92),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),(R Z5238 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R Z5624 u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z6414,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,Z6674,(R u65 Z34 65)⟩,⟨(R u24 Z1008 24),(R (R Z4602 u102 102) u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1943,Z5357,Z1943,Z1943⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z5781 u100 100) u112 112),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z244,(R Z4155 u102 102),(R Z7008 u64 64),Z244⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5086,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2237 u108 108),Z5453,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3041,Z6014,Z3041,Z3041⟩⟩,⟨⟨Z524,(R Z4276 u100 100),(R (R Z7521 u64 64) u92 92),Z524⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5180 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5548 u60 60) u100 100),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R Z6208 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4436 u102 102),(R Z7767 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5261,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),Z5657,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3585,(R Z6498 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,Z6766,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4670,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),(R Z5381 u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,(R (R Z5815 u60 60) u102 102),Z2946,Z2946⟩⟩,⟨⟨Z300,Z4184,(R Z7123 u92 92),Z300⟩,⟨Z1322,Z5104,Z1322,Z1322⟩,⟨(R u45 Z2303 45),(R Z5475 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6064,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z550,Z4328,(R Z7590 u108 108),Z550⟩,⟨(R u93 Z1492 93),Z5201,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z5575,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,Z6274,Z3357,Z3357⟩⟩,⟨⟨Z925,(R Z4494 u112 112),(R Z7825 u108 108),Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5283 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z5691,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3639,Z6534,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R Z6841 u108 108),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),(R Z4707 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2156,(R Z5411 u112 112),Z2156,Z2156⟩,⟨Z2987,(R Z5861 u60 60),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4210,(R Z7246 u92 92),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1359 u92 92),Z5127,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2326 109),(R Z5506 u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),Z6114,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z671,Z4368,(R Z7691 u92 92),Z671⟩,⟨(R u29 Z1508 29),Z5220,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),(R Z5599 u102 102),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,(R Z6376 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z967,Z4529,Z967,Z967⟩,⟨(R Z1763 u102 102),Z5313,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2762 120),(R (R Z5714 u60 60) u100 100),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3707,(R Z6567 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z6648 u108 108),(R u65 Z21 65)⟩,⟨(R u24 Z996 24),(R (R Z4572 u100 100) u112 112),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1840 u40 40),(R Z5337 u60 60),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z5746 u112 112),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z194,Z4136,Z6954,Z194⟩,⟨(R Z1196 u88 88),Z5071,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2199,(R Z5438 u112 112),Z2199,Z2199⟩,⟨(R Z3023 u60 60),(R Z5986 u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),Z4250,Z7364,(R u76 Z496 76)⟩,⟨(R Z1408 u92 92),(R Z5156 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2386 45),(R Z5532 u100 100),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3291,Z6172,Z3291,Z3291⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4410 u60 60),Z7737,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5244 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),(R Z5640 u60 60),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3524,Z6428,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,Z6692,(R u1 Z39 1)⟩,⟨Z1025,(R (R Z4612 u60 60) u102 102),Z1025,Z1025⟩,⟨(R Z1948 u40 40),Z5362,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z5788 u100 100),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u8 Z261 8),Z4163,(R (R Z7021 u64 64) u108 108),(R u8 Z261 8)⟩,⟨Z1278,Z5090,Z1278,Z1278⟩,⟨Z2241,Z5458,Z2241,Z2241⟩,⟨Z3045,Z6022,Z3045,Z3045⟩⟩,⟨⟨(R Z533 u12 12),(R Z4295 u112 112),(R Z7530 u64 64),(R Z533 u12 12)⟩,⟨(R u29 Z1473 29),(R Z5185 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R Z5553 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,Z6218,Z3324,Z3324⟩⟩,⟨⟨Z901,(R Z4452 u112 112),(R (R Z7781 u64 64) u108 108),Z901⟩,⟨(R u24 Z1611 24),Z5266,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R (R Z2649 u56 56) u60 60),Z5662,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3595,(R Z6510 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R Z6805 u64 64),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z4676 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),(R (R Z5387 u60 60) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2965,Z5841,Z2965,Z2965⟩⟩,⟨⟨Z340,Z4190,Z7135,Z340⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R Z5480 u102 102),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z6076 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z564,(R Z4336 u102 102),(R Z7598 u108 108),Z564⟩,⟨(R u93 Z1496 93),Z5206,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R Z5580 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,Z6286,Z3417,Z3417⟩⟩,⟨⟨Z929,(R Z4502 u60 60),(R (R Z7831 u64 64) u108 108),Z929⟩,⟨Z1729,Z5296,Z1729,Z1729⟩,⟨(R u49 Z2700 49),Z5696,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3647,(R Z6542 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,Z6850,(R u65 Z117 65)⟩,⟨Z1146,(R Z4726 u60 60),Z1146,Z1146⟩,⟨Z2161,Z5418,Z2161,Z2161⟩,⟨Z2991,(R Z5868 u112 112),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z434 65),(R Z4216 u100 100),Z7251,(R u65 Z434 65)⟩,⟨Z1369,(R Z5133 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z5510,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R Z6126 u92 92),Z3205,Z3205⟩⟩,⟨⟨Z696,Z4377,(R Z7699 u92 92),Z696⟩,⟨(R u93 Z1528 93),Z5224,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z5605 u60 60),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z6384,Z3465,Z3465⟩⟩,⟨⟨Z971,(R Z4536 u112 112),Z971,Z971⟩,⟨(R Z1788 u39 39),(R Z5317 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2773 120),(R Z5719 u102 102),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3715,Z6580,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z6654,(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),(R Z4584 u100 100),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u45 Z1880 45),Z5341,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2830 103),(R (R (R Z5758 u60 60) u100 100) u102 102),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z206 1),Z4142,(R (R Z6985 u92 92) u108 108),(R u1 Z206 1)⟩,⟨Z1200,Z5075,Z1200,Z1200⟩,⟨Z2211,Z5443,Z2211,Z2211⟩,⟨Z3030,Z5994,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z500 76),Z4256,Z7386,(R u76 Z500 76)⟩,⟨Z1412,(R (R Z5162 u60 60) u102 102),Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5537 u112 112),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3297,Z6184,Z3297,Z3297⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4416,(R Z7750 u108 108),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1580 93),(R Z5249 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2591 49),(R Z5645 u112 112),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3555,Z6436,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R Z6711 u64 64),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),(R Z4619 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5370 u60 60),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u49 Z2895 49),(R Z5801 u102 102),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z281,Z4168,Z7059,Z281⟩,⟨(R u93 Z1292 93),Z5095,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,Z5463,Z2253,Z2253⟩,⟨Z3049,Z6030,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z541 76),Z4314,(R Z7546 u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1484 93),Z5192,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2500 49),(R Z5558 u102 102),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3330,Z6240,Z3330,Z3330⟩⟩,⟨⟨Z906,Z4466,(R Z7786 u64 64),Z906⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5272 u100 100) u112 112),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z5673 u102 102),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3615,(R Z6520 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R Z6811 u108 108),(R u1 Z89 1)⟩,⟨(R u24 Z1099 24),Z4691,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z2121 109),Z5401,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,(R Z5846 u112 112),Z2976,Z2976⟩⟩,⟨⟨(R u103 Z344 103),Z4196,(R Z7156 u108 108),(R u103 Z344 103)⟩,⟨Z1343,Z5114,Z1343,Z1343⟩,⟨(R u109 Z2318 109),Z5493,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6084,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4350 u112 112),(R Z7612 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1500,Z5210,Z1500,Z1500⟩,⟨Z2522,Z5587,Z2522,Z2522⟩,⟨Z3427,Z6352,Z3427,Z3427⟩⟩,⟨⟨Z933,Z4507,(R Z7847 u64 64),Z933⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨Z2731,(R Z5701 u112 112),Z2731,Z2731⟩,⟨Z3663,Z6548,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R (R Z6868 u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z1152 24),Z5057,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2180,Z5424,Z2180,Z2180⟩,⟨Z2995,Z5954,Z2995,Z2995⟩⟩,⟨⟨Z459,Z4226,(R Z7264 u64 64),Z459⟩,⟨Z1381,(R Z5138 u100 100),Z1381,Z1381⟩,⟨(R u45 Z2335 45),(R Z5516 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6134,Z3209,Z3209⟩⟩,⟨⟨Z715,(R Z4386 u102 102),(R (R Z7715 u92 92) u108 108),Z715⟩,⟨(R u93 Z1532 93),Z5229,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R Z5610 u100 100),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z6396,Z3491,Z3491⟩⟩,⟨⟨Z981,(R Z4544 u60 60),Z981,Z981⟩,⟨(R Z1815 u100 100),(R Z5322 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2787,(R Z5724 u102 102),Z2787,Z2787⟩,⟨Z3722,Z6588,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z6600 u64 64),(R u1 Z9 1)⟩,⟨Z988,Z4551,Z988,Z988⟩,⟨Z1827,Z5328,Z1827,Z1827⟩,⟨(R u120 (R u103 Z2816 103) 120),Z5737,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z141,Z4128,(R Z6882 u64 64),Z141⟩,⟨Z1167,Z5062,Z1167,Z1167⟩,⟨(R Z2186 u108 108),Z5430,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3011,Z5964,Z3011,Z3011⟩⟩,⟨⟨(R Z483 u12 12),(R Z4236 u112 112),Z7323,(R Z483 u12 12)⟩,⟨Z1386,(R Z5145 u60 60),Z1386,Z1386⟩,⟨(R u109 Z2361 109),(R Z5522 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3237,Z6148,Z3237,Z3237⟩⟩,⟨⟨(R Z747 u16 16),Z4399,(R Z7725 u92 92),(R Z747 u16 16)⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨Z2574,(R Z5616 u100 100),Z2574,Z2574⟩,⟨Z3500,(R Z6408 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,Z6666,(R u65 Z30 65)⟩,⟨Z1005,(R Z4596 u102 102),Z1005,Z1005⟩,⟨Z1931,Z5351,Z1931,Z1931⟩,⟨(R u120 Z2868 120),(R Z5773 u100 100),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4148,(R Z7000 u64 64),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5082,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2232,(R Z5449 u112 112),Z2232,Z2232⟩,⟨Z3035,Z6008,Z3035,Z3035⟩⟩,⟨⟨Z505,(R Z4273 u100 100),(R Z7500 u64 64),Z505⟩,⟨(R Z1434 u12 12),Z5176,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2424 109),(R Z5544 u100 100),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u120 Z3308 120),Z6198,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4426,Z7761,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5257,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),(R Z5653 u100 100),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,(R Z6448 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z6741 u108 108),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z4656 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5377 u100 100) u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2934 113),(R (R Z5809 u102 102) u112 112),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4179 u60 60),(R Z7106 u64 64),(R (R Z297 u72 72) u102 102)⟩,⟨Z1311,Z5101,Z1311,Z1311⟩,⟨(R u45 Z2297 45),(R Z5471 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3083,Z6050,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z546 76),Z4322,(R Z7586 u92 92),(R u76 Z546 76)⟩,⟨(R u93 Z1489 93),Z5197,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z5571,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3341,Z6260,Z3341,Z3341⟩⟩,⟨⟨Z922,Z4486,(R Z7818 u108 108),Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5279 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2667 120),(R Z5679 u102 102),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3632,(R (R Z6531 u64 64) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R Z6833 u92 92),(R u1 Z100 1)⟩,⟨Z1114,(R Z4703 u112 112),Z1114,Z1114⟩,⟨Z2150,Z5407,Z2150,Z2150⟩,⟨Z2984,(R Z5855 u112 112),Z2984,Z2984⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4203,Z7186,(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1356 u92 92),(R Z5124 u60 60),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z5500 u60 60) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,Z6102,Z3176,Z3176⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4362,Z7625,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),(R Z5595 u60 60),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,Z6366,Z3454,Z3454⟩⟩,⟨⟨Z958,(R Z4518 u102 102),Z958,Z958⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5310 u60 60),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2752,(R Z5710 u100 100),Z2752,Z2752⟩,⟨Z3674,Z6560,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z6636 u108 108),(R u1 Z18 1)⟩,⟨Z992,(R Z4567 u100 100),Z992,Z992⟩,⟨Z1834,Z5333,Z1834,Z1834⟩,⟨(R u120 Z2820 120),Z5742,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u76 Z175 76),Z4133,Z6912,(R u76 Z175 76)⟩,⟨Z1192,Z5067,Z1192,Z1192⟩,⟨Z2192,(R Z5434 u102 102),Z2192,Z2192⟩,⟨Z3018,Z5976,Z3018,Z3018⟩⟩,⟨⟨Z491,Z4246,Z7360,Z491⟩,⟨Z1404,(R (R Z5152 u100 100) u112 112),Z1404,Z1404⟩,⟨Z2382,(R Z5529 u60 60),Z2382,Z2382⟩,⟨Z3260,Z6156,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z757 80),(R Z4403 u112 112),(R Z7734 u108 108),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),Z5240,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R Z5633 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z6416,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3797,Z6676,Z35⟩,⟨Z1009,(R (R Z4603 u102 102) u112 112),Z1009,Z1009⟩,⟨(R Z1945 u40 40),(R Z5358 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z5782 u100 100) u112 112),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z247,(R Z4156 u102 102),(R Z7016 u108 108),Z247⟩,⟨(R (R u24 Z1223 24) u56 56),Z5087,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R Z2238 u108 108),(R Z5454 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3042,Z6016,Z3042,Z3042⟩⟩,⟨⟨Z525,Z4288,Z7522,Z525⟩,⟨(R u29 Z1468 29),Z5181,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5549 u100 100),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3319,Z6210,Z3319,Z3319⟩⟩,⟨⟨Z883,Z4448,(R Z7776 u108 108),Z883⟩,⟨(R u93 Z1595 93),Z5262,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2616 113),(R Z5658 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3587,(R Z6500 u92 92),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,Z6770,(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4671,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),(R Z5383 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2952,(R Z5816 u102 102),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z302 8),Z4186,(R Z7126 u92 92),(R u8 Z302 8)⟩,⟨Z1323,(R Z5105 u100 100),Z1323,Z1323⟩,⟨(R u45 Z2306 45),(R (R Z5476 u102 102) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6066,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z554,(R Z4329 u100 100),Z7591,Z554⟩,⟨(R u93 Z1493 93),Z5202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z5576,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,Z6276,Z3359,Z3359⟩⟩,⟨⟨Z926,(R Z4495 u112 112),(R (R Z7826 u64 64) u108 108),Z926⟩,⟨Z1712,(R Z5284 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2688 49),Z5692,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3641,Z6535,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z6842,(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R Z4708 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2157,(R Z5415 u60 60),Z2157,Z2157⟩,⟨Z2988,Z5862,Z2988,Z2988⟩⟩,⟨⟨Z406,Z4211,(R (R Z7247 u64 64) u92 92),Z406⟩,⟨Z1360,(R Z5129 u102 102),Z1360,Z1360⟩,⟨(R u109 Z2328 109),(R Z5507 u60 60),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),Z6116,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4369,(R Z7695 u92 92),(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),Z5221,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),Z5601,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,Z6378,Z3460,Z3460⟩⟩,⟨⟨Z968,Z4531,Z968,Z968⟩,⟨Z1765,Z5314,Z1765,Z1765⟩,⟨(R u120 Z2764 120),(R Z5715 u100 100),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3708,(R Z6568 u64 64),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z6650 u64 64) u108 108),(R u65 Z22 65)⟩,⟨Z997,(R (R Z4579 u60 60) u100 100),Z997,Z997⟩,⟨(R Z1844 u40 40),Z5338,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u103 Z2827 103),(R Z5750 u60 60),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4137,(R Z6958 u64 64),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5072,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2205,(R Z5440 u60 60),Z2205,Z2205⟩,⟨Z3026,(R Z5988 u92 92),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z497 76),Z4251,(R Z7369 u64 64),(R u76 Z497 76)⟩,⟨(R Z1409 u92 92),(R Z5158 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2394 45),(R Z5533 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3292 120),Z6178,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u80 Z806 80),Z4413,(R Z7740 u64 64),(R u80 Z806 80)⟩,⟨(R u29 Z1567 29),Z5245,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2588 49),Z5641,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3525,Z6430,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,Z6696,(R u1 Z40 1)⟩,⟨Z1031,(R Z4615 u102 102),Z1031,Z1031⟩,⟨Z1949,(R Z5363 u100 100),Z1949,Z1949⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R Z5797 u102 102) u112 112),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u8 Z262 8),Z4164,Z7029,(R u8 Z262 8)⟩,⟨(R u93 Z1281 93),Z5091,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2243,(R Z5459 u112 112),Z2243,Z2243⟩,⟨Z3046,Z6024,Z3046,Z3046⟩⟩,⟨⟨(R Z536 u12 12),(R Z4296 u112 112),(R Z7532 u108 108),(R Z536 u12 12)⟩,⟨(R u29 Z1475 29),(R Z5186 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2491 49),(R (R Z5554 u102 102) u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3325,Z6224,Z3325,Z3325⟩⟩,⟨⟨Z903,(R Z4458 u60 60),Z7782,Z903⟩,⟨(R (R Z1629 u16 16) u64 64),Z5267,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z5666 u100 100),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3596,(R Z6512 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R Z6807 u92 92),(R u65 Z71 65)⟩,⟨Z1091,(R Z4683 u60 60),Z1091,Z1091⟩,⟨(R u109 Z2110 109),(R Z5388 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),Z5842,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4192,(R Z7136 u64 64),(R u103 Z341 103)⟩,⟨Z1332,(R Z5110 u112 112),Z1332,Z1332⟩,⟨(R u109 Z2315 109),(R Z5489 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6078,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4342,Z7599,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1497 93),Z5207,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z5584 u60 60),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3418,Z6288,Z3418,Z3418⟩⟩,⟨⟨Z930,(R Z4503 u60 60),Z7835,Z930⟩,⟨Z1730,Z5297,Z1730,Z1730⟩,⟨(R u113 Z2708 113),Z5697,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3649,(R Z6543 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R Z6855 u64 64),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),(R Z4727 u60 60),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z5419,Z2170,Z2170⟩,⟨Z2992,(R Z5872 u60 60),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R Z4218 u102 102),(R Z7256 u64 64),(R u65 Z441 65)⟩,⟨Z1370,(R Z5135 u60 60),Z1370,Z1370⟩,⟨(R u45 Z2332 45),(R Z5511 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,(R Z6128 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z708 80),Z4378,(R (R Z7704 u64 64) u92 92),(R u80 Z708 80)⟩,⟨(R u93 Z1529 93),(R Z5225 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),Z5606,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z6386,Z3467,Z3467⟩⟩,⟨⟨Z972,(R Z4541 u60 60),Z972,Z972⟩,⟨Z1789,(R Z5318 u102 102),Z1789,Z1789⟩,⟨(R u120 Z2775 120),(R (R Z5720 u102 102) u112 112),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3716,Z6582,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,Z6656,(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),(R Z4587 u100 100),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1894 u39 39),(R Z5342 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2831,(R (R Z5760 u100 100) u102 102),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z207 1),Z4143,(R Z6987 u92 92),(R u1 Z207 1)⟩,⟨(R u24 Z1202 24),Z5076,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2212,(R Z5444 u100 100),Z2212,Z2212⟩,⟨Z3031,Z5996,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z501 76),Z4258,Z7390,(R u76 Z501 76)⟩,⟨Z1414,(R Z5163 u102 102),Z1414,Z1414⟩,⟨(R u109 Z2420 109),(R Z5539 u60 60),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u120 Z3299 120),(R Z6190 u92 92),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4418,(R (R Z7753 u64 64) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5251,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2602 113),(R Z5646 u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3559,Z6440,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R Z6712 u64 64),(R u1 Z44 1)⟩,⟨(R Z1039 u92 92),(R Z4620 u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5371,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2921 113),(R (R Z5802 u102 102) u112 112),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z290,(R Z4170 u112 112),(R Z7061 u108 108),Z290⟩,⟨(R u93 Z1293 93),Z5096,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2263 u60 60),(R (R Z5464 u100 100) u102 102),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3050,Z6034,Z3050,Z3050⟩⟩,⟨⟨(R u76 Z542 76),Z4316,(R (R Z7551 u64 64) u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1485 93),Z5193,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),Z5566,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3331,Z6244,Z3331,Z3331⟩⟩,⟨⟨Z907,Z4469,Z7789,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5274 u60 60) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z5674 u102 102),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3616,(R Z6524 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,Z6812,(R u1 Z90 1)⟩,⟨Z1102,Z4692,Z1102,Z1102⟩,⟨(R u109 Z2122 109),Z5402,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,(R Z5850 u60 60),Z2978,Z2978⟩⟩,⟨⟨(R u103 Z345 103),Z4197,(R (R Z7157 u64 64) u108 108),(R u103 Z345 103)⟩,⟨Z1351,Z5115,Z1351,Z1351⟩,⟨(R u109 Z2319 109),(R Z5494 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6086,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4351 u112 112),(R Z7614 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),Z5211,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),(R Z5588 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3428,(R Z6358 u92 92),Z3428,Z3428⟩⟩,⟨⟨Z934,Z4510,Z934,Z934⟩,⟨Z1736,Z5302,Z1736,Z1736⟩,⟨Z2734,(R Z5705 u60 60),Z2734,Z2734⟩,⟨Z3665,Z6550,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R Z6873 u64 64),(R u65 Z128 65)⟩,⟨(R u24 Z1154 24),Z5058,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2182,Z5425,Z2182,Z2182⟩,⟨Z2996,Z5956,Z2996,Z2996⟩⟩,⟨⟨Z466,Z4227,(R (R Z7277 u64 64) u108 108),Z466⟩,⟨Z1382,(R Z5139 u102 102),Z1382,Z1382⟩,⟨(R u45 Z2336 45),(R Z5518 u60 60),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6136,Z3211,Z3211⟩⟩,⟨⟨Z722,(R Z4388 u102 102),(R (R Z7716 u92 92) u108 108),Z722⟩,⟨(R u93 Z1533 93),(R Z5230 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R Z5611 u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z6398 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z983,Z4545,Z983,Z983⟩,⟨Z1820,(R Z5324 u60 60),Z1820,Z1820⟩,⟨Z2802,Z5732,Z2802,Z2802⟩,⟨Z3726,Z6592,Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39823 ok39823)
