import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 140754334302278) (lf 57349)) (node (lf 1417261) (lf 16644333664) (lf 1153012775078117412) (lf 1417261)) (node (lf 121510062301381) (lf 131954818023464) (lf 121510062301381) (lf 121510062301381)) (node (lf 9372026984762366017710) (lf 1135019264605519936) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11208417415) (lf 548880) (lf 9076626821371245559816) (lf 11208417415)) (node (lf 16308920467) (lf 12080021520) (lf 9076680881059448520742) (lf 16308920467)) (node (lf 1108007568553951382) (lf 1135017068803883052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672215) (lf 1144026463994642508) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 945853788350218387) (lf 16643547176) (lf 7674584203072756809742) (lf 945853788350218387)) (node (lf 136901614297269) (lf 6442778654) (lf 8560226106682844512324) (lf 136901614297269)) (node (lf 1925351) (lf 9371864819434403758126) (lf 1925351) (lf 1925351)) (node (lf 141304359002353) (lf 1130511267736879112) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 417827) (lf 117661166649379) (lf 140749300727828) (lf 417827)) (node (lf 46734412128261) (lf 13690830878) (lf 46734412128261) (lf 46734412128261)) (node (lf 1080992019110461640) (lf 1117009267900710964) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326251) (lf 1130494776941264932) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3309935) (lf 138004682145902) (lf 1138823)) (node (lf 130304812916909) (lf 13422018576) (lf 1153022670682914852) (lf 130304812916909)) (node (lf 53331750395921) (lf 116554675683368) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 1144031961552699456) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1138699) (lf 95668450738206) (lf 792711609138135052) (lf 1138699)) (node (lf 103915996881045) (lf 13422297104) (lf 9076870032243798425638) (lf 103915996881045)) (node (lf 1810643) (lf 1117009267363840044) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 139652339056726) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14295670933) (lf 109962840096803) (lf 891809492772634638) (lf 14295670933)) (node (lf 1466539) (lf 1135001672419213342) (lf 140753326997612) (lf 1466539)) (node (lf 7315693605) (lf 9298122879135705120814) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 1130512367516958732) (lf 3293443) (lf 3293443))) (node (node (lf 125906229502117) (lf 112163273048140) (lf 6789140491931134230550) (lf 125906229502117)) (node (lf 1630279) (lf 116554675683358) (lf 1630279) (lf 1630279)) (node (lf 62129722662957) (lf 954863182198341686) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309881) (lf 1130512369261789222) (lf 3309881) (lf 3309881)))) (node (node (node (lf 2483200005) (lf 3277175) (lf 6125057697579801018376) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 131948911853584) (lf 9076734923155465437220) (lf 11142328850567594852366)) (node (lf 16309182611) (lf 7527055302971760164908) (lf 16309182611) (lf 16309182611)) (node (lf 9445818463007429755056) (lf 16107765872) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13758472331) (lf 117660831105054) (lf 7231952416195958210572) (lf 13758472331)) (node (lf 65425170161703) (lf 13690830864) (lf 1071965574777389126) (lf 65425170161703)) (node (lf 14832804045) (lf 98967723868206) (lf 14832804045) (lf 14832804045)) (node (lf 2089211) (lf 1117024663211212884) (lf 2089211) (lf 2089211))) (node (node (lf 12282159251) (lf 98966986031156) (lf 8781541969884674048014) (lf 12282159251)) (node (lf 2072765) (lf 963869282075574302) (lf 2072765) (lf 2072765)) (node (lf 7047274535) (lf 9371765743541136310324) (lf 7047274535) (lf 7047274535)) (node (lf 3162383) (lf 1130512367651176462) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 16107462768) (lf 8781397859094644441110) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 1144046255204073502) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104396091621) (lf 116560447045686) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293509) (lf 16845766772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 9076545756577952743432) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 1144008871808172048) (lf 1107982276497424422) (lf 8781505959783715618958)) (node (lf 1761367) (lf 900819992575393836) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 117661435084876) (lf 2023543) (lf 2023543))) (node (node (lf 11678113930) (lf 10939269160) (lf 6051207674188580175886) (lf 11678113930)) (node (lf 135802505322647) (lf 136353669611536) (lf 9076680890955053170744) (lf 135802505322647)) (node (lf 6510321745) (lf 963865983540789294) (lf 6510321745) (lf 6510321745)) (node (lf 69826975227967) (lf 139654620758112) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416360585) (lf 524323) (lf 9076536755975767752724) (lf 12416360585)) (node (lf 1441187619047702584) (lf 1144014369366392862) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15503777959) (lf 7822338320538517733428) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 1130531059751780372) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999397) (lf 1080980466318344227) (lf 1153022669743390742) (lf 57728185999397)) (node (lf 15772246155) (lf 963869282075574312) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 9372026953419035902006) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 1130512371275055172) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548869) (lf 3178857) (lf 138002668879952) (lf 548869)) (node (lf 11068316684945203691532) (lf 139646433230915) (lf 936845490522816548) (lf 11068316684945203691532)) (node (lf 130306155323533) (lf 13690830888) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 786496) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1122313) (lf 10939531280) (lf 7674737322161552801800) (lf 1122313)) (node (lf 64324987412501) (lf 136351521865744) (lf 8781541983078813581350) (lf 64324987412501)) (node (lf 6510272597) (lf 8855355984270085161004) (lf 6510272597) (lf 6510272597)) (node (lf 136905775308983) (lf 1135043459230433356) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039678052057092) (lf 139651063988264) (lf 1153011674090078222) (lf 1243039678052057092)) (node (lf 516157) (lf 139646432772126) (lf 1153051260133146692) (lf 516157)) (node (lf 1990891) (lf 131953073193006) (lf 1990891) (lf 1990891)) (node (lf 1157564759124410608) (lf 1130533257969762312) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1466531) (lf 138551888470140) (lf 8781478922788425629716) (lf 1466531)) (node (lf 11953940561512599404548) (lf 1080976068271767582) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 1117010367412355124) (lf 1925227) (lf 1925227)) (node (lf 3522861) (lf 1130512369127571492) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3457393) (lf 17181925492) (lf 1204363)) (node (lf 6936768500368374268044) (lf 6442696720) (lf 882795694703280164) (lf 6936768500368374268044)) (node (lf 132505178579145) (lf 117654187327528) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 136355548889152) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2885804043) (lf 100066497314846) (lf 792716007184711692) (lf 2885804043)) (node (lf 828761849185206420) (lf 6442975248) (lf 936849889374634040) (lf 828761849185206420)) (node (lf 1827019) (lf 1117010366875484204) (lf 1827019) (lf 1827019)) (node (lf 136905775456441) (lf 17046683744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117110136283269) (lf 1080959579020197934) (lf 140749300678670) (lf 117110136283269)) (node (lf 1548349) (lf 918829986595848222) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304034852) (lf 1135002771931267118) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3482023) (lf 1130534357749841932) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682631049378) (lf 1135019267223158860) (lf 8560027923010472411158) (lf 1026919682631049378)) (node (lf 12027736550504384708614) (lf 1144030862041055262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792429645) (lf 13423263798) (lf 68726792429645) (lf 68726792429645)) (node (lf 3350935) (lf 1130534359494672422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 7674584199774221926408) (lf 10000343173)) (node (lf 105015240155303) (lf 783720896249823248) (lf 8781713118765142343716) (lf 105015240155303)) (node (lf 7852433477) (lf 8855220876281263800364) (lf 7852433477) (lf 7852433477)) (node (lf 16577880243) (lf 963886881912307796) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758734477) (lf 131954482479134) (lf 1153022669072302092) (lf 13758734477)) (node (lf 101717107957927) (lf 136353132675088) (lf 1071971072335528016) (lf 101717107957927)) (node (lf 1810637) (lf 9371756733043346669614) (lf 1810637) (lf 1810637)) (node (lf 68727329366077) (lf 1144050659022061652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429905047) (lf 1135006073083625524) (lf 9076861011850404134926) (lf 14429905047)) (node (lf 4362592287) (lf 1135006070465789982) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 954862082686713908) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1130534357884059662) (lf 3457297) (lf 3457297))) (node (node (lf 819750800901554310) (lf 2031779) (lf 828759098526203926) (lf 819750800901554310)) (node (lf 114912455598217) (lf 109962705862696) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091565) (lf 16644489270) (lf 139104396091565) (lf 139104396091565)) (node (lf 3227975) (lf 1130511270958104632) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 131952334995523) (lf 891809492369981448) (lf 2617368583)) (node (lf 131953275027628) (lf 918829986595848208) (lf 7674674288259443916838) (lf 131953275027628)) (node (lf 7986667543) (lf 7896026213243641315372) (lf 7986667543) (lf 7986667543)) (node (lf 69826975162455) (lf 138552156323916) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 44531361898505) (lf 112161125400616) (lf 7305586271203111387150) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 131948912312336) (lf 8781541992974418231352) (lf 9076653869361651925142)) (node (lf 942181) (lf 1135002771931004974) (lf 942181) (lf 942181)) (node (lf 141304358953199) (lf 137997836312584) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1220749) (lf 116559171977280) (lf 7231871355800711905300) (lf 1220749)) (node (lf 175926223028280) (lf 117653516058654) (lf 175926223028280) (lf 175926223028280)) (node (lf 1621353597059760168) (lf 1117004869854134324) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260709) (lf 1130493676490096662) (lf 3260709) (lf 3260709))) (node (node (lf 1400875) (lf 136353670520916) (lf 1153035863883120662) (lf 1400875)) (node (lf 59928551710789) (lf 1080963973643681832) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324271) (lf 112163608428608) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391835) (lf 1130531062973005892) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3342697) (lf 1130534363923857512) (lf 548871)) (node (lf 11068532865973856010252) (lf 138555109433468) (lf 1107982276363206692) (lf 11068532865973856010252)) (node (lf 8707854109071898132676) (lf 136353132675112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913489) (lf 17046683712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1188959098322862084) (lf 16644333584) (lf 9076689871766028861448) (lf 1188959098322862084)) (node (lf 64324987297813) (lf 918834384642424848) (lf 8707800042780114944038) (lf 64324987297813)) (node (lf 23086235732) (lf 116559775957036) (lf 23086235732) (lf 23086235732)) (node (lf 140204310323415) (lf 131955623329876) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14295408787) (lf 918828887084204067) (lf 7305658328797149446158) (lf 14295408787)) (node (lf 94905178124558540946620442) (lf 94562295316510) (lf 9076843033735778336848) (lf 94905178124558540946620442)) (node (lf 8929278100447367282850) (lf 7896161322331974303790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634800) (lf 140754333794312) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 29140078338053) (lf 13691543628) (lf 7674728321559367811092) (lf 29140078338053)) (node (lf 112713432342661) (lf 14227767326) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040960235) (lf 1135006070466150452) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 1130533259848810532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3195253) (lf 6124985639985762959368) (lf 1089541)) (node (lf 8707709974640019669132) (lf 139646432690192) (lf 8781541981979301953572) (lf 8707709974640019669132)) (node (lf 16107839688) (lf 138546787385384) (lf 16107839688) (lf 16107839688)) (node (lf 141303419347121) (lf 1144052852273938496) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 13624270987) (lf 112161125400606) (lf 7674584201973245181964) (lf 13624270987)) (node (lf 31339772796967) (lf 139646432968720) (lf 101166881865784) (lf 31339772796967)) (node (lf 2056395) (lf 1135001672419639340) (lf 2056395) (lf 2056395)) (node (lf 140754200477880) (lf 16913465468) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 30238650327047) (lf 819754099167117364) (lf 828740404546830350) (lf 30238650327047)) (node (lf 4094074925) (lf 95663954444318) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 9372080992216517935150) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 1130485979371716622) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 14227767363) (lf 9076536757075279380502) (lf 1368103)) (node (lf 1035945575462789314) (lf 1135024762163740702) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 110016382146554406048989228) (lf 1144024268729729078) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473729) (lf 101166881374235) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1153011673687425032) (lf 11074117765)) (node (lf 131403519221903) (lf 109962705862672) (lf 1107975676206415908) (lf 131403519221903)) (node (lf 117112149942421) (lf 900818893063749676) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415221) (lf 136353804779606) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 25839664226315) (lf 138551552344094) (lf 1153035863212032012) (lf 25839664226315)) (node (lf 101717107859607) (lf 14362001424) (lf 1108015262517346412) (lf 101717107859607)) (node (lf 8523620447) (lf 7822239238048180518958) (lf 8523620447) (lf 8523620447)) (node (lf 141304224522429) (lf 1135024762163822678) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237141) (lf 12215148598) (lf 792723704303091732) (lf 1237141)) (node (lf 8523341879) (lf 918834384642424862) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 13423247412) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 1130485979774369812) (lf 3293461) (lf 3293461))) (node (node (lf 8486322024707295297670) (lf 16912769148) (lf 1044931880640380950) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 136350984929320) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 9298113876334496874550) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195211) (lf 1130533261190987832) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 13086556176) (lf 1107982274484158472) (lf 4765048839)) (node (lf 16107577516) (lf 95663954444304) (lf 9076626837863919976486) (lf 16107577516)) (node (lf 118211661586583) (lf 963864884029161516) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086116386390070) (lf 1117009269511323724) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1225023080250834952) (lf 117653515862051) (lf 8781325797102559870990) (lf 1225023080250834952)) (node (lf 1515577) (lf 136355548889104) (lf 1153049060304551992) (lf 1515577)) (node (lf 942187) (lf 954873083842953262) (lf 942187) (lf 942187)) (node (lf 141304358887615) (lf 1130480481410842632) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120958896734348) (lf 16644333632) (lf 8781397857995132813332) (lf 120958896734348)) (node (lf 614467) (lf 138546787123230) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 117659824472116) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211559) (lf 1130511268676403222) (lf 3211559) (lf 3211559))) (node (node (lf 7181033515) (lf 1144030866671910996) (lf 7231871364596804927524) (lf 7181033515)) (node (lf 59929625468997) (lf 524328) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203907735787) (lf 131954818023488) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375457) (lf 1130538759554515012) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1130534364192292972) (lf 1138821)) (node (lf 103915728511141) (lf 95660598870032) (lf 7674674287159932289060) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 16107044904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 1144030862041055296) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1188972292932182020) (lf 10939072542) (lf 1153049057083326472) (lf 1188972292932182020)) (node (lf 101716973740197) (lf 1080963973643681808) (lf 1153035864956862502) (lf 101716973740197)) (node (lf 778315) (lf 16644407340) (lf 778315) (lf 778315)) (node (lf 9372063017957968363734) (lf 14362083414) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1482901) (lf 107213927219244) (lf 8781397854696597929998) (lf 1482901)) (node (lf 2056381) (lf 963864884028997662) (lf 140751447949392) (lf 2056381)) (node (lf 7047258181) (lf 9298113871936450363438) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1130494775330652172) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 954875282128011340) (lf 9076861015148939018260) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 2031646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 9372080995515052818484) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 140754334023716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 7674512142180183867400) (lf 4630585349)) (node (lf 61026049810447) (lf 112155286634512) (lf 8560226089090658467876) (lf 61026049810447)) (node (lf 16309199059) (lf 138555109113896) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 136353133690956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9887652990688889487364) (lf 1597470) (lf 9076545758776975998988) (lf 9887652990688889487364)) (node (lf 65424767508503) (lf 131954818023440) (lf 140750643134532) (lf 65424767508503)) (node (lf 6510321741) (lf 9372026947921477763116) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 9298122900026426048596) (lf 2056315) (lf 2056315))) (node (node (lf 10256777031044682629126) (lf 918833290969448500) (lf 7674728318260832927758) (lf 10256777031044682629126)) (node (lf 1548469) (lf 1144009971319816222) (lf 1548469) (lf 1548469)) (node (lf 1892455) (lf 7822239241346715402292) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 1130494775464869902) (lf 3195149) (lf 3195149))) (node (node (lf 88858040197222780681601030) (lf 1335392) (lf 7305658333195195957270) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 138546787385374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873069) (lf 8855355989767643299894) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178821) (lf 138002669371472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 7305658325498614562824) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 94564442800144) (lf 936845490657034278) (lf 7010555477762724118670)) (node (lf 120960574963860) (lf 810742497369554988) (lf 120960574963860) (lf 120960574963860)) (node (lf 13724936101522781798484) (lf 1135039060915486832) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9961448974183116652550) (lf 95668450738216) (lf 6124985643284297842702) (lf 9961448974183116652550)) (node (lf 135801968418983) (lf 16912449552) (lf 17181311092) (lf 135801968418983)) (node (lf 8523603999) (lf 9297978763947629002798) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513899808129212) (lf 1144050659156279382) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1515671) (lf 136351656206390) (lf 7674584206371291693076) (lf 1515671)) (node (lf 12819292335) (lf 100062001020958) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 136352865091636) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1130504671472320532) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174537) (lf 17046683715) (lf 140749300744214) (lf 31338833174537)) (node (lf 1044949476249731208) (lf 1135002771930857512) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8855504637150434525356) (lf 1080963973644025910) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539277) (lf 140749836845083) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355786375) (lf 112155286593552) (lf 7674674271766769500168) (lf 13355786375)) (node (lf 12148170899) (lf 1144009971319816208) (lf 8560172046994641551398) (lf 12148170899)) (node (lf 135804653068439) (lf 1144008871808335916) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204444672243) (lf 1117010369022967884) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013707411) (lf 131948911853603) (lf 792723703900438542) (lf 12013707411)) (node (lf 35737953542185) (lf 139654620758032) (lf 9076870042139403075640) (lf 35737953542185)) (node (lf 1925349) (lf 918829987938271278) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 1130493675550572552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 112163609403468) (lf 891809493175287828) (lf 1335331)) (node (lf 1663171) (lf 116561655005214) (lf 1663171) (lf 1663171)) (node (lf 136904835899593) (lf 138550545711156) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 1130534358420930582) (lf 3326247) (lf 3326247))) (node (node (lf 15772000427) (lf 1135024766928781398) (lf 8707610890496253411364) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1638440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 13690830912) (lf 140203907735727) (lf 140203907735727)) (node (lf 3514795) (lf 1130533262130511942) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 1130531063778312272) (lf 90117)) (node (lf 24741897609229) (lf 138549404860512) (lf 828759099465728036) (lf 24741897609229)) (node (lf 130306155323589) (lf 16644636712) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 1144026463994478656) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13355901063) (lf 1597456) (lf 1153022668803866632) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 954862082686615568) (lf 7674737338654227218470) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 112161729380396) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672183) (lf 1117024662674341964) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1220629) (lf 16644595752) (lf 8560027918612425900046) (lf 1220629)) (node (lf 16711622839) (lf 131948911853598) (lf 9076734940747651481668) (lf 16711622839)) (node (lf 1990887) (lf 116559910174766) (lf 1990887) (lf 1990887)) (node (lf 141304358969585) (lf 1130512367248523272) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1351843) (lf 117661167280214) (lf 7231952420594004721684) (lf 1351843)) (node (lf 55531042021381) (lf 954875276826345502) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117020816129425608) (lf 9298113875234985246772) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375405) (lf 138000521789476) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3342703) (lf 1130538762373087342) (lf 1204359)) (node (lf 130304007577741) (lf 112155286552592) (lf 7305793448880598712356) (lf 130304007577741)) (node (lf 62127843418129) (lf 1080980466318344232) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192074417) (lf 131948912312384) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1006739467) (lf 107214061027358) (lf 6051198665889813790732) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 112155286831120) (lf 1107976775718043686) (lf 6936804533563976614036)) (node (lf 1810635) (lf 9298113870836938735660) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 16107044960) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147925125) (lf 918829992434565166) (lf 936845489046421518) (lf 12147925125)) (node (lf 2056371) (lf 1144008871808172062) (lf 1153056760375722092) (lf 2056371)) (node (lf 7852564549) (lf 9371909855430677545006) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 1130517865075179532) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565637) (lf 1080976068271767587) (lf 7231862349700968775702) (lf 125905692565637)) (node (lf 1468220762288046086) (lf 1080980466318344222) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 68727060930637) (lf 100062001102902) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359035) (lf 1130517866820010022) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3309943) (lf 792723703497785352) (lf 4630683653)) (node (lf 97318524510375) (lf 16643325968) (lf 1153035864822644772) (lf 97318524510375)) (node (lf 1744981) (lf 7822203208151649861676) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 2031816) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835723) (lf 10939531294) (lf 7674674273965792755724) (lf 112711552835723)) (node (lf 65424633159703) (lf 954875276826345488) (lf 1107994371796418630) (lf 65424633159703)) (node (lf 16980353237) (lf 7896017207143898185774) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 9298239993616737894484) (lf 2056435) (lf 2056435))) (node (node (lf 14429642899) (lf 107214464090164) (lf 9076689875064563744782) (lf 14429642899)) (node (lf 1564735) (lf 98962489376798) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 109963242897460) (lf 7986864231) (lf 7986864231)) (node (lf 3211535) (lf 1130517865209397262) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360903) (lf 16107044931) (lf 747680009300525078) (lf 100617059360903)) (node (lf 114912455614601) (lf 138555109113886) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823949) (lf 117659958689846) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342661) (lf 138005219508342) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 1153012773199069192) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 819750793317302288) (lf 140749300875302) (lf 8781505959233624260750)) (node (lf 5839151127) (lf 7527091331768779194412) (lf 5839151127) (lf 5839151127)) (node (lf 69826975260759) (lf 13690994764) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11678113926) (lf 13423108136) (lf 6124994650483552600078) (lf 11678113926)) (node (lf 135801968320663) (lf 1135023662652096528) (lf 1153029269094957112) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 95663954591790) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529086) (lf 1144052852273938528) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1515657) (lf 1335360) (lf 1153011674492731412) (lf 1515657)) (node (lf 1441187619047702584) (lf 112155286831134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 7896125296833490157620) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 1130533258775068692) (lf 3522847) (lf 3522847))) (node (node (lf 57727112224777) (lf 1080980471888609364) (lf 7674728322658879438870) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 98962489376808) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826572574827) (lf 1135043457754038326) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293529) (lf 936856480001851419) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 90119) (lf 3211625) (lf 1130538760359821392) (lf 90119)) (node (lf 11068532865973856059428) (lf 139651063988320) (lf 1044931881579905060) (lf 11068532865973856059428)) (node (lf 130306960629957) (lf 954875276826345512) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 16107044928) (lf 1974385) (lf 1974385))) (node (node (lf 22541129293831) (lf 13087014928) (lf 8707754990291166740488) (lf 22541129293831)) (node (lf 31339638464533) (lf 1135006070465789968) (lf 891803993469665318) (lf 31339638464533)) (node (lf 189122443133012) (lf 1117004869317263404) (lf 189122443133012) (lf 189122443133012)) (node (lf 140204310421719) (lf 9372081008709192351820) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10182981059645083369476) (lf 810742501865848876) (lf 792724803412082702) (lf 10182981059645083369476)) (node (lf 499755) (lf 783720896249823262) (lf 1071964471239229508) (lf 499755)) (node (lf 1925315) (lf 16644423726) (lf 1925315) (lf 1925315)) (node (lf 141304291885304) (lf 1130534357481406472) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1351717) (lf 139651399532579) (lf 828743703081713684) (lf 1351717)) (node (lf 11953940565910645915652) (lf 136353132675102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 9298122882434240004148) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 936838890701586468) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3482023) (lf 140754334695542) (lf 1335435)) (node (lf 8707709976289488486564) (lf 131948911771664) (lf 7674737337554715590692) (lf 8707709976289488486564)) (node (lf 14027423944) (lf 136353803845672) (lf 14027423944) (lf 14027423944)) (node (lf 141303419347177) (lf 1135039055815114816) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 107214597963806) (lf 6125057699778824273932) (lf 9597722763)) (node (lf 846776247694688404) (lf 131948912050192) (lf 1044936280431722552) (lf 846776247694688404)) (node (lf 2056415) (lf 9371909854331165917228) (lf 2056415) (lf 2056415)) (node (lf 141303956185273) (lf 16644964464) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 136351120121902) (lf 7231952417295469838350) (lf 1237015)) (node (lf 4362575925) (lf 11677319198) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 1144009971320225838) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 137998105477132) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 1144026466477916236) (lf 8707601875600417259542) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 117654187327518) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 963880283634581558) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375425) (lf 137999850307622) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8560027915313891016712) (lf 11074084997)) (node (lf 97318524477583) (lf 810742494416699408) (lf 1062939679798427684) (lf 97318524477583)) (node (lf 5704818709) (lf 9297942734051098345516) (lf 5704818709) (lf 5704818709)) (node (lf 16309182643) (lf 1080980472224153684) (lf 16309182643) (lf 16309182643))) (node (node (lf 918828891447050372) (lf 16644333598) (lf 7674728317161321299980) (lf 918828891447050372)) (node (lf 135802102669491) (lf 1135019264605519888) (lf 140751448440912) (lf 135802102669491)) (node (lf 2072797) (lf 819750793988456494) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675347516) (lf 9372081013107238862932) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782145171) (lf 1144013272338382900) (lf 6051207677487115059220) (lf 118209782145171)) (node (lf 8523358271) (lf 1144013269854748702) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 98962489475124) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 137998239694862) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981531652258) (lf 2031683) (lf 882802294054748182) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 918828887084204072) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 138550679928886) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260743) (lf 1130512370469748792) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764852231) (lf 10938990608) (lf 936845488643768328) (lf 4764852231)) (node (lf 131953275027628) (lf 11677319184) (lf 8560118003799113007142) (lf 131953275027628)) (node (lf 65426781003799) (lf 819749696624312364) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162423) (lf 139651667968076) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 44531361882121) (lf 112163272884264) (lf 7674521152677973508110) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 16643784720) (lf 891813889074315320) (lf 9076626847213796245654)) (node (lf 827459) (lf 1144009971319963694) (lf 827459) (lf 827459)) (node (lf 141304358953183) (lf 138002668584987) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1548429) (lf 10939531328) (lf 7305658332095684329492) (lf 1548429)) (node (lf 175926223011896) (lf 6442975262) (lf 175926223011896) (lf 175926223011896)) (node (lf 1621357445551800360) (lf 9298077846437966217268) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3309861) (lf 1130494776001740822) (lf 3309861) (lf 3309861))) (node (node (lf 3154485291) (lf 1135023667417153620) (lf 9076861016248450646038) (lf 3154485291)) (node (lf 59928820162629) (lf 136351656099880) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584177088541573222) (lf 1638464) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3490139) (lf 1130533261996294212) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3195245) (lf 138004279492712) (lf 286739)) (node (lf 97318390292645) (lf 1144052854756982908) (lf 140749300858916) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1144026463994478632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722695761) (lf 1080980466318344256) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9740061023700435124228) (lf 138549404860432) (lf 936823497069035528) (lf 9740061023700435124228)) (node (lf 93089501971846011145191444) (lf 12214255632) (lf 8781587019075087368230) (lf 93089501971846011145191444)) (node (lf 778333) (lf 117659287601196) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 16644735060) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 11544059948) (lf 7674593210272011567118) (lf 12147925139)) (node (lf 1564861) (lf 109962705862686) (lf 1153049061915164752) (lf 1564861)) (node (lf 1876069) (lf 954858784957300782) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1130481581190922252) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 13690830915) (lf 9076680871163843870740) (lf 55528894341157)) (node (lf 125907571875973) (lf 14362001438) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943819) (lf 1144013269855109172) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 1130534359360454692) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3228021) (lf 6789068426640514777096) (lf 872488965)) (node (lf 8707709976289488437388) (lf 98959536488464) (lf 891802893958037540) (lf 8707709976289488437388)) (node (lf 131955422757064) (lf 139646433230888) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057660081) (lf 13691846732) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 909820592747806859) (lf 112163272884254) (lf 8781388846397831544844) (lf 909820592747806859)) (node (lf 34638441930775) (lf 112163608428560) (lf 1107986675215024184) (lf 34638441930775)) (node (lf 1126021967398977738) (lf 1144008871808598060) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905708339384) (lf 17047683198) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 47830836371463) (lf 98966985769012) (lf 9076626824669780443150) (lf 47830836371463)) (node (lf 8389107765) (lf 1080959575597105182) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 900819993112264756) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 738668406630473742) (lf 3260681) (lf 3260681))) (node (node (lf 30239724216359) (lf 14362001443) (lf 1153011674626949142) (lf 30239724216359)) (node (lf 963880284776317062) (lf 1144031961552699422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 110016824868412175078228012) (lf 112162400469046) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506497) (lf 138001058758712) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 792724803009429512) (lf 13221601413)) (node (lf 96218744414351) (lf 918828887084204048) (lf 828759099599945766) (lf 96218744414351)) (node (lf 121510330671253) (lf 7527082324569524437036) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329300533) (lf 1135024767264325718) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 17043571204103) (lf 139648916504606) (lf 9076861010750892507148) (lf 17043571204103)) (node (lf 135802102669479) (lf 786448) (lf 140753327489132) (lf 135802102669479)) (node (lf 6510338079) (lf 7896026214343152943150) (lf 6510338079) (lf 6510338079)) (node (lf 1153060609606910172) (lf 1117024663345430614) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10134659209) (lf 954863187500105782) (lf 6789140490831622602772) (lf 10134659209)) (node (lf 4228243487) (lf 12214255646) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 954873084245606452) (lf 15638257863) (lf 15638257863)) (node (lf 3162391) (lf 1130493676355878932) (lf 3162391) (lf 3162391))) (node (node (lf 31338833174565) (lf 16912449603) (lf 1071953478404653078) (lf 31338833174565)) (node (lf 8560226109437932765320) (lf 1144008871808172072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 963870382258569270) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293515) (lf 1130534360702631992) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9597689991) (lf 98966985670672) (lf 140749300629512) (lf 9597689991)) (node (lf 1466419) (lf 1080959575597105168) (lf 1153022670817132582) (lf 1466419)) (node (lf 135804116164759) (lf 94564442964012) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386258998) (lf 9298113888429124780108) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1204243) (lf 117660831105064) (lf 675618017215954958) (lf 1204243)) (node (lf 35737953558581) (lf 1135039055815114768) (lf 9076861034940148318264) (lf 35737953558581)) (node (lf 942147) (lf 112161863598126) (lf 942147) (lf 942147)) (node (lf 140204310388927) (lf 1130481580922486792) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551816850382935736334) (lf 16643547200) (lf 747678909788897300) (lf 10551816850382935736334)) (node (lf 680003) (lf 139646432968734) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 12080382004) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227943) (lf 1130517865746268182) (lf 3227943) (lf 3227943))) (node (node (lf 90068884478223274941366282) (lf 117660831187030) (lf 7305658340891777351716) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 6442975272) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090799) (lf 16644636736) (lf 132507192090799) (lf 132507192090799)) (node (lf 3408225) (lf 140754334285892) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 138004547928172) (lf 1204357)) (node (lf 97318390243469) (lf 98959536406544) (lf 8560118002699601379364) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 2031656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 1080981565829988416) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13490004103) (lf 13086556190) (lf 9076861008551869251592) (lf 13490004103)) (node (lf 99517816152213) (lf 136351656099856) (lf 1153049059096592422) (lf 99517816152213)) (node (lf 1007711) (lf 138550008840236) (lf 1007711) (lf 1007711)) (node (lf 9372063017957968363702) (lf 131955757547606) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1745045) (lf 1135001675037114412) (lf 9076545759876487626766) (lf 1745045)) (node (lf 1564851) (lf 94564442800158) (lf 9076861061328427384936) (lf 1564851)) (node (lf 7047258149) (lf 9371900848231422787630) (lf 7047258149) (lf 7047258149)) (node (lf 3252619) (lf 138000521592844) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 954875276826345539) (lf 1107966880113393684) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 16912449566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930667) (lf 109963377115190) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178809) (lf 138000521805862) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3162487) (lf 666607519426314248) (lf 1409392645)) (node (lf 61026049777679) (lf 327696) (lf 8707800041680603316260) (lf 61026049777679)) (node (lf 14295916691) (lf 1144052852273938472) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 14228717652) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 81000834017446539126980612) (lf 116559171977246) (lf 828759097855115276) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 16644636688) (lf 936857585956028486) (lf 30239992635415)) (node (lf 8389402717) (lf 1135043457082949676) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 9371909876321398472788) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044238822162438) (lf 918841538447507508) (lf 7674737325460087685134) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 819754091852234782) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 7896026217641687826484) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 138000521609230) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120685952419553314) (lf 786499) (lf 7674593214670058078230) (lf 88859811120685952419553314)) (node (lf 114912455614661) (lf 139646433230878) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639757) (lf 1117004869988352054) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195205) (lf 138004279984232) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 8560036922513145774088) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 1080958476085461008) (lf 1044931881714122790) (lf 8781505959783715651750)) (node (lf 117112082825364) (lf 9297969755648862617644) (lf 117112082825364) (lf 117112082825364)) (node (lf 13724936101522781667380) (lf 139654621364350) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 95667109314694) (lf 98966985670696) (lf 7305577264003856629774) (lf 95667109314694)) (node (lf 135801968418967) (lf 17046683664) (lf 140753998577782) (lf 135801968418967)) (node (lf 17114587351) (lf 918829986595995694) (lf 17114587351) (lf 17114587351)) (node (lf 1139548160517701820) (lf 136355548889184) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416376969) (lf 1135007172595253302) (lf 8560027921910960783380) (lf 12416376969)) (node (lf 17114325175) (lf 1080963973643681822) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 1135017069340753972) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 1130511268542185492) (lf 3408159) (lf 3408159))) (node (node (lf 57728185999399) (lf 17047249022) (lf 7231952421693516349462) (lf 57728185999399)) (node (lf 12175328511995280900106) (lf 819754091852234792) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9298240007368015970476) (lf 136351656443958) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3244369) (lf 140749837393976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 112161125400592) (lf 8560117987306438590472) (lf 10134610055)) (node (lf 16308936883) (lf 819754091852234768) (lf 8707745999584586399782) (lf 16308936883)) (node (lf 135804116066455) (lf 918844286689706028) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538391) (lf 9371909871923351961676) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161191059) (lf 131948912074792) (lf 6789140487533087719438) (lf 14161191059)) (node (lf 1405154423445291048) (lf 1144052852273938448) (lf 1153052358839484472) (lf 1405154423445291048)) (node (lf 1990885) (lf 8855355985369596788782) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 1130494775062216712) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 1638467) (lf 936845489449074708) (lf 303139)) (node (lf 1728707) (lf 13422559262) (lf 1728707) (lf 1728707)) (node (lf 136905372803273) (lf 139650057355316) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457321) (lf 137998776565782) (lf 3457321) (lf 3457321))) (node (node (lf 11745452171) (lf 1144031964036055126) (lf 8781397866791225835556) (lf 11745452171)) (node (lf 114912724082885) (lf 116561655005224) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773485231) (lf 954875276826345536) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539297) (lf 1130534361642156102) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 1130533262801600592) (lf 155653)) (node (lf 59926403964941) (lf 139646433230883) (lf 882802294994272292) (lf 59926403964941)) (node (lf 114912724033677) (lf 138551887888424) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 14227767360) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 13356032135) (lf 116561319460880) (lf 7305793433487435923464) (lf 13356032135)) (node (lf 1482805) (lf 98962489376784) (lf 8560181054193896308774) (lf 1482805)) (node (lf 1108007568553853078) (lf 7822338316140471222316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440087) (lf 9298239989218691383372) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 46732801122309) (lf 138549404860456) (lf 8781388847497343172622) (lf 46732801122309)) (node (lf 16711622837) (lf 16643325982) (lf 1153035866970128452) (lf 16711622837)) (node (lf 1892547) (lf 117659421818926) (lf 1892547) (lf 1892547)) (node (lf 141304224751857) (lf 1130517864806744072) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1368227) (lf 117661167542358) (lf 7305739396888977145876) (lf 1368227)) (node (lf 11953940565911115702338) (lf 963882476215304222) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1117024664621465800) (lf 9371900851529957670964) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391789) (lf 1130504672546062372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3375473) (lf 140754334629998) (lf 1335431)) (node (lf 103915460010125) (lf 245776) (lf 7674728330355460833316) (lf 103915460010125)) (node (lf 62128917192721) (lf 136353669611560) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 138546787385408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2885787659) (lf 98966985670686) (lf 7674512144379207122956) (lf 2885787659)) (node (lf 846777897163571364) (lf 524304) (lf 882806693846089784) (lf 846777897163571364)) (node (lf 2056413) (lf 9371900847131911159852) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 2031712) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295408773) (lf 11678277678) (lf 1044931880103510030) (lf 14295408773)) (node (lf 2056363) (lf 819750793317302302) (lf 2056363) (lf 2056363)) (node (lf 7852564517) (lf 1080959575597514798) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 1130531059214909452) (lf 3326211) (lf 3326211))) (node (node (lf 125906229436549) (lf 1080976071694614604) (lf 7305649325995941199894) (lf 125906229436549)) (node (lf 1468229558381068294) (lf 136353669611550) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 68727060930605) (lf 136351656181814) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391803) (lf 1130531060959739942) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3342711) (lf 6789140484234552836104) (lf 4630814725)) (node (lf 97318524510351) (lf 138546786926608) (lf 1044925281288912932) (lf 97318524510351)) (node (lf 7852433491) (lf 7895990184446622285868) (lf 7852433491) (lf 7852433491)) (node (lf 7986913395) (lf 16913072252) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 13087014942) (lf 828739305035202572) (lf 11610988677)) (node (lf 93696104730989123407855654) (lf 112156629106704) (lf 1044949474571255888) (lf 93696104730989123407855654)) (node (lf 1810645) (lf 810743596881182766) (lf 1810645) (lf 1810645)) (node (lf 2056427) (lf 9372026969911710318676) (lf 2056427) (lf 2056427))) (node (node (lf 12282159239) (lf 1080971125033140276) (lf 936826795603918862) (lf 12282159239)) (node (lf 4362592311) (lf 1080962874132037662) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 918833285130879028) (lf 7449927751) (lf 7449927751)) (node (lf 3244303) (lf 1130531059349127182) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 16107724912) (lf 9076545764274534137878) (lf 127005875364007)) (node (lf 128106595147913) (lf 139654620758046) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 12214599734) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162439) (lf 17181311003) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 828759097586679816) (lf 4764803079)) (node (lf 132503030849709) (lf 95661806960656) (lf 7231952430489609371686) (lf 132503030849709)) (node (lf 7986667591) (lf 100067101294636) (lf 7986667591) (lf 7986667591)) (node (lf 69826975260727) (lf 131955086458956) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9346855575561) (lf 13422321704) (lf 792716007318929422) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 1144030862041055248) (lf 7674737348549831868472) (lf 7010591510958326464662)) (node (lf 843877) (lf 1080959575597252654) (lf 843877) (lf 843877)) (node (lf 14093884496544902398014) (lf 1144050660901109872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165137297544) (lf 548928) (lf 792724803814735892) (lf 101165137297544)) (node (lf 1441187619047702584) (lf 524318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621357445551800420) (lf 918833286473154612) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178789) (lf 137998642348052) (lf 3178789) (lf 3178789))) (node (node (lf 57728185999369) (lf 136353670258772) (lf 7674737329858134196246) (lf 57728185999369)) (node (lf 1679437) (lf 109963377033256) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 1144050657008795702) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342681) (lf 936856482887630916) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155655) (lf 3260777) (lf 140754334384208) (lf 155655)) (node (lf 11068532857727317475340) (lf 1144046257687216240) (lf 1062946280089419812) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 112156629106728) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 2031680) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 22541129293829) (lf 131952334995472) (lf 8781541966586139164680) (lf 22541129293829)) (node (lf 64325255864357) (lf 1144013269854748688) (lf 9076689888258703278118) (lf 64325255864357)) (node (lf 23086153812) (lf 9298077842039919706156) (lf 23086153812) (lf 23086153812)) (node (lf 140204310421687) (lf 117661971955796) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220755) (lf 878300894926897196) (lf 6789149494732342476814) (lf 1220755)) (node (lf 516139) (lf 810742494416699422) (lf 9076861042636729712710) (lf 516139)) (node (lf 1925283) (lf 138550143057966) (lf 1925283) (lf 1925283)) (node (lf 141304291885296) (lf 137997837041672) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 29140078370853) (lf 139651399532611) (lf 9076626827968315326484) (lf 29140078370853)) (node (lf 117111747322053) (lf 1135019264605519902) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960523) (lf 1080962874132398132) (lf 7449960523) (lf 7449960523)) (node (lf 3408175) (lf 1130517866685792292) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3539313) (lf 792710509358055432) (lf 1597579)) (node (lf 8707655931444491223180) (lf 16643244048) (lf 8560181053094384680996) (lf 8707655931444491223180)) (node (lf 131955422757064) (lf 131948912312360) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507057856689) (lf 138555109113920) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476770955) (lf 10939269150) (lf 792723703766220812) (lf 11476770955)) (node (lf 846777897163456660) (lf 16643522576) (lf 1062950678941237304) (lf 846777897163456660)) (node (lf 1728715) (lf 1080958476085887020) (lf 1728715) (lf 1728715)) (node (lf 140754200477928) (lf 138554572243056) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 30238650327059) (lf 1135002774548742190) (lf 7305739393590442262542) (lf 30238650327059)) (node (lf 4362575917) (lf 954858784151683102) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 9298239972726016966702) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 1130538755796418572) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682161262724) (lf 1144026463994478659) (lf 8781388851895389683734) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 1080981565829988382) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792233005) (lf 109963377377334) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408193) (lf 1130538757541249062) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 738665113464373256) (lf 13221568645)) (node (lf 131403519221927) (lf 819749693805658128) (lf 9076861023945032040484) (lf 131403519221927)) (node (lf 7852433429) (lf 9371729710346070769708) (lf 7852433429) (lf 7852433429)) (node (lf 1126035163082014898) (lf 136353670561876) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1171471) (lf 16643547166) (lf 936825696092291084) (lf 1171471)) (node (lf 105015777091751) (lf 1144026463994478608) (lf 140753059053672) (lf 105015777091751)) (node (lf 1826911) (lf 7527091332868290822190) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675216444) (lf 1080981565830070358) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145159) (lf 1144021519816441908) (lf 9076473705580984451092) (lf 118209782145159)) (node (lf 4228309039) (lf 100059853537310) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1080962874132135988) (lf 6912794663) (lf 6912794663)) (node (lf 3195157) (lf 1130538755930636302) (lf 3195157) (lf 3195157))) (node (node (lf 1035923583015338118) (lf 2031811) (lf 891809493309505558) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 954857684640038952) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 954863183003811894) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293511) (lf 1130517868027969592) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 13086474256) (lf 1044931879700856840) (lf 2617434119)) (node (lf 131953275027628) (lf 954858784151683088) (lf 8781478932684030279718) (lf 131953275027628)) (node (lf 65426780905495) (lf 11543248940) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 954875277631717452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1224988445433233416) (lf 1335336) (lf 8559964868217642598414) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 138546787385360) (lf 1153030368606601272) (lf 9076653869361651826838)) (node (lf 827427) (lf 918844286823923758) (lf 827427) (lf 827427)) (node (lf 141304358953151) (lf 138004682096667) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1810573) (lf 13087014976) (lf 7674593213570546450452) (lf 1810573)) (node (lf 565315) (lf 131948912050206) (lf 565315) (lf 565315)) (node (lf 1621357445551783976) (lf 9371864822732938641460) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3326245) (lf 138000521674774) (lf 3326245) (lf 3326245))) (node (node (lf 3020251147) (lf 1144030862041055267) (lf 792724804888477732) (lf 3020251147)) (node (lf 44535388872717) (lf 1135007169977434152) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567834670) (lf 116561655005248) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3539291) (lf 1130534361507938372) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 1130538761970434152) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 2684600336) (lf 7231952429390097743908) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 14227767336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171752) (lf 136353669611584) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1188972292462395396) (lf 139648916504592) (lf 9076734907762302648328) (lf 1188972292462395396)) (node (lf 93091568025198314593337380) (lf 954863182198259728) (lf 936839989743452198) (lf 93091568025198314593337380)) (node (lf 1007709) (lf 11543511084) (lf 1007709) (lf 1007709)) (node (lf 140204310192311) (lf 138552693194836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295408787) (lf 954857689941966892) (lf 8560036925811680657422) (lf 14295408787)) (node (lf 1548467) (lf 11543085086) (lf 9076861048134287851600) (lf 1548467)) (node (lf 7315726437) (lf 8855392014166615818286) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1130484879725854732) (lf 3187075) (lf 3187075))) (node (node (lf 55528357404677) (lf 13691805772) (lf 8560226080294565445652) (lf 55528357404677)) (node (lf 117111747289221) (lf 786462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040943787) (lf 9372026952319524274228) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 137999716089892) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 7231790284410349322248) (lf 1409359877)) (node (lf 1433647) (lf 100059182333968) (lf 9076689887159191650340) (lf 1433647)) (node (lf 5839167571) (lf 136355548889128) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 954875284611039308) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1155085) (lf 1335326) (lf 792724803277864972) (lf 1155085)) (node (lf 31339772698647) (lf 1638416) (lf 140749837828152) (lf 31339772698647)) (node (lf 1810525) (lf 1117024660526858284) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 139654889193596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 47832447049751) (lf 109963243708468) (lf 1153022669206519822) (lf 47832447049751)) (node (lf 8389107757) (lf 136351119163422) (lf 8389107757) (lf 8389107757)) (node (lf 15369543845) (lf 7527091336166825705524) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 738668412469018638) (lf 3293449) (lf 3293449))) (node (node (lf 56628540153895) (lf 14362001475) (lf 792724803948953622) (lf 56628540153895)) (node (lf 1035937878814244998) (lf 131948912312350) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091627) (lf 7822338321638029361206) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 138001864065092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 6789149491433807593480) (lf 11074183301)) (node (lf 105015105872015) (lf 11543085072) (lf 882802295128490022) (lf 105015105872015)) (node (lf 120960574963908) (lf 98967589650476) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329169461) (lf 1144031966519083094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603766799) (lf 139651063988254) (lf 1153051256375050252) (lf 25840603766799)) (node (lf 135802102669463) (lf 16107044880) (lf 130853695815790) (lf 135802102669463)) (node (lf 8523604055) (lf 819750796135940142) (lf 8523604055) (lf 8523604055)) (node (lf 1153060609606910140) (lf 9372026971011221946454) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12416376981) (lf 954870335600754742) (lf 7231862348601457147924) (lf 12416376981)) (node (lf 8523341871) (lf 954863182198259742) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 963880283500363828) (lf 15638257831) (lf 15638257831)) (node (lf 3277079) (lf 1130494775867523092) (lf 3277079) (lf 3277079))) (node (node (lf 22542605918217) (lf 16913031292) (lf 96767090524182) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 109962840096808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368016167116) (lf 8855401025763917086774) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391821) (lf 138001058267192) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134560903) (lf 10939269136) (lf 7231952413996934955016) (lf 10134560903)) (node (lf 3691421747) (lf 136351119163408) (lf 7305793449980110340134) (lf 3691421747)) (node (lf 135804653068487) (lf 136350985093164) (lf 135804653068487) (lf 135804653068487)) (node (lf 13798700558169410289718) (lf 9371900864724097204300) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675923) (lf 10939531304) (lf 9076473702282449567758) (lf 1543675923)) (node (lf 31339772813353) (lf 1144046255204073488) (lf 1153051259327840312) (lf 31339772813353)) (node (lf 106994141370981130044981282) (lf 7822338317239982850094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 1130484879457419272) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960982613777399830) (lf 138549404860480) (lf 9076545763175022510100) (lf 10551960982613777399830)) (node (lf 1614019) (lf 112163608428574) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 131953475846196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260711) (lf 1130531059885998102) (lf 3260711) (lf 3260711))) (node (node (lf 11745468587) (lf 1080981571400237142) (lf 7674593222366639472676) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 16643522600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735783) (lf 138551887888448) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473761) (lf 1130517868967493702) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1130538762238869612) (lf 1335429)) (node (lf 130304007577765) (lf 100059182252048) (lf 828752499174735908) (lf 130304007577765)) (node (lf 1712209) (lf 16912449576) (lf 1712209) (lf 1712209)) (node (lf 141303419363565) (lf 136353803845696) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13490004101) (lf 94560953065502) (lf 1107960283043627016) (lf 13490004101)) (node (lf 103916265447589) (lf 1135007169977434128) (lf 9076861025044543668262) (lf 103916265447589)) (node (lf 104576584825608356753915930) (lf 7896161321232462676012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968232630) (lf 16644751446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12147925125) (lf 810743601377476654) (lf 1153012773601722382) (lf 12147925125)) (node (lf 1564843) (lf 1080958476085461022) (lf 9076870070726705397868) (lf 1564843)) (node (lf 7852630117) (lf 963865984212058158) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 1130504670935449612) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 963882483530252364) (lf 6125057705276382412822) (lf 88255274414894044026257412)) (node (lf 8412670170696942895236) (lf 17046683678) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478797) (lf 918834384642506806) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211577) (lf 1130504672680280102) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3211639) (lf 9076464691784659927048) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 116553870016528) (lf 8781587017975575740452) (lf 11142112669538808283150)) (node (lf 16309215443) (lf 6715398563727063498796) (lf 16309215443) (lf 16309215443)) (node (lf 8892402629997261095088) (lf 14362935382) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9887797121270128132100) (lf 116561319460894) (lf 936845488912203788) (lf 9887797121270128132100)) (node (lf 65424633258023) (lf 138551887888400) (lf 1044943977013116998) (lf 65424633258023)) (node (lf 8389369941) (lf 9372080991117006307372) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 1080980466318442580) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044239291965446) (lf 954862087988478004) (lf 8560181040999756775438) (lf 10256777044239291965446)) (node (lf 1548461) (lf 918833285130780702) (lf 1548461) (lf 1548461)) (node (lf 7986815079) (lf 819754094670823476) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 1130504671069667342) (lf 3293453) (lf 3293453))) (node (node (lf 88859811084653856798556166) (lf 1597536) (lf 8560036930209727168534) (lf 88859811084653856798556166)) (node (lf 128106595147973) (lf 136355548889118) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 9298077847537477845046) (lf 139104127639725) (lf 139104127639725)) (node (lf 3227973) (lf 138004548419692) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8781397851398063046664) (lf 1105927)) (node (lf 8781442908838841073806) (lf 136350984929296) (lf 1071953479478394918) (lf 8781442908838841073806)) (node (lf 990909030104334484) (lf 9371756731943835041836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724904574675183108148) (lf 1144052857240010876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9597698182) (lf 107214463729704) (lf 7674512145478718750734) (lf 9597698182)) (node (lf 105015642742935) (lf 116554675683344) (lf 7305793459875714990136) (lf 105015642742935)) (node (lf 17047478486) (lf 11677466670) (lf 17047478486) (lf 17047478486)) (node (lf 2089087) (lf 1135039055815114848) (lf 2089087) (lf 2089087))) (node (node (lf 1220745) (lf 1144021519950659638) (lf 8707601874500905631764) (lf 1220745)) (node (lf 17114325167) (lf 136351656099870) (lf 17114325167) (lf 17114325167)) (node (lf 16577781959) (lf 1144024268595511348) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 1130512368053829652) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241161) (lf 963886881576763476) (lf 828744802593341462) (lf 57727112241161)) (node (lf 15772262603) (lf 109963242799144) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 1135007169977778230) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178841) (lf 140754334187576) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208351879) (lf 112163272884240) (lf 8781478916191355863048) (lf 11208351879)) (node (lf 12282388627) (lf 98960341893136) (lf 8781532975879558823974) (lf 12282388627)) (node (lf 1108007568553951430) (lf 13423181868) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775538359) (lf 1080976068271931468) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12013723795) (lf 131954482479144) (lf 7231862345302922264590) (lf 12013723795)) (node (lf 1405158271937331240) (lf 94560953106462) (lf 1107986671322693688) (lf 1405158271937331240)) (node (lf 1876163) (lf 1117004869451481134) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 138000521560072) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 116561655005219) (lf 1044931880506163220) (lf 319523)) (node (lf 1613893) (lf 16644636702) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063176) (lf 7896161325630509187124) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244331) (lf 1130538756467507222) (lf 3244331) (lf 3244331))) (node (node (lf 15772016811) (lf 131952334995552) (lf 747687705881919524) (lf 15772016811)) (node (lf 130305886871749) (lf 117661166649384) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 1080976068271767616) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162467) (lf 138001997791302) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 1130534362313244752) (lf 286725)) (node (lf 59926403915789) (lf 139648916504672) (lf 891809494249029668) (lf 59926403915789)) (node (lf 130306960662733) (lf 139651399532584) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144046262788341934) (lf 14362001472) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7305658333200028598407) (lf 117660831105040) (lf 7674728314962298044424) (lf 7305658333200028598407)) (node (lf 64324987412517) (lf 1080962874132037648) (lf 8707755006783841157158) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 918828888426643500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440055) (lf 9372026965513663807564) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1243022085866012676) (lf 139648916504616) (lf 9076536752677232869390) (lf 1243022085866012676)) (node (lf 136351858475188) (lf 138546786926622) (lf 9076861041537218084932) (lf 136351858475188)) (node (lf 1892515) (lf 11677728814) (lf 1892515) (lf 1892515)) (node (lf 1157564759124410608) (lf 1130531058946473992) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1400995) (lf 131954818703472) (lf 8707691946493453205524) (lf 1400995)) (node (lf 11953868503918561476612) (lf 112156629106718) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1117024664621449416) (lf 8855401024664405458996) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457325) (lf 1130511269615927332) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3408241) (lf 138005219033204) (lf 1597575)) (node (lf 130303739076749) (lf 116553869934608) (lf 8560172045895129923620) (lf 130303739076749)) (node (lf 1513271052884082704) (lf 1135023662652096552) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 141303419363505) (lf 139646433230912) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5033271307) (lf 107214463729694) (lf 6051207673089068548108) (lf 5033271307)) (node (lf 846777897163571348) (lf 116553870213136) (lf 891813893100847160) (lf 846777897163571348)) (node (lf 1827027) (lf 8855401020266358947884) (lf 1827027) (lf 1827027)) (node (lf 141303956299961) (lf 16912449632) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14295670933) (lf 95668451147822) (lf 1107982274886811662) (lf 14295670933)) (node (lf 1126004373065187498) (lf 95661806960670) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6778560549) (lf 136351119573038) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1130533258238197772) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 1080976073842098252) (lf 7674584207470803320854) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 1135023662652096542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722466349) (lf 1135007169977516086) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506491) (lf 1130533259983028262) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 7305649318299359805448) (lf 9463472261)) (node (lf 131403519221931) (lf 139646432772112) (lf 9076843009546522525732) (lf 131403519221931)) (node (lf 5704933397) (lf 783720899605282860) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 17047289982) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 131952334995486) (lf 9076626823570268815372) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 1080976068271767568) (lf 1062963873080770640) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 9297969756748374245422) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1135043459767304276) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 136351522775092) (lf 1153035863346249742) (lf 14429642887)) (node (lf 4362592303) (lf 136351521865758) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 12080119860) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 1130533258372415502) (lf 3293455) (lf 3293455))) (node (node (lf 127005338427527) (lf 2031651) (lf 1153012774138593302) (lf 127005338427527)) (node (lf 128107132035269) (lf 1144052852273938462) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091597) (lf 131953610063926) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211591) (lf 17181925552) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 1335363) (lf 882802293115224072) (lf 1543626759)) (node (lf 11879694508) (lf 109962840096784) (lf 7305739406784581795878) (lf 11879694508)) (node (lf 5839052823) (lf 7822239236948668891180) (lf 5839052823) (lf 5839052823)) (node (lf 65428660084791) (lf 16644669516) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 44531361898509) (lf 13423370280) (lf 7231799294908138962958) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 136353803845648) (lf 8707755016679445807160) (lf 9076653869361651925158)) (node (lf 876645) (lf 136351119310894) (lf 876645) (lf 876645)) (node (lf 14093884496544365527102) (lf 9372081028500401651824) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253979) (lf 1597504) (lf 6789149498030877360148) (lf 253979)) (node (lf 175926223028284) (lf 116553870213150) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282160193960349040680) (lf 8855355988668131672116) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 140754333892628) (lf 3195173) (lf 3195173))) (node (node (lf 10920940896786378440740) (lf 136353669611587) (lf 1153030366324899862) (lf 10920940896786378440740)) (node (lf 59928820162635) (lf 100062001020968) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826572574767) (lf 9372080996614564446262) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 1130517868833275972) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3309929) (lf 1130533264412213352) (lf 286727)) (node (lf 11068532865973856059404) (lf 1144046255204073539) (lf 96768030048292) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1080976068271767592) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 16912449600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9740061023700435124228) (lf 16643285008) (lf 891787500795248648) (lf 9740061023700435124228)) (node (lf 64325255864341) (lf 100059853537296) (lf 8560226090190170095654) (lf 64325255864341)) (node (lf 23086235734) (lf 9371864818334892130348) (lf 23086235734) (lf 23086235734)) (node (lf 135805995245751) (lf 14227865684) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925139) (lf 94568939257900) (lf 7231871352502177021966) (lf 12147925139)) (node (lf 417835) (lf 819749693805658142) (lf 1044949470544724048) (lf 417835)) (node (lf 1990819) (lf 139649654702126) (lf 1990819) (lf 1990819)) (node (lf 141304291852528) (lf 1130538755527983112) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 29139809902597) (lf 13690830883) (lf 1153022669609173012) (lf 29139809902597)) (node (lf 125907840344261) (lf 1144026463994478622) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960491) (lf 136351522226228) (lf 7449960491) (lf 7449960491)) (node (lf 3457327) (lf 1130531060825522212) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 792711608869699592) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 138546786844688) (lf 8707755005684329529380) (lf 8707709976289488486540)) (node (lf 16107839692) (lf 16643784744) (lf 16107839692) (lf 16107839692)) (node (lf 141303419347153) (lf 139654620758080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11476787339) (lf 13423370270) (lf 7305649320498383061004) (lf 11476787339)) (node (lf 1499191) (lf 138546787123216) (lf 1071957878195994680) (lf 1499191)) (node (lf 2056403) (lf 136350985355308) (lf 2056403) (lf 2056403)) (node (lf 1153058410315186360) (lf 139654083887216) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 47830836371475) (lf 1144009973803499566) (lf 7674674275065304383502) (lf 47830836371475)) (node (lf 8389140541) (lf 963865983540641822) (lf 8389140541) (lf 8389140541)) (node (lf 15638241445) (lf 9372026949020989390894) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 140754333827084) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 1144026468625399884) (lf 738672810045767702) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 136353803845662) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824881924623630630956) (lf 136352865108022) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440961) (lf 140754334040102) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 9076536749378697986056) (lf 10000375941)) (node (lf 105015240155279) (lf 94562295316496) (lf 1071946879053185060) (lf 105015240155279)) (node (lf 64327135043605) (lf 6715425585324827770924) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 1135023667752697940) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 17043571204107) (lf 138549404860446) (lf 9076734909961325903884) (lf 17043571204107)) (node (lf 135802505339063) (lf 14227767312) (lf 129754184188012) (lf 135802505339063)) (node (lf 6510338135) (lf 100067235512366) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050138345532) (lf 136353803927638) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 963870385950048390) (lf 100066497396790) (lf 6125057704176870785044) (lf 963870385950048390)) (node (lf 4228309023) (lf 109963377033246) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 918844287226576948) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 140754333843470) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981061849222) (lf 16912449571) (lf 936845489583292438) (lf 1035927981061849222)) (node (lf 1044949476249747652) (lf 94564442800168) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 1117009268034928694) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342663) (lf 1130531062167699512) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764917767) (lf 10939072528) (lf 96766151000072) (lf 4764917767)) (node (lf 16107577518) (lf 963865983540641808) (lf 828753598686363686) (lf 16107577518)) (node (lf 135804116164807) (lf 954857684640202796) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390102) (lf 8855392030659290234956) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1225023080250851340) (lf 116561319460904) (lf 8707538820807587446798) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 139646433230864) (lf 1153035866164822072) (lf 9076653868811560468630)) (node (lf 942183) (lf 13423198254) (lf 942183) (lf 942183)) (node (lf 141304358887647) (lf 16845275163) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684796045) (lf 131952334995520) (lf 8560036929110215540756) (lf 12684796045)) (node (lf 581699) (lf 16643522590) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 116560312827956) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 1130504671606538262) (lf 3162407) (lf 3162407))) (node (node (lf 7181017131) (lf 1144030864524427348) (lf 6789149506826970382372) (lf 7181017131)) (node (lf 59928820162573) (lf 13422297128) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503521126143666995246) (lf 117661166649408) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3318163) (lf 138001863573572) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 140754334580840) (lf 1106053)) (node (lf 95119232770189) (lf 94560953024528) (lf 7305739405685070168100) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 786472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662171728) (lf 1135023662652096576) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1188972292932182022) (lf 139651063988240) (lf 1153035862943596552) (lf 1188972292932182022)) (node (lf 93091568025198314593337364) (lf 100062001020944) (lf 9076734924254977064998) (lf 93091568025198314593337364)) (node (lf 761883) (lf 131952938975276) (lf 761883) (lf 761883)) (node (lf 135805189939383) (lf 139652204838996) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220741) (lf 94564442800163) (lf 8707610878401625505806) (lf 1220741)) (node (lf 1548459) (lf 954857684640038942) (lf 1153051260938453072) (lf 1548459)) (node (lf 7852597349) (lf 1117009267498057774) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 1130493675819008012) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 954875276826345507) (lf 1153035863748902932) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 16107044894) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224444023324234301610) (lf 1135043457619820596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408183) (lf 1130538757407031332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 7305577260705321746440) (lf 2483101701)) (node (lf 61026049810471) (lf 13422100496) (lf 1153030367264423972) (lf 61026049810471)) (node (lf 14430150867) (lf 1135039055815114792) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 1080976074177642572) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 42334217707533) (lf 548894) (lf 6789149493632830849036) (lf 42334217707533)) (node (lf 65424767508519) (lf 13422559248) (lf 891820490170613828) (lf 65424767508519)) (node (lf 6510321749) (lf 9298239971626505338924) (lf 6510321749) (lf 6510321749)) (node (lf 140754200363192) (lf 1117010369559838804) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10256632915856606773254) (lf 109964250480692) (lf 7305793436785970806798) (lf 10256632915856606773254)) (node (lf 12685058221) (lf 1135002771930857502) (lf 12685058221) (lf 12685058221)) (node (lf 1062977070777794724) (lf 100067638165556) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3326217) (lf 1130493675953225742) (lf 3326217) (lf 3326217))) (node (node (lf 30239724199943) (lf 786467) (lf 7231871356900223533078) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 16643784734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057873101) (lf 918834385984782390) (lf 132507057873101) (lf 132507057873101)) (node (lf 3547567) (lf 138001998282822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 7231871349203642138632) (lf 13221666949)) (node (lf 131403384938639) (lf 954857684640038928) (lf 891809494383247398) (lf 131403384938639)) (node (lf 990909030104334484) (lf 7896017206044386557996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 64328208916533) (lf 139651399532640) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 25840603750411) (lf 94568939094056) (lf 6051198666989325418510) (lf 25840603750411)) (node (lf 100617327796375) (lf 2031632) (lf 135251742343284) (lf 100617327796375)) (node (lf 6376054815) (lf 8855256906177794457646) (lf 6376054815) (lf 6376054815)) (node (lf 1153060609606779068) (lf 1135043459901522006) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237129) (lf 107214598307894) (lf 7305649324896429572116) (lf 1237129)) (node (lf 8523341855) (lf 963870381587218462) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 1080973873812209716) (lf 16577847527) (lf 16577847527)) (node (lf 3326231) (lf 138000521658388) (lf 3326231) (lf 3326231))) (node (node (lf 57727112241189) (lf 17046986878) (lf 1107982275423682582) (lf 57727112241189)) (node (lf 1044949476249747592) (lf 95663954444328) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9298240007368016167084) (lf 1117010367546572854) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457357) (lf 1130538758749208632) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208302727) (lf 13423370256) (lf 7305739390291907379208) (lf 11208302727)) (node (lf 12282405043) (lf 1135002771930857488) (lf 7674728331454972461094) (lf 12282405043)) (node (lf 122609976533143) (lf 1135001672419377196) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086115580952630) (lf 8855401037858544992332) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10134659219) (lf 13087014952) (lf 6125057700878335901710) (lf 10134659219)) (node (lf 35737953558569) (lf 138555109113872) (lf 1071957874169462840) (lf 35737953558569)) (node (lf 1892581) (lf 7896125293534955274286) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106302) (lf 1130485978969063432) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399822) (lf 139648916504640) (lf 828759098391986196) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1638430) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 16644472884) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309863) (lf 1130533258909286422) (lf 3309863) (lf 3309863))) (node (node (lf 11611234443) (lf 136353803845699) (lf 8560036937906308562980) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 112163608428584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192058031) (lf 139651399532608) (lf 132507192058031) (lf 132507192058031)) (node (lf 3490145) (lf 1130531063107223622) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 140754334613612) (lf 1597573)) (node (lf 103915728511117) (lf 4295213072) (lf 9076626836764408348708) (lf 103915728511117)) (node (lf 62128917192781) (lf 963886874261880872) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 1135024762163740736) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 109960357789828) (lf 107213926793246) (lf 6051171644292049518604) (lf 109960357789828)) (node (lf 101716973625493) (lf 1144014369366392848) (lf 1071947978564812838) (lf 101716973625493)) (node (lf 1827037) (lf 8855392013067104190508) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 138552827412566) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 95668450885678) (lf 828759097989333006) (lf 14295408773)) (node (lf 2056383) (lf 136350984929310) (lf 1108015258625015916) (lf 2056383)) (node (lf 7315693637) (lf 8855401021365870575662) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1130511268005314572) (lf 3285391) (lf 3285391))) (node (node (lf 99517413499013) (lf 112161125564492) (lf 792723704437309462) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 963886874261880862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792478765) (lf 12214337590) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277113) (lf 1130511269750145062) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 6789077433839769534472) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 6442778640) (lf 936838890231824420) (lf 11142328850567594852390)) (node (lf 14430134419) (lf 783720897457799212) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 1638496) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11610988683) (lf 117658683621406) (lf 140749300662284) (lf 11610988683)) (node (lf 65424633258007) (lf 139651399532560) (lf 1062958375522631750) (lf 65424633258007)) (node (lf 8389369933) (lf 900818893197967406) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 1144030862041153620) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546408279781031942) (lf 963877534721294388) (lf 8707754993589701623822) (lf 84023517546408279781031942)) (node (lf 16980091053) (lf 12080021534) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 9297978767246163886132) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 1130511268139532302) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120682653817520134) (lf 16107044899) (lf 8707610882799672016918) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 1135039055815114782) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 9371864823832450269238) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260741) (lf 138004682637422) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 747672312719130632) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 1135001672419213328) (lf 96768164266022) (lf 8781505959783715651726)) (node (lf 120960574849172) (lf 819749694476828716) (lf 120960574849172) (lf 120960574849172)) (node (lf 13724936101521842143284) (lf 116561923440716) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 95667109314694) (lf 100066497314856) (lf 1153002877996924942) (lf 95667109314694)) (node (lf 135802505322663) (lf 1080980466318344208) (lf 882806689819557944) (lf 135802505322663)) (node (lf 6510338129) (lf 954858784151830574) (lf 6510338129) (lf 6510338129)) (node (lf 69826975227999) (lf 1144046255204073568) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1515669) (lf 112161125400640) (lf 738671710534139924) (lf 1515669)) (node (lf 139650796011694) (lf 1135007169977434142) (lf 139650796011694) (lf 139650796011694)) (node (lf 16577781927) (lf 112162266251316) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 1130517865612050452) (lf 3473695) (lf 3473695))) (node (node (lf 31338833158153) (lf 116561319559252) (lf 9076626829067826954262) (lf 31338833158153)) (node (lf 13758980235) (lf 954862082686615592) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 1144014369366736950) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211609) (lf 891820486613844036) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 1335312) (lf 828737106011947016) (lf 13355835527)) (node (lf 16308953267) (lf 918833285130780688) (lf 882796794214907942) (lf 16308953267)) (node (lf 999917328870719638) (lf 954873083708735532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672231) (lf 1135019264605683788) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14161436819) (lf 16644333608) (lf 7305649321597894688782) (lf 14161436819)) (node (lf 12416639157) (lf 327710) (lf 140749837336632) (lf 12416639157)) (node (lf 1876131) (lf 9298077843139431333934) (lf 1876131) (lf 1876131)) (node (lf 141304359002361) (lf 1130504670667014152) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 352291) (lf 116561655914580) (lf 1107982275289464852) (lf 352291)) (node (lf 55531042086981) (lf 139651399532574) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117024664621465828) (lf 8855392017465150701620) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 140754333909014) (lf 3309867) (lf 3309867))) (node (node (lf 8633859947400709554314) (lf 131954482479200) (lf 9076545771971115532324) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 13422559272) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788374758) (lf 136353132675136) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3195235) (lf 1130538759688732742) (lf 3195235) (lf 3195235)))))))
set_option maxRecDepth 524288 in
private def p38813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a04259871524f618cc203842ea7ab0ddc92a910b1f360eec06e80b122fa0ecc00c84f708ee11c41cd839d098212ca9e9c2af276701749d95367801a00049b353d190961d3240cc849103120de39188369e933d2425953cf8ad2066c9e4880aa79b0eec8be47fd8a6a01641cd47158a86004400785150c1a162c2b488090e2a1ff440c84f50cca17b29e3c55907714f1631c826e8017002c15780eb00c2018c032805d278a4f1c8f2938d23754f1e075806300ca01740a893c727964a0a9e3c0eb00c6017c02e938d222645b406d8029029e11849d353c580160abc030806300ca01749e293c723724f2e0c281c8a78f0abc00593c500c2018c02f805d271a038487153c582a24f1407093c6a74f112c0068001274d4d9e085936709194f264258766a78f022c031806500be017488890db030a0744225855b0aaa45049d0913ca78b01749c683770116018c02f805d002200049e080e121b24454225851927420e2c88c87bb0ab21c641dc87df2787118424653c187824efe2a9917c8edb14ec28c800f00024e142b480b710220664393c7270ed94ef6045806500be01740c2824d0496450486d844b27424e9489e53bb843a09c29dcd119276b112c9d053ad8492090c1935381a7020e2a9d0c0110002146429d93b480170abc00580eb01160184031806500be4e8438d8151275a4ee489d824b25054ee602e8011000245f429c85610aa645b4947844b276f14649dac56910520e2a9d6c37d01d6018c044805d001a00041ec83d10aa60ddc1dc8461275a45b422593a7891a1f7c425874d02114e86031806500ba4aec9d992588017002c157808b00c2018c032805f00ba4e849d393b7276a10b48be86330ac246fc1f98bf6a76b10bc31d93b4a76f43a412591b8a76b0df40308063011201749d691c6a74f4e84005815906fa0abc045806300be022402e842b085e18ec1328639275a0f5488e82af01ba00a40a7847b0d6a304405b8bd0a743002c215805f0016022c030806300ca4e848e691b521ca0f0412b91d123a614ec9d353b1901a4ebe40f87e0a74f14640088001085e182c2b3880b0e321eec1c591d588924752058c0b101b94e860a882af00c6019402f805d274e442c92b916501ba0f04225802924b6053c23093a0a74f0df4157808900ba4eb29d0c51927130044000936b07154dce2599371863205c23acd3730eb1449e1bb83b28e3743ac12591ba801703ac05a800b04020df4157808b00c6019402f805d09921c6c89393b4a2f706140e7512781164ebc5fc471b89920f94030806300ca01748bd912708621cec0a8817106260c5c9b8917d0bee1c6a9b8c011001a00049b89178a2fb0ddc1da512787ca0184031806500be449c8e691b521ca0f0412b91d1270a474a893c4c906fa018c032805f011201740a8817106260c5c18c93ad24ae096c2ac84c907ca01741bb83c1077211dc23d847109660f7c06e91268e7747341bb93a08e37158412d400b87ca0df415780eb011602d4030806300ca022402e80110016000426480bd27121cec38d87bd0712146429393a7067a05c40a8917d04ca4ec420d821d234d4ec621893ad23720f048de53ad830a4eb28bec06100c6019402e917b239a46d48be939f86ee4e7a9d3c3e500c2018c032805f00ba4ec48bd8c7d22fb01849d3917d078205448e853b189920df49d893b588260f7c06e913b22264ece0c29378a7632f249d7c42904e145f69d383c1089645f29d6c1cf0aaa15841ea53ab8052053a9ccd3990eb14ea62f0825e8e5b1cb43ac53a786fa018c032808900ba495c0c283d5274b15540e7517b8022003400091cf02a24dc48bd5127a24a449c429c53d10a54e8e12590e6a74347348da939f8ac20ed29cec55f039d4e6e262811b02e14e6642e87f0a72f044408f802ea71300440058001017a4e241c353958982115a9c9c37707714e469ba84e2a71f0ddc2b083b8a71b06142b081d0a7171eec425879ca7131ef49c3c83f0e754e1629d8852a707131408d845ea703042c3df937f903e1d3a40ac83f10294d9e9b3874ca6fb1afc36c537b90961eea9bcc561039d4dde40a883f0f791e1642887848e5b1cb43f884e2a6eb213c3f9537390ba21329b8c44b070e4dbe3df871f0e9e04229b6c7c10fde1daa30cc5990c314dae24693698f764d9e42587dea65713d499587b88def1b0437b48538022000428c83890ad220a63dd884b1015185e41486168f271e4c4238852a6cb155c2ff458783ea096a2c2c58509ee161a9b1c5030a1217fa42dc4f709f217fa414c85b10ba2092394c72910514d86177935f8642098a9aec18703120c9a9adc1f5045d4d6635f833f0ba61b6a9a1c34526854d5e394874901dd4d569a38362a6a70cbc1968c80a6a31eb43c8c8510f214d3e1bc837b09654d362d2820ea69709dc9a4c1f5066e0c9a9a3c84f0f594d16137822ea68709d4163460790921dba302c6050a02181a070c0e10042038a9a0c7ab06c54cfe43287b586c61cae39587b4a67b1c543fe84f48f1f20ac3c7478b90ba1e2a99dc43708b14ce630b86cf104e213e428884ea66f059c1a4836702ee4cd63d5933390ba1d62998c8630ec31fe43b0532f90ba216a996c809265721243fe532986ce0dae42d885d0f550da62698b9886130dac1848368a64f059c269834902e94c96755841f1ccd) (ReplayFast.packedGroup 6 0x22c031806500be444402e80dd005600641ac806500c63e840a8916b001a4a1412a91f30a5e445212ac02d0032018c03287150516095493a400d805600640318065276a4ec493a91f30a6a06b40318065050a0034226928a88e70914031806504a60564933847300ba017c0328063048a094c071911088e70914031806500be094c88892570016022c02e80dd003200a40158151029e45ac23093a724ea2f941e39285276247cc29a81ab04ca08745f4860d250d094e122806500be01740c28253224211cc8a0824d0ab60732239c24500ca017c1299121030a017423990d9227a07340e484f705a20b7416b912d00ca017c7a0808b02a2436c9da87e1276244dc19390ff27a2084c0d5447380ca091402f82531e8244840c2800b049211cc16882d7225a4eb4032805f1e82022c0a890db0fc244f431c82712696086487f87150516446489b47e18116019402f93b5276244dc87f93d10a6a1f82239c24500ca017c129912100160614045806500be01740a88159277a44dc5f28beb039e0f1c2af913d0d6a18ec2398be90c1a44fa129c05d221e094a86cc1850aaa0732129c065048a4364005808b04a5095600683c70a5a110c1ce425382b24a9c0a891791f6e0174129818501c2037412b8255003200a4960814f05ae0c9c88b92bd06720cf40d392070e2a0a2c95b9119878e2f7288bcfb7276a4ec495b92070a6a44560d5934b0359443e12580e284a702bc12980daa1b3002c04581590292061402e93a5030a01745f581cf0abe1aca3cfc67509d215a2238c02901b90fee0088001276d09163cf80eb0116018c02f91bb07f6444c0ac815122da0914238447784fe0c9a238d26906ee017407083b901ba093c12884f70a0e15742a9801900524a4c947814f27620b9c8fa8277035909160ac926902a245b423093a724ee11c423b84611f460ddc02e80e101ba02c41228251003200ac2599293222e4464948859725020ddc9d8800f23ea190c29a851107560e721fdc79f00be018c8b7815121b245c402f80631e720ddc045805d27820fec1dc9115221e15649dc51718f3e017c031916f02a2436479c805d08c24e9c1fd910ea2df017406e802b005200648dd80e104a2093c9e0815902a21e7c1bb800b0116018c94a83b90766053c27b855d07760b9c13b81ad22de4994935926d0eda47ba8b7d171271649e48b7871523ed45c693e91710e2a47ea9c5d38b22d21db48a7538ba7624ed48f8529580ba4f040ac847b02922fac35a863b24ba4a52996c27705cd4a5602e80dd005202c40a880b5029e11dc2389372a4bb132421751bb82a21e7c1bb80eb0116018c02f805d24b245949ea844b2782496c9d093a724ba11849e35143865e0d9a3f0c21903551e769e4879c801f14ec008800f0b16183428a84f5265a15aa38fc71f0fc21232006c00d00024f3c17d479f80ba4ecc2b0837702920ee238ac52700220004225828b07164e2c17d46fd8d821bf2203c24b01c1100640f879e80170abc075806100c6019402f805d0016100420390e9239a11e48dc4407855e0184031805f00ba101c8e791bb0e364e32203c2af00c2018c02f805d080e46dc8da90e3077645f42ac855d2382471421691bf01c6018c030805d278246f404582350e29101e030805f00ba15849c693cd2746472a200c2af01d6018c032805f00ba101c200913b25764a0c23cc24b27951006203806300ca017c8a1911101c2018c03284072286495c005927500c6019402f911104a24a2411a82af0116017406e8029029e100423c928d08e64a1c38a92850c720f1c2184473880618cc2174401855e0174031806500be444406e8029029e056400c80b104a24a24127823506ea3e840459295250a10042398437251a1c549ec928688034a541ba847d09661004217863b0df613141cf84f709f61adc34d529586ea0f1c2969295073a4afe21b84b2a2870abc02e81850392101c005806500be4afc89b9121046a017c032824d228645029e8c08b00ca017c02c805721fe4ec486d5143830a0abc045806500be01740a8815921b644b40e784f70a02157c2aa9143227a1c5489f84030c66176410e90ff27630a2c9d852bf8496095c11a92bea79f042c9e8879ca763003c000853b0a364f3a95fc065080e002c95b92c1030a0abc045805d01ba02c400c8029029e4e94230806506ea3edc157805d257a14ec9ed93d708f24b0c38a92bf0a62100c217839f0c16110c2b593b109194f5e9eb84b2a7b70dd4239843725861c5495f93d98a62100c1cf53d7830a12849ce847ca7a7110c246440780160abc075806300be0174203938d27a6038488953d3855e4e34070910f1e720fee1dd837722fa0ecc27b850108ee11c494a84b307f60f8c00c839aa52b10042154407a7a608d400580eb0116018c02f815102b2101c93b9259222645b4934825125263e8c1bb82af00ba037405880190052053c230847708f611c494b84b3222e4464948871525034a3c93dc3bd277d4466298840b073d445e2219367051e4a52203c2350116018c02f805d27aa101c88783bb0116018c02f805d278245f488a85590aba446488d8715222e10b620186330859101e11a8377055e017412880dd01624f0400c8029029e11dc23d8471080e0eec8be84f70736100c20084b31f523e947d687151f4d101e93e8f9f24f2)) (q (ReplayFast.packedGroup 6 0x50d62aa800ea86705f415a942b837e50ac3b745098aa215340be836f0e621cdc39a850910961ea43f786230ffe1f3c3bb923d2866162c32184f4a8670dbc0be854d037e0e9c157943188c21a7a8f3d1e7074d14262a6817d06de1cc439b873510961ea43f787ff0f9e1ddc1d381bd08c208d4284869ea85f48aca16c0652482479ca0a542b90921cbc04b54298f9a4ffc0de541fa456507ca1245098a12190c30184f5284f162c91e5425a3ea019404b94238e6e1ea43e791d0a8430c0c615541fa456019404b941d8e6e1ea43e7941ba82a49042aa81852836469c17181cea8370dbc23383a70a8a48f4a059208a82b0dbc2a48465074d502e12690d8a803015c0b253f58d4a490a941c05d2816412403c807500ee48ac8d391f5250650041b7846727ea0e9aa05d23b2816077490491f5282a0214915853f06de02048d3805d08ce4fcc1d354158c161834137824d24794ef615a828f0f364ef2a05d23b00ba502c042808323ea469c2a0941522b200d4a0cc095282f1cdc3d488110ad15056a08941382be4862a08c541056a4ef48dd93f6a817502c915853f00ba0254a07c7370f521f3c8e7540d8e5e0252a05d22b006a456429f836f00ba4af440488490f8a0e9c233940982a2469aa03c21f042a0c9aa02c36d02be4564233844b074e0e2ca01d37b0f8d50060ed816324314ffe3f78776a7e71f349f98564a7fb12a420853fb8446032c1f2840f244a00e41c453f9802e008428a923b0a32088c912840f01954fde28a8568a7eb4fbc2b453f38fde203a9f8c569239e4fbe8908808a7db00d40a89158a7d70db429193e988920e2a8b6c36f0f960e8a242c377077e45b2241c483094e12129f3c085273d4f9621b8480a7c705748ac53e188960e2a9efd3cf27bb4f4409d53db80c204ec0028094a7b30b0c9de53d7806e00cc85853d586de0e9c09c93d1a7421f2a9e7c54908da0e9a9e6d2bd00ca4f1e407809527831fbc39a42ed8aba01e41db42eb85d60c6c176511182f644429dec17d27654eee0be82b703b606fc8dd856aa77320fc3a253b782fa07640de93b5a37e02529d9c54100da06fa9d8c37707614e9e0be80f5056a06fc09d93a38eea4e8640f8754855b01fc1da42a9855a0c541545379810a4de29c5c11b098a116262dc32f06560cb462d5385894a127c1ad86f8a6731a0c12a46718a7a145c32285651012212441d86708bbf060c02881a68bb7177c27c85daa58b1aec25f80b721d616b410792c190aa1e1e41587868f131edc3c452bd8a7e15a295dc535035d4ade22884b2a52b0d641725293884a108c73152838a7e1504941419982f600f41038198a523049c153528f8156036a944c0ab01951a8636086bf0e151a7634e85030d41218696392c90c1a4b120fbc0df03ee02ac1184847858e21843ccc8470f314a1e16a847ea50b10e432652818f8e20c64258830a4f302ac06e5269830e07dc01751e7a2f2025a8dbc065236d479615b81bea3ab08d430151d3804a14428e8c54d239f0dbc1d251cd84a209ba8e5c0a101bd471e1b78071074d47163b48835903e20d28e1c277064d47060c2855b0a2146fe303872e8ecf1d9c8dec84b0e6146ee3038808a36f0dbc1d2809322f31f14424872e88e3008c2385171884a28ea8b7cfd505163d928b6c04d0739191e28886c30c8e12ca8a1c057073945062a7857ea27f0c443d5885d0f4544f60bd936d033944ee1a38362a26f0cbc365512d86da0e22890c8490f89446615b8be4a22f05ec0cc46cb8d761b2a88ac36d0a320e22888c28b0a3601040cd50f58a3215a23cdc2fb0ede21243cd40af83ea02bc06d50f3884203ba878c4c1071a104a877c6c109b61a5437c50ed868e450a875c3350b5a1b3a874c32f0976133c873c4e321cb0d9c871c7f70ff21eca86dc6bf09861b6a429c4bf0b464ce236cc4c70db11b5e35f86d68e33005438c87168e77020c39d47e18d8219e437c84a70c991db627186e70ea34cbc3f8473b86ee11ec2ae83b88e470d7437e471b8a5e1602239c51b0331003e0c282d1039d002e0058061001e019403191b9239a017c874824b01d6479407191e6885b0c0c35a425586b61bda071c63b04dd003e00580eb00c2018c02f805d001e473c875871b01c509163918750801f002c045806100c6017c02e8245236a438c9e091bd001e47042ac82510c521c548be8603077616448db91bf07e6214c8e286e9238d003e03182450016018402e93c1237a46d40458255236e0eec216917d237e157400791c50c8a470a12ac06100c646d404593850eda0fcc8ce91bf0c664eea122c2450ac20ddc005808b00c2017c02e825508e64e3486c873b21e243b43148715077245f430186950776164487a90e721de0fcc429473b84aa002c122805d00be018423980e28e2b18a43024473849609348784255848a002c03091d30016018402f90e500ba094e12b80e2848b01740c28561039a0914125800b0ac2022c030805f00ba4f048be90ed077614ec87383fb089243ca122c00b00c2018c032805d0e764f041dd91d12396002c030808b0a7647541fd400b81d6018c032805f00ba0914005913b2576443c941400b848a018c032805f04a6495c888800b2512003612880e080170914031806500be094c888805d01c60914031806504a6002c0ac92668017091412984730016) (q (ReplayFast.packedGroup 6 0x42c2a46c0e52412522ea439100a913520c915809528e248941b6873110961eec1c5844b2909521e12590d8a907520c01a93d7290b05a48ac54838a120194a418094a7ff4ffc3e65483a4821cdca40c7a90f9e5092a3ec7cd0b161fbc41085ef0c1651de2bf85850a5a0f42284c55128c61422a37c0630129511e3dd884b0e620252a16c40f0735506e03080948a13506c8fa8509245650b41bb85511f1a00c401c93d7244a14b41de83b7073611bc23a840d881a0ffc259542d80c650b22bec52d0af91e8601c87a0a85b511c04a4509a83647d4031923b24121424031942d243251560af8095006a4562a16c063012a00148b6942ba7da469a8b6c063056a119c09d8755103e45b2284c7350a121fbc1579454a83f00d48de541d846a037aa0dc551030a506c91581cf28e20b8c91291a70072018404a873110961eeca1f541b830a154403281cf055e0b8c8d3941d012a0014233813b0eaa207c3e5941aa83b0194a0e51e7a81648f430dc545239d0e9642587bb27d503de91c80f70c36507c8f383a52475507e2899209283e154ca38857f244a18b428f923aa83f50ac30d941f23ea48240ec92192456490403184ed09ca50543e687c50fde21243bb872f285a5174a3b542da482018c16191a7012200d40aa9158a85750c4a3e541f8aaa51ba30dc4ed09ca186ca409241283e47d49f48063056e50aaa0fd1e7247650b4915941f0aaa144c2c083bd244a148c91f542da85a52069fa861aa8ff19e4288542580ca505230dc61b0aa65092a29c62d0afd50be16c82df064d186ea17861aa84b51f428994528c3748aca3e9425030a48ac032861aa85f1544a17547da476479e28e923e81ef48e48f380f6a8f30ef42c051e7a3ce51e41d2c3a527d151a60309468a8db1524a2d43a58a5607648fa9209030a15540e6862d04961604880805f074a48ac1de946ca8f3479c29594790aa6514aa3dc7a9108951e68f39431248214ac044922b00ca1524a3185050aaa47d40ec9219241218b42c283d1282a1f343e287ef10921ddc3979479060e0244018803527ae45642078121073d51e60be82af28ef0704a3ac23504dd51ce42587ff09e951ae3f78842a8c714aca2954318a561544a2951e7a8c6479ca184837906e1f0293dc8491075479e8f38553030a0734904824b2202017ca35927b24490ee62a983770d5248640ec91f5030a073c34483b8a8c7479ca389225007251cc8fa806328c648faa39d1e70aa651baa38c553077a14b42c1546f830a0734904824b2202017c9e7852d28db4894a35d23f28d300e4a31d3eb0cee02429e7d4392485479e91591e7279e1554a18d1f503b24fa29e7d3e9074b01941b781d923ea48240c283a4a3cf48ac91d91e724324f3c8fa94310a9e154491e858b28c55196a2e8584a8c749042a6817d00ca0dbca0a87c710961ffc27a94598c8a48faa18d23b24120194a3193cf23ea1534a32817d00ca0dbca188091006a4564a2c83a70f8e1f3442587ef0ffe2084a13869b0bd600e42bf94678a5a48922f5c6dd0c16188c91e858b0bd550c61b787310e6e212c3d487ff0f9e509ca1883a6a8cb0abc032945b234e0b54a31d241282a1f14424872f012200e4912852d28bd516e032836f08ce516c1d35461a51e4402a2fd45d0afd509e27d86430afe13d43119426a8bb18dc92153cf80ca0dbc0c28555001e073c8d382af05a649049e7846d28b71f143e58849103e1cbc3aa8091000a04ea8f3d22b00ca0dbc0ec91f5241206142aa83a5839a502c1258235247a44042a283a50f8a1f24424883f0e5e1d1406c8003012103de91c80f728b6479a9f4d14324314f0e2a993c3077a48941b6803927d14f0e1bb83b727860bf622182fca8b7025c398884b0f76154c295941f0b020ef4912803906da0e2c224923ea8af05f403191e58a96479204cc2af039d025e04b8001013115f61de857ca89b0b4c0e751e7a89a479c8fa54558eee50da8f3d22b0a9a01941b794572432515401a915923ce51662339450a8af48ac2a680652866469c9f694558a9a46daa26d23928aa48ac03280970e6e1ea43e794152899515691c8555030a48ac03280f70c37025c39b87a90f9e073ca0a924106de14ac17191a708ce0e9c2a2923d0c364502a29c57f283f18ac92140f7a472507c07b91f500c6511c04b545182aa469aa23c73110961eeca2393bea89f152ca26d3f52481512e23d91a6a89305f40df81b90a8e08d491e861f0dd2181207bc553030a03dc90c800f234e073c03082af05a6025c920872f08d221243a99441827603d48dec15f22b1450e355924281ef061491d80f726f10bf6224844d244a450c8ac42dd83fa0c9a07bc1850aa60ddc17e91a705ae0b7407b87a1a44a0ef41da40f7807203dc04c8677a37a1eea0b7c149076d03de7c6836d00720e2c1c4844b07e6456485880f7009e00bc056816f064d0bf61578061012e1cc439b87350e5e212c3d487ef10921eec3f288450f421d4c17e944128924904234848d091e04f425b84d306923e2a339c67709de19ca7c5cf8b247e191433a86730a861db2a24c55306ee1a241db9447a47e0ef4912944580724faaa20d441244a0db401c838b0712112c1f99159288705a48585441877a2aeaa1fc039287b4fac91f543b8a8617baa0fd41f247150e62aa86370afd50de0be854d037d) (ReplayFast.packedGroup 6 0x119c9d5943123e94eae1b793aaa863412403e910101ca510a9efc46d05724f7a9f4d22b234e412490c805d004a50c492093f5245641249f491f50aaa51dc904860b2846119c2aa836f28a6188c91d923d0a8a162ca2d83a7055e1f340e587ef046a50f641085eea75707649d55431857251b2a11c52d244a51a491f53e983b21534a1953ab8a9a4eac22fc2b5286d022e91c808b20920ed422f44ed86da508a22fc08b209248e40b18157243248ac27691a708be119c03783cb283e489222fc2af056a117a276c4ed00de027c00e804d009248948ac93e923ea119c2aa81cf055e50221dac3770aa60f141da542d830a4de2a15c5090c8a19d4a3d8778a74b1a24175445fa3ea06149d2445b88b6128422f54238896010c24687df0fc6212c3f787bb10860e2c274867485af01c416b541fa7c6502607a844b027612343ab87a90fc94fa690c82b50a9a01bc1b793cf88ce0e9c3e5881f0eaa04ec07a93e2a7871a2424153b586ea0e729d5d3ff074d479e06c93b90f91479627c8602a2db15442bf5143895a12a423e47a186420962276c157234d05be021844b01ea0e2c09d87b901ef21243a9408ba47203dc0b785530116144c91f851d0a4648ec91283bd0f4248221dcd3ab01b50bf627684e505ab0ad40df416f8772450c915921902de42c49eb82d482df48641dc922b00ca05bc04681d923ea0bf4904416fa43248ac04584e909ca45b40b79240a2db4fd41dc42d5a91a48248fa81d905a93e2e1ba8053285920ee3e6946b0ce90ee61dc883b23ea076490c922b011a019404584eb09ca05648d38467074e1f2c40f8755287a0abca20483ba456482403293b4877348ac90483b92432507c16a474f846a03821dcc08b0a260b54002803522b24f3c8fa916d28110b56032809505aa1cdc8fa87a90f9e479a16bd41527fe142216ac065284602520b7c065282a11943e687c50fde2124421872f0cea025415c942a81170b548a182d7011a022c16a8f8d243207648fa9209030a1554a4690d9039e42c412482fd24560ddc0b782d7243248240ec91f5281648f416a948d2162022c04682fd24560ee492085430aaa06140e782af234e11a491f86450cea20f441d884b10921eec3ee874e8f4318b42c042fd8aaa06140e782af281648f486c824923ce1f1c3e687c510961fbc42487bb10861f7417e924108ca12342478673096e1b7c3708f8a85fb3e3416c82e3247e501c8d393eb04e2119c912857b0aea12341ba82fc85af0b5490487a105ae4fa23d0c06300be522c8fa450982fa479216bc50924561e849e1809482df0b5ca0382710af605ba9e1c7370f521f94398884b0f761e8491f874fa7864faca33450985aa01949fa92410e9e14248fa4817a2020394858474fa4120194a4690b123ce1f14424872f00ca1c5e04a8035290917ae15b82b528964902284c2b70e2e50da1c4c159234d0b56284808b011a17ac85880e5291a482488091f502fa076490c82d50aa651c4912836d0e9e0abc40b92410a9650c411a8251038248f43b89459109615fc3dd862d07120fcc91d543186da09bc316923b07e60e249bb945c902f05f4a18943f24761f041f987ef102e1ddca2e823504a207042a3923ca8bb09bc133860b0c46080491e93818b1616c216ac5eb21624824284948d23ea076490c817d011a022c915854d287a0abc16a9241270208d40e08717a9021de216ac1d9243250c416a8716a87b0dbc183828502be05648ac91a708ce03d41d387c710961d3408342d5846a15341b7817d055e0b540e091a70ef21ea43e7942788ce0e9a38bc2670e2e0c1c19b815f27bb08c419082aa8e2f15341b782af05aa469c0af915908ce03d49ee83a68bd71424046808b287a47d40ec9219241217ac38b9426a8b30db4295923f247619149f5932b8b164caaa13d1f52482152ca38922506da05f43a782af270208d40e0877110961eec1c5844b23794e06a2e826e8e9f0db4183828502be05648ac91a701ea112c9c047178a1217aca38922506da154ca1e91f52412076490c808d01163e34a18923b287e1f043df87ef103e200c3bb88210e9e1c5c880940504e248fc2249427060e0a140af815922b251648d3542785960b3ca03540582fa182c311923d0a8e08ec2c59427038217b415786dd0d351c5ea38922502fa4a3c11a8251247a151c0e082af060e0a140af815922b2469c07a844b021517ae284943d011a022c91591f50a9a0dbc90481d9243205f40af815922b2469c07a8467280a0e9c91287c70f9a1f2c296805310961fbc40f87ff0f761c5c4108755002a04ec05082af05864fec920923b0aa2509c2bf85eb0d35518e07a813aa8b303d4085543d8a1202340458f8d030a15540e681cf06b24824a058243247a4ed4a38922528fa50f416b9458a87b49042a1943ca8b3518c193543da34e490423482af287a1f043f7884328b219d2a3ec555030a073412181cf1f1a50bca31c21f28ba09c29dad40b247a15540c281cd046a0224915946323ce1514a3e923a8a13142402f800b220249e485845098a124904a4491f529064f5ca4791a7276a152c0be81bf056e056490c5483a91247d4a41922b0a1249043d09279220248249da854b02fa06f411a823b247a5246311826ea91f152c0be82c3276a06faa44d483245652243d0c55306ee1e82a44d48d2912)))) (q (q (ReplayFast.packedGroup 6 0x46ec2b4473586de4f7a0e4d3ef0acd002604590490012079490c81c900ca501491542d187b245f20e4c7350012412404581e5243207748fa81c9010a074492093cf234e11a40c29379055e518c91f8756839307248ac808b245614fc1b790490ea611841d387c9107e1d143e288490e5e1f1c42587bb001207748fa81e524320b44040807d0f3e120c88080910ede000c1cec23501b10b460459049001207748fa81e5243207440aa84828393022c915853f06de41243a98461074e1f1442487dd0e5e1f1c42587bb001207748fa818503ca48649048563006a0f5c3688091244a0dd43cf81d109060b44007848d039213dc221824b07391e7e0459049001207748fa801700fa211440b47538116412400481e5243205643a9476f830a0b4c2af81ca8ea7510c8d34735a2b2022c824800903ca504a0e7c185039e073416493ac83a3061491c4009a0921e7c8fa806303a223fc8ac94510f3e47d40458541281e23fc8ac808b209246f43cf91f50a82512c912805702fa11844058809101e212c42487ef0f761d4c3b78735037a025404b8235001200149eb93fb027123fe82491bd08c250823cfd3ed03a246f4230943320911b461b6851927c117ae01c809483a346f423092092092022c9f685eb00ba018c030805f23ea469c88081850ac211ec125924103a20abc3cf87a90e6e025c005928f216117aea26815124324fb404591bd2092469c9ed92410da20eb404291f50bd6300c3448be48da346f4045921927da41248d393db248223fc2ae846f08ea51349048f8d289e5124272853b0a8215b491e91f50c1609340e886890d2a18042ca8593285e12cc92186d10e11513e824880f0fde1cd404a816927ad23fe90c818523ea17ac47f868911bd513682491bd08c24564a10d4230e6e48fe3d487e527d248fa9f6d049011646f4230856324560f5c1b7853f00ca0e9ca2587cd0f8a48943f78849101e1cbc2b493f7012a144c91d8f8b27ad46f69f6942102aa46f2a10d1a727da50848fa904900c2515404585410e6e1ea4408940ea8434fb40458563284248ac1eb846717f9509e1b79426a7db4fb40a891bca89700e49e390f4a37b41248de91f500c6022c2a091592896508a9f6d0492432022c90491a700c246f48fa854105aa50443bc876f24761ea442488110e5e15ac04a860b27ae088c13853db88d24f6a8ded1bd27d9512e39b87a91022512295bc453256d5126045940f8ad2145c91f53eda09248ac0329443234e4fb4045853f281d4e76040818505c64e72a21d22b0116158c1eb944188ce38f29edc2b927b61e7e29e879ea87f113c1c5c36d071550a60be81be85ab05f42a082d4a7f7211406a9460a7f305f430d823b28514a0e0728092908b4824824808b00424fe49fd92828f3f2044422879ea86706149bc93cf055e50cc8d393db8f521cdc3ab93daa8672114408808b055e0b4c920853d0f3d50ae28b92bca79f06149e75421830a4de4169924108d25082a11c03501294fb69f68094a80b018ca02818523e95016031806123ea469c9e7c2d126f148e62af944ca37b02149c7481d86ee020c23d83b69027162c3ffc5ef09ea206c42587fe8f8301b49d347a3898211621ced101073a039402990b08f370764031854b28551db6268876c8027150c00947418a9e188c2c047179096204a2bec523089e19721d8c1d9056e1e6c284438990921d02167c83f10390b2e42e87a30621004e2c58675107a211442587a90ffe1d5c27a80130275022e91c808b00ba0e24042808300f201fc8fa91a7209244040be83b105961aa4920923f0586152c23486450cea2104422881f0f521dd43998757038204ec09e800501aa0242165c3b100fe440403c90490106469c04291f50aa601749049471244a51941d682cb24820b0c234945f06da144c0b791bc85970db4165862d2476147ca1f87c10f76212c3f787711036200ca0242cb9f1a15fc27d94230d3e039416582cf2162501c13843b1810a47d403f910100f2412404191a700ba009c90c857d289e0ad40ec817d0aa606fc3b787751092207c3978755012a4f6c01c8461244a0ef41d8457da3ea48640ec91a7056a482438b854b0a8e490491e86230afa489401c80950e6a1fbc3bb9449248515f62a9857c8e2f076415a817d286606fc072876f2162212439787168713022c91c93cf02c60e22a1ec0f50896010c08553e9889a12321c4d2390712022a421c33705551d3619c8326871348ac9f491f50a9a41249e7874d0d52490491f942508ca19143e687ef108619d416183888e9b4f3c0ac93e923ea4f3c02e91a7209248ac2a6836f08ce0e9c3e5881f0eaa1f1c425874d02be456401a80f502760abc1838285020d4fa69e7805d010201f49f451e7a3ce186a9f4d1a7209248ac9f486a9248248fc23394250f8a21243ee848d089a46f29f4d101234e1554915947708ce182c9f492090c4618b40af923d247645642a2861b0b1603d43e693d50fde0354a1e53e9a34e412423391bd006a4fd404853cfa4564fa403b91f50a9a486403a91a7056a0dbc02e93cea757119c9d554318c8a20ea9fac7370f521f3c1d1c36f07454fa68249219245601749f4808100f647d40ec82d724824fd4824910102a248fc2a6921903b245641548035051e2d1c9db80d5236d4fa68249219245601748d393e902ca) (ReplayFast.packedGroup 6 0xe6a9a5c5410a9a48b23a0c5510d52160a053d34b014e011c0ab874121c243fc233806f02ba058c86b936121f643dc15a854d28c64f441d44811856a518a3a0c157269620440ae80a702c6011c9b08741288220440ab934b02ba029c0b1804726c21d049c68e3ca45714b48d18981a35e217602193ea8e83469490b91f3056a481c42e8741246208ec6d48cef06b2260242ed21722ae14b4911845b055221749194811902201dc0539209808e027a79ac465236120460b1934b014e055c0ae881121c2435c87d910321ee4d3487f47c188ce1f02408c8112342510490b48119e6a38f4408846723e5204603382b51022076c916915b237a119c84fc7cb2742518a408c2b5241248b48ab87f72456204279ad1a5229646a48ce81db0a8246f43ab91212346202447f93f723553cce15a92089ca348548a9875724352606131832105c921260c2855b22f600bc13e810089c3212490144df88ae12b420942ed80ee2102159c46708d248d209cc7db0f79029e0ab935921c2427c00480a7220620fca2090fe814f43847998f3505da43fc1b7806f08ce14fc4c083a90f8e1f2c9d093af091e137c270815d02c6435c87d80f50076518c09c8719056612340538177088e1d8c24e42eda1c201e417683b7220e43dc16184691b56394418182eaa71b11948d891b30d4a390a9acd34b02ae4d64004536180ee027a2b6c56d09ca15aa9acce3d26c24d649bcc467214d4d86857935981ce2ad29a6c1db056a119c1d944eb82fa0ad416a81db01321dc42758718a69701e4893483f80f220fa9a1c15d08b14b161ef80b2a5773e242594015a7420052942c35926c1490e8d082c3243d49061f6912ca47f039c856523d8e261ee291dc829243148e690c85190086202c9bd838aa45723fc91752258a7e473a90cc5190acd48268de93ff23e943ae1f6911490bb112c1478d529097212c8de48538a620e6a428c2af0d45212e3e7879f0379212690581db23d92106126855b03990ede2b083b6907f154c1db482b80de4f5240fc5412775201e03193b6900b1aec42945098a821422401c54527f120062a285ee8763018c1d847f980e24eaa3fbc1db28211fbe19a92c48fdb0cd49a6473586ea1cd23cdc2b70f350bf603682fc88bf01c422f447382f611ca3f4c6bb21d505ce0b3817282ef059c0bb419d82f606720cbc17b032d066e0bd819a870b0db41c2438786da0e1a3dbc2f3268505d60b38174838305f40e041b982fa06e20dec17d037906ee0be81ba8dc71af437146e58d7a1b92366c6bb0d990ea61b783a88d9f1aec36746e78d7a1b9a3b1c7b70ec51ea63fc87f68e3b1ea438e47258f521c9239fc7a90e7d1cde3d487368f031fbc3c047218fde1c823f1c7ef0fc51f363f787cc8e8f1fbc3a3473d8fde1cf23ebc82b0fad1dee415877a8e9320ac3a447a590a21e923bfc8510efd1f5642887d48f4f21743d3479590ba1e523f3c81f10811df641f877c8fb720fc3ed43db90960f6a39cc84b0e711c4e42487128a53201c29444f5900a13d23e9c80309e91f4640084f4893b1fb424e47a78fce12723d2c7e909390f6e3e883da8f031f4c1ed43118f4e0c423bfc7a5062107ce3bf81f28efb1df40f9471d8f0207ca00ac71d00291c4e38980148e431c8400a47258e4a005230dc06b0c3547d6038943685db0ddc17642ad86ee0ab28e8c183257514863619284833314840cc51bd80e2474236cc6bf0db144460f09110801f0204007471b8aaa1c6a326c6c30c9907fe0c381fe8deb1b0437a46f98d821be237dc6c10df507360c281cc839706140e543e386f20f8a0d7c183035d06b60c181ac8353060c0d441ab830606aa1ccc37507310e7e1ba839e8b2f1b142cb46d58d7e1b52369c6bf0da50ede1bb83b68507062414141a78306069a36dc6bf0db50e6e1ba839a872f0dd41cb481d8aba20728d3c0812869440603e9486a1df0d6c8774f8d810a4e323fec3750ff9205e2639358902347cc91185410ead1fae035807121ed1cd6202839a81170c8418e82e6801300240ab808a837f182c2ff40998a8205f43a281be8117469c045806f2456002404c806722021584904823380ee061412581cc81171cd4045422d845a0c5c11947e58d121aca04cc735013112469f5936909211eee30685648ef3127418888170fd50ece036817d28c64e8c9d9422186ee11841d94099a34e47d4036808ba34e02641bb80090116486411091f502fa15040ed82b527661de43d487e5102243d42b492250a260efc2428443091a118423482ed24810886004809900f215848be9209030a02640049379055e469c1df9225237a022c28c8185013215840048079039a093491e853b04864de47c6942f044215943dd880a8443022c305860d2476088413851bda48211a4a0f47bb90961eec85893e2a2b301e48be50b180861b42824c55922f93e2e03c939e91ff14c47c5484586b24d2a40bc7f90f4d1f1603b81d08f3f1ea43bc42d583b60b5204cc00902ba02623b7c2c9064d1d568dd85668133026439ac16300110e9e26d872281334564045922b0a7e486404c91f503b61e7c3b74099a456022c90c91590a7e0dbc004818500ee1e7c8d380f508ce1cd41d392410f96157c40f87550132518a3cfc15700111dbe8d38467274d1d5e02190f510521b423a9c1db277914260ed85090e8b)) (q (ReplayFast.packedGroup 6 0x202495e4a3da1a603443058611263a47349684801a60e20048a480690a82058c979939f0eae0ad48cc815323d520060ed879782c64bca273c54103ba06f220dc797058d105603181dd28450e1e20a84a308350ace0218386848750740de421595ce2bac2448ae081ef172c31e40d1a47643aa053c0d100ee03dc053938f21fd029e07b80d1014e0854882854502ae43840378467027a1f2c9d0807702ba058c86b90fb28c60abc15c917b0abe441a10ac36f00ee156c8bd82af02ba055c86b90e100de119ca3193a10f9604f4272853f02de440c1e590fc827b01bca1341098c8a4fac33a87e70f7d03de06880f700ee15548bd82af039a08d405383cb001205740ab813d01ce090c03581092816467c87b9150821301ac84f810900d647e43e387c90f964dec16793a1042a119c74d94630aee15ec8a8943922c508568d6914b1002010c22584e707150426004842523f20854084424380ee15548bd81cd07960f149119157234a481c0338243056504f605380f7027a2b542bd8ad6827b03dc068807702ae04f479a940b147a467a84fd1a322aa429c84f4f35827a055c0ae80f715a20856305846723f23cd43e3937b04293cd679a86a52365429e23391a2827b057405380f707960f1409e42b3a15e3e241579409244e0aca09ed1572446112c22d8ace81ef058c09e80f700d600241d080a7079e0134853923f241614fc8e787cb22424ebc40491af241a14c4207839f0886055c859848ca1ef119c84fd09f0745429e07b813d214d42ce233919ea14f2b442338157233d428e13b82a2827b034403b815d01ee0e844208009014e0f3c0268157027a43da415c55f039904f603591f90f964e8409e921b2352456c2339463055e0ae48bd855f248d04f607391ab1056039c8d5853f23f2448440487cb0fce4ebc9d087c9059e46bc2b284e709d204f411a85ef235a4924233840f22b904f603581cd2796157c15790a308ce04f406a8d04a14746c479a8674905714fc8fc912110121f241679379214e42cc85180f50aca20ac27380d50bdd46ae21186130c2249248d690b3081e119c73050f790822b448fc8467224246a48d688090a7e18448d78ad5235618c48d9452184fe148207bc0f721ee481a914c1fd0a214816414856c81ef058c004920501ce034403b815d1082055c87b8f89245a48c48d29157215e14ec308806701ea03dc91a855f039a45ec121922782d650ba07bd217245a198423482b91d3a3a6c09d86b501ee18c440491af245d48564058564a40b43dc90b8a3b02ba2a9417c82a9150147e6035861b0746119c8d651a1a7e6473a8cec53f0a324fc28aed15d091943de0688077271d3946858898190521592068c98101a243e24c0c0d123da029c0ab8e5102c603448cf815d13020f2c8de92050f964ebc233877122a1394605380d102c6055c4c083c5240d26062708981233e4d648f64981a3da13840349207077e394490547eb884a3a6a10ac4671e6a452c2a8922b0afd04e61f59114826f04e421340d1814e03441e283cb026e43dc87f90fd0fd615340ab90e108ce0ea43e593af04291dc6225848c842b0574246844b21ad04de05380d107960f1409b91f323e201ac0ab919d08ce0e8c3e593af02ba1234225914e826f034410a813702ae05748de87cb275e1f1c9bd877108ce1234224844b22bd1dc64c0914a870f112c1c34137814e46f43e593a100d20f2c0b1815702ba04dc8d1915508ce518a10ac0a701a20f141e592230ee2055c8d2806902c6057490b9157056a502415992370c6e1a94387827104de0d74374821504c51dc605380d1078a0f2c9118009215e01a40be815702ba46943b8915690230d6c19340d181a2204487b910321fe4d2c3f5815721c2119c1d487cf0f3e0b5490a50aba82a11940844811814e03441e7804d001220448fb91f300d614fc8e787cb22424ebc40491af23f214c40ab919d08ce468407390ab081e4f4c1cf51a1947a47ca408c16310214576221839f0a624574226924a902303448d0921b245a46f43e593a100d2055c0ae91a922b6119c40851af8a2a184c2b251a181a205740ab934b235e485c8a991a1237a119c3e593af091a113490e51af83b6489c40491af056a4e8a8d7d1af2349489e034860722420b548de91a4947b119c56841098f964ebc24740d181a247dc05383bf23e204240ae914e8213010c858844b0f7e4dfc0ab919d01ea0422068c0a7077e034488190fd147a48560b190fa947b15040ed90f50eae202486b860702a643843bac06d05a903460b180a7077e03443ba8157147a05748d4915b0896010c07a936f27d649123b8c04301460fb43b84a3d814e03441df877502ae076c0ae91a122a603d402190b108964dba3bad22703b64852068c16301a11dc61b680f508961c4c3dc8386826f468c15a921481a3029c034817d077e055c51e8e512436489c8d4836d056a05748ad80f50086112c09b81b905fa034491e838a826f1dc43ba87192742033c09b4a3d80d239440ae922722b6112c22d8a3c9ca3150491488090c0e05742a08e5105aa468c3ab914aa74f04bc38952298ad2145c28c9228a35f50ac8d753a380d20264a1485170eee1f348de92329ca3486c2a08e50a6d34da41c2539f8a3202629c6c5170ad143ae01f90eaa6b33ccc901521188d248429a6c04d0a5a) (q (ReplayFast.packedGroup 6 0x89400b8031215e4c6c8d690d300a601440279307249a46640ea81df0a4e4a7496892f30aaa44040e79149043e017c883931501d20e728d6d2d1215e4c6c0188017002a426c8b1929d03aa493402c9307235a458c94e80152136018c048873126f6488e9f5931ea35b005484d80170032039406e9148a35305648f551a387820ab28b1c0152136440486c9149046a017c05180e501221cbc1c480d8a15f00c400b8019002a426c0ee81e3253a4b44926805900aa0144983919921a6468c98680152136458c8579148a347146400a909b235a452402f80e5073b0244398937b287e4c7a112d31d044a434c00a909b006640748d4930d2346452402f80e501221cc4397873907120e7498d81dd03ca078c94e92f325a249340428561039e47e610c829d034d0e7600a909b01ca028c02f91f9249a075494e8085073a43628fcc553002a426c019852f0356080405d83e523964c1c1f693150782160431c92d0a3970ef41cd51a3802a426c01991ad2636468c9689315220203ac94e806303b20244979873126f64c7c8e591cd8d564c8a8e5d47123674fac98351ad80fe005484d81dd253a4b4412591ab8ac207328d4c015213640748ae931522c645248d1931b03ba07940f1929d25e64b44926807d04964f2c0e682c9059a13dc8d2c1ad03560a741098326a347005484d901d25a2440494e81d503b24934979852f035a06ac10c821305320c9c12793c4a2c700cc0729104a2bb1514032803301d6440c8e74225a63a005484d901d044a49340f181d503be00dc98d929d25a24bcc88091a70aaa45248f5915d043e073c042930d0c361f1c3e5937b275e44140749315263e119c9f5848d260e110c20283c70731441602f9104a2bb005484d8225249a4b440f1931b22a309c48a5c6372645441e31c8270844b005484d914b25e6089494e81dd220d452e00a909b03ca441e968931b09f3086c79a4225a03a4b44112821b0356177c27b84f90532073c9d68021039607fc1668326a20b186c881d1790121089614e8224a1ff0fb45fb41c98392473a87ec06d056a50a287dc27706b20ba287bc49f0901438627b81aaa1af0cdc9ad50b382424cea7c5c14302013cd629781aa8f2f011429383b505161b463e1872703350ed6225838a802b00549684225844a069a159c527222e4db41c54137a2f607340d68845035500ee29a81ac802b0ed494e82ed263a01dc1599149002a4c34035861b0f924ee409b90d3014600ec98a80e701b208d49e582af0f2d00ee1da929d00ee13cc983815d233204dc869803b05664524176931d002a4c3430d87c726f6112c368838b2636144c2aa8e51879a2b9e31c858089e701341e4809e826f0acc8a483b5253a0bb498e8015261a186c3e3937b00ee05748cc8047013e04dc1e683c9263642c49834137876a4a7403b804705664524176931d002a4c3430d87c7279205748cc931509e623c498d861102ae058c8f5848325e604dc2339111055e3a6c92693cb04ca200629a81aa89e713cc3cbcf35026f0acc8a483b5253a0bb498e8015261a186c3e593a102ba466407a813689e70ed494e8077008e027c00a82af22f615541e7413780d6119c09d4015876a4a74176931d00ee05748cc801521a6011c04f83bf078a0f0c983931b262a14ec30885191ca100561da929d285a0abc03b815d23320acc8a480a3007604dc1e183b7013e1184026804b02924c1c92691eb06da05ec03380f5002a04ea09bc3b5253a0bb498e815d23320acc8a4931501ce3e2c1df83c5260e4c6c85883ed0c2204da275c21b03550ed60ab84eb263647ac279930d00f20ed2279c15d23320acc8a480690a9a04f423387cb2742518c15a879689d705748cc82b30a8213ac0ed81d725e64934025931f089a13cc986815b23d61d9609e84670e3f1c7c3e544f380f2027c1df880089d71504159914900d205748cc8765249a012c27992f30eae4c1c29a81ab0436434c051803b02ae47ac07a84ea89e70acc8a4815d23321d94926804b0a8201a40be931f089a145c3ab8569260e202c29a8831035606b410d828521a61974051803b09e61c6407a815b23d51d962a080690082146c3b2847304022b9c4048607037a427e11a826695cf159c30582708ecb15043b293c90c0e202c0de8567046a28f6305826e8f8301e49df44798c4e4c8a203c079078a027a159d09f00e61f04159930711e24c6c026809f077e4c34573815723d601bc233813d0f964e84a3182af02c64bcc0ed847925390ace3cb87c1147a4934159931b03b6101c94e42b3809642cc88083c5079a14bc94e930d262a06ac2a6821b21a60fb4159909f82ba4662159c2b3213e1ee2859c7c100e6027c025924d02c64bcc51ec1e103a64c6c880929c8ed34dfc3b447c180e605748cc87c1263623c49838043147a012c926852702c64bcc145819b0ed24dfca1e8f3491e301341e5809e8f83055c573815d23321d5c9838073009a027c1df930d06de429c869803b23d6120c07a813d00de119c3e087c711e24a7438c824b239528f60398a3d2636440494e809f078a4c343e0c54d02c6055c0ae92f323d61f048cc4a3d947a2b9e29c854104664a7251ed0a715ce28f498a4ae795ce4c3403983c3013d2b9e29f8ae6a15f092c06d50a7815601cc06e4ae795ce427e890813d1e6b055c8f54ae78a32) (ReplayFast.packedGroup 6 0xb2492681d5006a452402f809525a200c4311872f22421cc49bd8097253a1ccc8de930c8e67005484d80350e9e144c29687328e9f00c42a78581077a46cc98f42c9806214bc968862305911cce1da93068b2b1d9c0cd456b80aa4362164d1cd2281025e04b92d0844314d402c839e83ff203c2b640978062156c00a909b203a093404b81cd0396008400b82210c464c6c0f281e325e6493416682c923f20c9c109859503fd0886018824d0ab64794018824d0ab6073400b81cb002a426c80e8221263607940f192f3249a0b3416491a48443005484d8031203a45048e692f303be49340d581ad0432084c13b832706b6181204bc031049a025ca48931a812f452404b80152136017c08590d304424934112c0370129088600a909b043601440d585350bd64c1a04bc031049a156c00a909b2292017c3979121039a0214912930c806300c498d931d044a025c926851b0a7615a451b90d3044a005484d880f2782002c00a909b044a28dc8d490d2821700cc02f9282812f005484d931d044a088494e8063146e434c0859149012e1cbc303803126361d3c2734221812e1cbc890873323d600c498d931d010215ac3089315221e08848a4861b261915ae04b93c1101e4c74018931b0a7608942b5510f8e6647ac040910f25a1025e51b90d3044a005484d91510017002c04b5151802a426c51b90d30066089404a4733802a426c51b90d3006608940308095263a00c498d853b044a4f044078733262a18442b547338e5e44843039163249a005484d8061263a00c498d853b027a4c348a882218e664c1c1dd82208e674f04407931d00624c6c29d822521e9088639993af0a6a01649da8443044212328d6c059276946a601993c6a2c700c498d851b002a426c0308a3721a600cc98e853b044a50628a8c03126364c7400a909b010a01fc94e91a3229128de9688015213628dc02f914900c64a7402e914b84964a3a51bc031263628dc926851b22964c7429d8225002a506484d4a37a296089400a909b146e452402f809522c64b4251bca3722a24c328b1c0512782203c8b151a38476139a8a5c0152296426a8a8c07f24f11cd61dd8734946f4c7451b91490c361f344079150a2c74c74018931b0a76089410d81ab0a2615a28a8c03126360894a15931ea29700d40b49198946f02ac00a909b00ca4c74018931b0a7608940b4919928461cbc51b929d00fa03720e4c53b0c220722018c03125a1441603d80dca1ff14b41e3873580a61cd287ec52d2395436629790af853e06b23cec28d0f393cce04193be8487149c89641f78aa6468a085c547006603948574031844a00c48698015213607dc98a810b048614b498e915d261a154c8a585808f3b14940cd4243a62a434c983838721fd07de00a909b0062434c0198243044a4c740fb93070a5a1da429c85530aaa4c3494e88031e6645220fbc015213600c4869803304860894a238015213600c486980332445042e085924d03ee005484d803121a600cc1218225263a03ac049873126f643643ce9306a1b3149c920410b802a426c01890d30066090c112931d021614e42a98555261a4a74401914904860054799909a821714bc08593150c72160408581f7a62a005484d803121a600cc1218225263a0f04986854503ee03948a49101253a3ccea068a378c0e1d3c0de41f7a63a151400a909b0062434c0198225236d042e0859307002a426c01890d3044a10740fb410b8a5e00c48698225263a005484d810b0ed24c540758a370f3b0ef498687738a8a1dca3b4c639078e1602085c52f00b206b408582190062434c1218225263a005484d85390aa61554986929d100645243b99315078e1ff49da84c10ed11dce01980eb236d1da631c8585060a441403d929104ee09e414d933b029d13e61ee8596843f154c2c0410b8a5e005484d803121a600cc0d580170216458c94e41cf84ee0ba2085c52f0356016498e8547260e00c48698243044a005484d810b0e5e181c0de8235039e4c540fbc38701d60fb451c41cf8c7209aa085c015213600cc04a4031802a426c0858031006e13e4926410b8486089400a909b0ed24a74a06931d0a8e042c97981cf0c72090c112860721fa06f48f58235047609ac8a4821b043e01ec0fb476982164bcc0e786390486089498e8015213644048a480950e5e1ccc89084010c364c341e0942d0e360abc92682fb051a4c7a1c4c79d05f5090e00a909b00c6017c94e91012291042e0af9199039e18e413891a9043649341008015213600d411280f5263e14942268291222e1da408541cfa62a089498e80152136073c121929d2202452402f80e9012e1cc4397937b22420e2430d930d010a436411a80d900064c7c9f59307077a28da121c225263a005484d80630a8e090c8a480e9047606f43b9877727724f0406c8003011d090e98e8547002a426c979822501564544121930d00fe0ef49838039283a201a121d31d0a8e005484d8063044a473c79987cf23d61e7c03d8242a2a34414883c07b24f144160d892f323d60bac15a8be4839f4c5498e8015213640748a8821b043e493401b9107253a155488081cf22924c340749104a20f005484d91510436493401b8201044a018c04a8015213600dc39893c9222e149498f41cf810a073a857c23b01260e768df81bc844b4c7400a909b203a))))) (q (q (q (ReplayFast.packedGroup 6 0x43e488581d5205d50e62ac85fea86f0a440cd41c980e20722a1ac5e30cdd1d563aa81bc8e8b1d140de5433856a02629b6c52726d9212e038884aa6db01149b6480380e2200a8eac54d00e2181c8ea81bca3a701142939116804f009c8e9536da25a4db488b484b8a9a212a1cdc3bb073550be1dd942ea7234e44367542f88061ff2a15c3ad08fd5076028941ca7c314ac35593e0a8430154a07483780b2503a2bec8370af9507e316855527e1507629982270355506604d802ea82f0f3c04f516d8d5245b2a09c62d0a56176210fc62d0a56087aa08c5570c05503e10e923e95cf14bc573540d83aa024aa05c481272550260d6829f08b1501626c8176a7ff14540ee8566a7f7159441490eaa35702148d547878f0e1ec29fcc1d109014d069999340a7e314ac2c053ed8d0211f221ac46708694f8e0a4868905d14f86315857ea7bf1bfc36b53db86020a9a9ebc54f0bfd2216443848911094f5622488ee801700cc00553d380ca0ea29e8c59123810e6e298839aa78b14f42b4439b88060e6a9dec06503be02529ddc1d901292f6e15b8bdaa76f01940758090a27b44f489653b387e644b29d5c34906c94ea626193a386761b5a9cfc4650e3e50522e1c5b70b8614429c7c4bb23514de638286d2a6df1c1498fc4cb263d1ebe1b287998f321eba2c9c6c50b2612ca094c12908b54dae0fd825ea6b317042da8510a697031c0b84211895a12a4240420d84220c2c106532389a2134c5b9438788620e1a98fc3410dad4c7626586d2a6370464154522b865a48aa98ac5630d65098634084db0df10976130831d04b94c362e38410a60f17e496852498d2a49226d7cd5905e636ba979c11b08ad4b461ae86faa53b0dac37252958f1608f2941c55f039549360f587eea49710fc080524982920ba2923c35709b21b9a922c1190545490605a82088c2f107c30b523f8a6606aa91ec4bf0d9d48ee32480f8a46f03349d45235a4264b4c918c533035148be34186f8a45b14cc36d522b83d6083a3f4c4bf0fd1489e38185f92671488e0e19294a3f317142dc8510a3d70d2c37251e585f244ea8e6c3330caa1b328e5c2f906c546fe2f386e6a36f09dc15351b38a624ed28d6d3550d9946a61b191a5a68e1b3a8ccc12108b145e613a879386661e4c366475d8f321d728b1c55b0395454613e914988760402887c1d524b5440e29981aca1e7046415350d983660b12869c07d005d426e2f386178c2e1b9a51ec3570dca4cc40bb48558aba4ec241fc66d1da51e4e3c982968ff319b4372479d87c612ca3c6c8550fae0fe23bcc055034d1d9e095866105d1188629781a889cb02dc06a817721e611e63a4875e886b018c2a6809522f20ea21e2c44b00864dac1c543b98a5e012c0d54389878a20fa16ac79d051a0e22164c0450f3a4db49f540fb81f600ba129c54d037906e621a877881f303e414140b980f60ee2005c00b012900c62a0806309ce50a413a834d0171005601880150372094496841b981c2005205cc77f0f1a090204bc07f2091023e03e8252802b005484d8097253a023c05c81d50592015492640b9811e057c97980152136452402f80b9260e00e423c80930e5e181c04b929d006213948f582b505aa06e498d823529224b42272c151011d11e601880152136452496880e9262a18a404780b9260e00e404b929d00be0254397860702be054497991eb0ff20b54986931b078210c2229c2cb0f06083a164c08f012e4a7400a909b03aa07640ee924d25e6436498d40b98172434c0b4808e8173025c94e9149002a426c05c931b03ba150498f8517282e042a0cbc6210b0102e600a909b01724c348a480e50066025c94e805f220646f205cc52d011e00c42a78057077a4ed422880b909524efc9d88083090102e6047852d00ae0ef49da8453239600c405a84170c4210c2047d199002a426c16492f3012e4a740ec80352292017c3b384e5147a4c54074808f0e621cbc9e48607037a4b4411a847904da080405c8197249911e623c80308173005484d9199006a025c94e82c925e607648a4805f01d2023c39887390402086c86980a3017128f63b384e52332005484d82c925e6025c94e81d9006a452402f8a3d25a202544038731046a1ce49e4826d0402065c887924ca03b1eac1b341978516065a3b3d199002a426c16492f3012e4a740ec80352292017c04a8097253a407498d8767262a4b448cc8a3d002a426c16492f3006a452402f87310e5e1ce49e486072222139c926823504da0804887c21b21a6028c07280b8a03b1d9c98a92d1233228f400a909b05924bcc04b929d03b200d48a4910f0e5e181c13782352039443e00a909b00be025280ec097253a005484d81d92292017c0de81b90a9a0ad498691eb07823cca51ec0310c524b423b3d199002a426c16492f3012e4a740ec80352292017c01880e9011e4f0440787670c164b44311931b0a82159a3b3c2c925e6025c94e8015213607648cc80352292017c074808f0e5e1cc43b3931b0062153c890937b237a4c341da9307146f14b4a3c4767802a426c8cc8035012e4a7416492f303b2452402f80e9011e1d3e9e0880f082b15042b442c9802a426c8cc8097253a452402f82c9263607742a092d1082a1cbc9e08607101e139c11a874f147a159a3a7c517263d1cce29a91ac8593025c94e80152136) (ReplayFast.packedGroup 6 0x201434f855f0e9a098c0668ece900b09eca3646d1848e123c6b994c329b620143684caf8d9e0c4425a934e900b536c341867f06ba20124ffc321062e48a2416c3d529420f5a402c271299e1d36190946c8da30d743608723094e26f436889ff29f21acc2bc82710d6615cc28881fd299d1b4613b82e7038a53e4a7a83392451091e2478d732986536c40283e5105a1c441238513071e3b6c3688271195d091e38885fb0bfa536c1ae86c10bae53cc13d8edb195e091c3a64caf995e4b4a368c5330a561b42a7cc27b0c991b4613886d0a9eb15e4359457d8afa2172416c48f1ae6530ca7a86e9100a1784a6d8ea30d0e20b435954f780aa06aa416c32f0ac6522464a85a50c2a209c416884f0e56527c367945b097a3732368d213256a4ae49668243008a078436854f586ba53842fd85fd29e615e435b49ff86724d724fec9fd13fe1442a79c9bd13721442402c5e129b60cbc2ed842f29c64a4c4028c870b4a09c496354ef8b4a321aa71ce7d292632b2a70c27b0fc1536ea6d94ef29e61c44a7185d10b7e53842b9867f0d6553ce0fa833706ba0cbc36092d10dee136c422935d137a5324a7185bf0ba20c44a6e855f04c60d9c06687ab26663b3aa78c6cf2903520442c54ef8d822114a64832f1d460d9c3d6884f29db3afc7314127866e049c2628171044e0aa21d3c681074d53ae75f934728b553a65da8ebf170d539e13c802ea9cb255c17b88f6a9c70d7436081f5066e1324064934904620a6c0b854e186ba1b044de94dca9bf17ec2fe835d0d82537619b934926ba09ec28854db937a17ec2fe833706ba1b049a4935d04f614440d0931aa9b326f4288548d89820e34a468454a9af08f415d8172a9ab13240b854d3816a05c2a68d41d055552663499498a99f096ca5f825ea99b0ce413b835d0d821a4c3469229a6ba48a419354cb84e60c8416281b104c553261a4834516b1531e0288f34a98b0384a569128a2170384a56910aa9770d1ca5d54c3a95e35caa60c80107a952fe03e917aa97b200415554bb868a335206fc0270a2200b406f54b984f60c9aa5bc37506ee0f3aa5ac0d502ed3b3e5db8ddb1d9e52ce09a8172a963086c11084c502e152be1828ea4a95b341c06a8b94a957055c1eb54a980a60e7aa53c0772795529621792932595528e1c68410a9430e3c2174caf8b4a32ba14cc299064d527e6108bcf097a1694367549d824e05c2a4dc5fd0a2152663468510a92f129c37e549583f213e2a45c34526a9435626b81769dc30d240bb4a0989922822713c33d019208ba504c33d0192057c0b8448f9b263b84771848f292a12d4713832f14121664a454a099dc6123ca4a84a51c4e43545048cb3292e524e19787e90fde216418694818e560d9a504ce270af60cbca49836718661eac3ca86870d66377c33082f7141143567138ee30e1a3b7ca4c8cb30b4a05b4264948121a95266252832f29260d9c3d6884f1d7e525e2648e80a92b0c147705493868e0d1469588451bbd123e2478ee0a9230bc418444eb80a213aaa47c13509ae05d2a46c4ad082148f619b8127019205c275fc5a32479282e090845a891f3b8c713832f091e0c1450585991d7e522e36788590e5630cca2d86871bbd3afe25f84bd1d023afca44c1271409506633e85f29417389c1828c330af6282c50386b30cc21a1c6ef834528b60bdc3d587ad0f2a213c5048cb30fd23a04214833928da4c6c13c88012832055c1ec541982324c6c0b8816500960304a0c4a099416281ca36827306360c8413d82c5036206cc695947f04ca17cc12d4a05871a116a247cee30e1a0c14247833902324c6ca0e81708d0f09dca3645898a221a1c0e282e6891f389c35b85730af230cc24794871c4d123e3588661065e282c5048a05140e0d9c3d5879528da09cc13d82770a22377c35182f7058a11840da848f0b12521497a92ff0fbe3afc28e864f8c9e51caa43c3491775521621b947a845b08b411881f504dd1a1e33e86870a21520e05b820ea8ff0cdca3f5481816e3a02a3fc265034251f60fa822a8be717cc2fb851089cb0d4c272509b86aa426a3b6c6bd0ed94ffe2a093fea71f0cbc9c753bb80c64eea8f3c06b23cd46fe1aa91bea8f713148cc47bb8a761eeaa3cc517278950de2929436a39f01948e7524986b64922a3bc43725e528f626c8a3ca8db0ce487947698a5a1da28d1c06323450ace02282b2876b010c1da41f382fe07ca38ec17f0e391df60bf877c87b70dc41ed478186e21e02a30c4d928c11fe61a887f8a8d70cec36a514b80fa452a121c0450485094e0388252a6f3132c9bc51cd897a473251bc553146d5136299944c90030164400534d87964d321dbc085076d474602c91d0a8d31afc1a086db0b9a16ec259843d0a21519e25c841f09c504960928170a7b709dc09393daa8cb216439590eca8c30d5c37247f989aa1fe2a2fc32d06c1517626c9333265e05d415c86e4a8b70bdc18454598ea21b92869c49f094e4662055c25b04be02ac86954558d021ac2a29c057256e46caa28c5d30db1513e1ae85f90ded0c4633f947e85630d140f5836106220ac411e544d80a2089c0d7440b87fa102c2595449807214649e6544786ba0382a21c0370a364f32273c06309cd50fe28c898128891eee28a87ba8f830f2c3e05125808a149c1c5510ba05e44940ee910aa1f3)) (q (ReplayFast.packedGroup 6 0x5014a30924702ea033474c86610bc204ac1318b31a85a120a411c147075a120a0f4c6c7050a07a471f479ba85a098a3c5d33102e91d9ea30876702e91c760c494e6857709940fa835d0bf2513ca67855f0b0d0ac61a5871c8483491c91b940482e70cbc36382b102e61c34411826d256a0904695834b06ce1eac598945d0d0e3352120c2b10d8e05cc386882304da3f141a390ed0f561eb4999878b0f0a213c19c81190f360c3c58d8bb503d6179c15d82408f370d1c19786bb19661e6c0f59508904705cc197833710460d2c1b387ad109e30346928ebf0f6a33e2606c173065e208c1a583670f5a213c3d59333066e0c3c08c863f29d1208e19b817305620cbc6958edf21da1eb44278ebf1d021ed608c863e8f370cbc6958cb321da524c0f587ad1d021e1419c81191d9d05ce3438172847f1b1411f477b866e068415241e782ce4ccc3c594d7059505cea5d82b1065e0d9c3d5933302e634ac59894ad280905ce0f382b1295a52ec19783670f564ccc0b99405172905ce19783670f564ccc35d8ddf196605cc5dd430f89b252d20f3d4bb05620cbc0f38d2b19aa2cc4187871d909a2164247d45d0f690c3e26c8119048e05dc06783370c7e33e425f81670402182c19786bb0d9e1674a36836704e61eac165932f0e3a491ca3088232875091e19794a083cf0cdca5d82b1065e1b1c87687ab0f5a1ec43ca884f0ef6046431f830f01aa2d645c38b01097e0bdc0d986cf0d9a51b498d82730316091c86c81e70cc24c52187c32f21da1eb44278119066e18fc3d5933329760ac436382852a1a1b3c366946d263609cc190848f048e376c2cc90ed0f621d243d5932f29760cbc35d87f9061e198472b87fd0d621acc31b861f0ade08bc0e580b51f62303407780ed0f360fac92a4e578af61aca187ca3d061d091e31f870b048e463c95a821b296205c486492e3098a113c1f98e6c891f123c72b4ddba80a2d62187c30f160130a6039809e85770cbc06a8b1b29d216946ed922a82e7059c0b981eb05764a52158c687056118fe06494d485630ac407094ad1b8a09bc60b82f7223d0ac668382b104ee492461490ec8563341c31f8ea50e06371435894ad0d0230a415853578f5a0d9a31fc63f02320cdc2fa85f11d4a34749ab831b054d4d5e38183370d824d74a7094d8a48315d435b4d1d83420aa231fc63f295a09dc924869f065e49045988d1d09ae530a920c69f065e0d9c614cc290f551b7638193388c7f52b431f86dd1b893b3e15184c9031649040b846dda9760cbc36e8366900b4d5c3af46dd900a52ec3d593330dba2cc40bb84cd29991b763d593331d4a1c0c37a8b9509b61b72402c8051d4a341c34082b1865e1aec5ca81670dba1d7c3b0878f056232526edc0b529a930a699986dd17292016a5d87ab26663a943408805166252cc68e48059d4a1a043d58661297630a236ed0d51d310aee15d82ca8c7f201436382850dba07a46ed87030dee1bd418d849f066e04640b882a30192089c10d842b0c7d376ea56832f100a376ca5d83669bb752ec3d5933328da0c6c37e84db1d9d2016a5688049ba70d846d6d33502e920166ed86810cc21b1c14286dd03d252ec19794db297630a43d58dad065e20141b04c29a66630a41878b5921aa374a187c7950f1606cc17b830ea9b733545988d1d29b604d4a79836098532c0486a8c289bb7376c693550b886e4e2a6edd4bb065e0d9c33082472a16376aa86c4b5092612fc0b8817701922e1aa85c7ab0f2a51b413990d9185d542613982caaa0f0d4c0bb534984f24d22a82d29923d20ad4977534b82464d2aa81c7030d6954060a38164a1ab03541a990d4861f4364187823ca9ff01e40b254fd885203da7d8d2af1f62494c11b82caa9f708c43188228a52b0d1c87681eb252a1eaa9bbd3770b61044e0898123005d07a60f48ea4a9e74cd40b954c382ee5286999901ca93f0aa4766c80108b5344e19c9290995f4cd40bb41e983d2123ca61874d8e061bae2bd86b683d307a4752469f868e0d2459842479bb60bdc61741e9848e530c6b9848f03d253cca5086810cfe1a0c76686eb04da0cbca5d83670f5a213c75f878503963034a44949f0d3e169436784b5097a344c19c811902e202d4915469f988e1a7c63546eba9421bb4375826f29421a0c19794bb06ce1eb442786810cfe3b3475f81cb181a1a0c19b832f29760d9c3d6884f0d824d743a686c10b3217442df8cae9d9b0cbca5d83670f564ccc76654a1865e5284a66d4cd0df953ce19794a10df6533618d946c9d9b34945da8dd91d9a0354a5954a1899a52b499b8b9483d3123c6b994c3048e528437886e90bc20cbc0f4826d299a52ec1b387b10e523a8c35985630c2a458c2d28c4718d61a7c5e741e98de21ba42f0832f0d8207a4a6694bb06ce1eb43d8884f0e523afc35985630c2a09bc8b18599181a1d363a68e26981b36dc67c869f1819536e5eb82f719a9533613b82e905ce1b462ad81cd8102073211fc1f9064d07a619b85e11a4a0d1c87687ab0f1607a413791630da107a613b82e7036208fc0f48326a94309bc3588683256a3714402c2f7182d1b466928dd9185a1a7e0d982f724a5091ea618d73091e091c3688711100a13dc1ae86f725a2136c27d86870d3d3b6e19c82a4900b1c4496884db137a0d7437b832f299a53241b387ab2666) (q (ReplayFast.packedGroup 6 0xb2c05280e5017a44d40ea824b24010a5e14b8ea706960cac1b387ad109e1eac999833d239a3afca748e6d09b205d4942811b098a049409581c302e202fc8a8899e852f0d2c19583670f5a213c19e863f0236445c75341a584de0a5c1998c730ece2dac1a5836705f21eb40d2884f14123afc61694e896d72daca6b8ce298e734947114125898a0cf40628124985b535c67c4767aa3e2f5a187c355061d08160b98d7318e609c40b98205068255cc9098c17031a3252144c3590ecd0816195834b06ce1eb442782710d7a05cc6168c951f8a1b2c618818d242648d4aac8779040a4b648c082890efd1b2e4278fc50b4a48d43658291041646041018169217d30b61388173185a32b476e818d29c647349098ebd1c4b48c42ef91d10ef25512639c1731a9605cc5f982711c4631cc0c692350b32169498e8e24aae748c436a54ed885e002273ed4ed1d4d377e19e80c90c7e08a4081818b052532c673e8ddf1961445e8e68e8e9b1b0cac1968c589a4b0d2c0b98d8d1a4a2ed419595729dc70cac1b3473d865e1b3a14bcee31a5102f601e833d04020f9431f80bd02061cf414b876b0a4a445aac4c67b087a11f2ac3c67b0d0a47e2323c55d0c8d5616120884cab0707ac198877eab03172c71354ef82ba05c2105c7850efe0a1c1055451892e1b3a73fce7d1cfe32c42d38edc9cfb39f42d194ee9cfb39f46564799867e5142162c275068a54fc3cc82c4a6830bcc9a0557fa66a54faabec33f064d55d63d184ad2ae91ebe17987aeaaeb130420c9575082d55ee29985d4aaf300ac01280daaaef1a049f25575871a10c2a9ac64b087e0a0a14ac27505293b465dc875d1da14c4e1a59534888311043264ddda0e642fc07592ca8ea74a648f4931326321d4c8cb4241a6664cbc1204dcd9bba47346e65573a9420c3a9a8c27505e64d42ab8c65128e555be26186d6aadb3aa468385e71d4555ae13e82e8aaab55543d55567a6664cbca029247019a559aab4c1731ae555962639564a50b0d2c26c933706ce03343d59333265e05d4a309247025619842f09284aacf178413155658b9a1b4aa41c35b2905558e26386d6aac3154c288555f862a0ba2423d3350eb90d461a8866d108e1fe2aaec0512ab714bc0d65559a17e177c90955578d061ac2aaad33328091d9e999932f0ece0c84120548f8d1205249d291ab09051ede9ca84ad21e11ebe3d787b684830d5c120475d869e523a01dc05900750b1e09a84d7058e1d740ba535186c24d4414a4da3a56a34f6aaa8d3d05f2368aaaac2f505ee352a32fd4d71b19196e1bd837508a9013e028804f054513a632f84e90cb5554e861907901ca44baa91d0bb2a46447aa4dc5fb2935554693c807f00e60f4a854d0b5056a42a2aa7c169054d008601080170195553626c835702e9552e19d90daaa930d5ca2e5547808e4d82a02c357280955162608419095a1172aa1c08104c5418e0ed90629cfb16b473e554183f60304962553f868a0d828a0d1412a7b14bc154553ba91e3a62a9cc5e1019a0972a9bc437272b0e349ca41a58e1a4ad2091c123034a0aa2a9ad33f0dcd54ce0c3818504b501f612f825b00fa49e2a98c5330bad0b7636282dcaa1b4f7c0408258857f0d4426c9461057e05d2a5cc6c32971539e027805105514f7e12f82590ab645ea95fc33b27bd42f626092bea05f543481780e501d242f29a5c4c906724d2a917c36b13430cb41b3499f933e26840174ee3a9ce3b8a3b3c4d906ae4ccc997876688f30d6c91740ed88f203b2a97c4c70b8e1b6a249c4930d9d54b61a58366841307ac104552b8d060ba2249c4930dcd54a607390c8a987157434d4ee39dc6530c5dc552783c2496aa73c35306aa2eea82dd0552082078482d45b78be216da905c4af094a115a887c54f29cd142e285920b221e41b2285c50b03ba078c8f6552580e601dc12c5223828a488aa91c0e520c95486839926303aa484a285d04303ae414a282c5050a1617faa8fc35526622c02a8ec55b0c014abe929823b255d05ce0b98e08aa3702fc059551981c202caa8bc43d0cf653e2a8ac1570905544e0a982a68f6b0cdc3da551187aa10aa850d23720e540be81790a101d6448aa87cefd1f6607947dd550da05e40b4073906aaa133ecc7cd81d91df953cea5680e1223d539e2a886fca47b131491e54e19fba405c0f08f98a9b73f7480b81e51e213b3e76790c8a28315fc8a085510ded53662a8869a8f17135c1ab87f9026a1e2aa6bc3532661535614d8326a40349cc83181df2401533613b868305cd530e9988edca977458c94186f6a96b097c12c855b296701dc8bd53318bce0c3c9989246a9631124971547f89aa46fa2e2c5c528fd5276262949ca4574a0c7c693cb0102120a3bdc2770ef62114361922aa38b471432e54af865e1b32a41c6950df905cea57817302320cec26581712636507436d543b8cc228f29abc1eb29054c563309460a52b1724382946aa46f42fc0729128a45709dc42283590d8a16222dbc5b709f1436640082a89f6304841544edf8aae1a8a767c0e521053a0637f931e9bbf169c73f417382e63a9a6edd22b065a1e149ab4d2b80f601cc0b24cd5895a11fa606d2931d45126e0f3849b02ed1b662aa92cc83d3171c36c4173a95e1a1c0b981e906960cbc1b387ab26664cbc6e287f928da0c6c1908b9509b2) (ReplayFast.packedGroup 6 0x37ac19786bb0cc250446038db1131a262c5bf82f902ce0d2426b830925c64bfc97a92210f561eb42d1818f050e4ccc121877f02ea05dc3dc80a902664e9aa08c34b2962116ca0854b18696046ca08d29d1c9244f625e8655179d395697192f52442168c2d28045227936c66d886890d0639526d8cdab0d0236c294ec34b09aa4a7490d4d578d5214bc98d8d56a70752c497f4e5980924d826abc5750af2355c35286a90af215d4295852d263a39646008df105f24e0c725865525fd4c86268941123d539662ba85791cb141d683a844920fd1d4626984e30ea25182629c3f3040e314a55ccab9084238da984d30926414da69b4848ca7bb13449ee552d884a2aca98cc00926320a34977551f876e1a24a16449188921242984c4492611541eaaa8308a9e709dc17f9290a34b0cbc2d291a5134153a61ae86f689f316ec27c54e38b9a1b6aa66c72b0611531618094cca5e71314979544383c6510a9dec03727792dae19f8b6aa86f0ce49ed4441808250da140c281088100c60ee8030a8d3132ca3440abaa6602aa0b7c36d02dd4e4625d93908cb712245c14129a8ca1fa207dc65b0252115407d845aa97714b41de93b4933312e425b8998a78705249e14ecd82423b347d8525985621fa292ac6a30d6526164c2848912fd3f6e0cf8fda9f630c147d84f8b821e3e2a835d06b03aa4962833d06724aa076495254ad89a2134c2678bb294df29bc50c54a9999633ac3c58ce0a94b0354a834edd9dba138aa4ec5610a21348668c84891a412ec65d88489174d521e62f878b18e141162079044a9032fec2448bfc9d9f3b3c1cc547789a2439aa2cc4ad09461162a08cbf310c54f76a2c84e2a73313448f5534780c6207a99fc4d10696439a91bc183246d0a6628582991f763bf496cc1dd1f354b1e1a5876ca50b0c8413b94cea4d70ce4a4e405b833e016a92dc5c92a95089e113931aa46f061c1155235897212dc6fd5231897612dc4f5521b865e54b2908c5330bb93e2e21f8f8aa3ef12e425b8ac2a33f20b4184515189961b6a89dc4211c711ebe3d78a16a21714bc15250f98a5a4ed285dc4bb096e385a854c34b179d3b3e02c8ece9db32e942448bae9d933b642448ec8a0f70cec36d471d898e1042089c3390e3a0a9c152818302253e2e13c8f8aa0db0d241b34a6f94c61d74537505b897612e4565504b9002115206dc019002e036a70fcda70eba387a1cbc531072d411629894a8905b2dbc4168b049fb7047402d4fd980f23f16025809e9dbb4e640ba4caf869232ba14ec04b18510a6614e829890231b0413b88109da33b447e28edd03ae078c82d4fc59da207940ed905a9dbb41140ee91ee9da33b4476e81d303be416a76ed26b03aa41ea768d21b23ee07648254ecf866e014c02b93dc9cfb0c8418b82aa9c473874929925b03ca414a70ece1d20da076c8324e1d83ba07649554387870e38726d1c533055134f685490ba99db12ec25c8b8c92370cb4197891a98e71d745474c31897612e47004bf38f52138a5f1d34706112f3e1979481295d2eae42787e893ff134c1a4896d89c64e640bb482d85ee2d723d7c7e9145d1b661a390ed13422c82365c42119d919e625d84b9096e39ca1c3c4891c290ca6196832f14bd0b6e26186d283530d2ca4340bd9f1a120a052c173017a02941ae826f2989029605281a91d460ca40528c1705b6368a052cc1705b634f40d480bd04de4c7c05282611d4902960528a091b8a38246b9832b061253243d587ad2666213ca9d94e91da102966e28fdb1c1235cc195830929921eac3d693330f22213ca9d8ed1014a53a2194ca0929490b6e75283032aae02f20d4c67906820ca47518271017a1b2c3d7882d060e09841a0827106521b2c41682db02d6058c36c8801035248c431081a7070e13dc1ea801727251b66138952120e6484c91b81e30db252fa416cd3d04e24ad23d7cea506063a9405e82711d4619e419483411c461b2e5f98b0117c62f3c61883490d760d9c36587ac8ecf05140e182ea8cf309c473e8c171a7a1d9c1388e7d017a31cc360935d1d46098476789ff0cf21be424f8271182e34f40af815902e2177c70494c91b8a55a419583610f564ccc64a953b031a2eac908919e8cf302f4138866112da19e435487af05b6526c264882c93ff3b3c05e826104e239f463986c10dee4b44330867f0cf21aa424f87af299e27fc416c271182e057c0b181710bbe349471f942d10593b3e1388e7d1b46305a639cc171a7a0384a5694bb29e6058c87c862118e539f67528c1704e20c0c05e8e238d06388c7048d73192a39b617c899e9c47188435749f38a561aba4b6c4cb0dad2466262947681bf55e406f47af918a24644b6895713e6250c1a4813506621eba6efc32b266d2f9e69e8be717c60bcc5f94cb1898a115a16dc5db196210bc60692c681fb0b6c07e4dcd9d9e44d2692c1630a15338e00c801701b932b60d6802309f60a0a639d4bb221530b611f941096d7173c36a499f831a480a3b3c307256903f607e86498c920a0a163c275069e0b1a31fc4c308a90a5e99f87f8840b0cbc17991cd268e44ea05ec0bd1d51069619e863e817b05cc6b9931f040a1af40d28ea31c120d2c19583670f561eb43c8884f052e39f4052c32b03ea0cf4064863f1412040c0ae811b1b9a09d41798ddf05263f6486490830316)))) (q (q (ReplayFast.packedGroup 6 0x18ca258fb49abb20a420a41ffa78207fa04bc6c5064a0c7c3608559012e09643044d5b8d4e405a6abc709202d353e6d78df29a671a94788498d8c6a3c42415c6c50d860ddcab0480387ca1cd6028821b251118ce319882a8e2b146428a8ff31fd618c4415437d806600d478a41bd9f4e4d1c00a407b8e7e14d41ba86c5096212ac25281830c8e156403d90230c1a005203dc73f0ab201ec80c8fa90a2a018c284407b8a6a0df43068611131a4014a2b87350eee3c9c9e080332775002e03186c11012203c30393c1037a08d438a8fd310063cf403d928f00163c72282c6c10a0931460198515276526367d18f9f1f4250bc7d3498b8c4e3eba415c6c50d7e20aa46dc6c50d8250e242ac6c50d7e182c3068f0910570874a98476b8d8a1b043b547c982ae3dd23e0cfa300e23fd23b5c5590c111da63088fb70eab15647df473f8d8a1b0c0c183750a6a144239dc51d08920fac1c247398a7e15047d047318a32145c7f746e380ee3f1232cc41f0b464e422d9c5b315e616b456345b38b4e169456544f18892148c32e445188ca152433a43dd853603e21d1c28f0af90e6e14f85de85fb15043aa42ad8bce1db20fbc42501aa07da129c34909a6439a122c3350b4a4e420fbc4d3097625b2020c0f50082041c3a582450c0e1dac17e819a82771d9423384ef091a197441887de821748040ec81d320a102e62268bde8143237c47082f311b502460e9926280071aa435280032106094c35286a90172000c84187c125da04cc97f83cb09e20dd42a88581014201dc04840a18eca15342a2927325f60614a59941910550246939854d0ec9000e05c86a50d52154405091e100c2000c864803302760244075810a82771a9435480a123c207dc976846700c24fd2001c6a50d5202848f081f725da119c03080b9055a0f7489a83a30f921f2c3e793b927421cdc0488003000a036409d839b046a0abc941927287bb0ab435286a9017202848f081f725da119c030839b24e6440495a439b87121f3c39b849124420a1c95a42ad8d4a1aa405c90ff25de02848f081f725da119c97f80e9256a44d4880927307121f2c9d793e902d2463a0fbc6a50d5202e42a883bd073607dc87f92ef01d20ab489a41f7811243246e680eb03ee4bba1cdc6a50d5202e404480a123c20ef4a0090fd07ca0184099855107ba4bbc39a839b03ee432497a91350066028c04887310e7202ec103922115ce4ad21eec6a50aa21aa409980b901420ef4044940121fa10742d993b51fba0f741ff8659256d0f7605c8133077a1a943548089014250049da855121fa16cc22884c11fba0f74205865988ea4ec21eec1330aa2105c42a93bf07ba19ec01345b3811250049da84c126764ec2278c443089a4ed402b918e814302e435486a501424bb41de881c81431a94354939d24e602e435486a50aa2028439782e1a24246f2050c0a10f9e46f2085d2ef0ed24ad2050c0650e7e028489a92b50ed24bbc074810b21920b84248c03728190a1e10d8800821703a4019810b014607549108801106e080497a83ef0175028603d873f050e075495a92210ed2200441b92ef0402086c97a90c907de03ac01980bb01420372143c065284605448c740b98d521a9405c92b484d7119c24640b98d4a1aa497192ff050e420ca2287c30e6e00e405c92ef04d647840308095012203a407591352192440493981d505c34884159c21b298d09ae35286a901724b8c97f8287210651143dc912104d61cec1e8426b903a4bb49ce91bd24e502e609985510c72160435286a925c64bfc1439083288a1efc9d7938302660f04976848d2106019431c94450f861cdc3df88350f72448430385231fba1544230846723c24e74939854d04d648841598055035a06ac14282a10536084c32e83270c860b84351835d0de64bec05c861b22690ace31c90830072024421781a5298e06ac6e68019220909ae0ea82b3037a080411a826a850f1a94354938325c64bfc0998551256a0a1c72892ee850f0a1c24685230fbe4dec1c293eb07d60fb402292f52192507491043898a9a471a143c46107124bb4233825382ae4782121c23504a50676022819c836b4ac422492a4826714ac2bc86a5026606d498e8df4836b04cc6ab852d0a5615e43528243180a0b6c5b5956517f62f240da8bf684871a9435485790a5e14ac2968d570266090c17c92210d4a1aa428985790a5e15d4295852d1aae04cc121828705f2063c29686a90d4a4bfc24892e2850f0be497f92e325ea48849c18045031a0e2c3de87bf102a20d432c84f10b660f9420f84332631090e98d8d5b05b62dacab28d5318a2353c0dac5a7261104ce6ab852d0a5614bc2bc85130d521a9498d8deb026606d45ee8e5505ee34ca0dac1330d4a1aa42bc852f0a5614b46ab8deb065e144c330828705f206d497192ff25ea48841a5836d0ca2168c2cd817b2396090c3d587b9265e4cf42f286e2850f2f9417992e325ea48842d185a526d906d60998d570d4a154435485790a5e14ac2968deb0a260be495a92e325fe4bd4910836d0ca2168c2cd817b04861ee4890933d131649cc0da828708c236c24c5d4bf285a4a0c89a92ed049a186c97d428783aa1534841838925d904ce34186890d5215e4297931b1bd619840998d5d253a3552099c5790d061a2415786a50d5214bc295852d1aae) (q (ReplayFast.packedGroup 6 0x4eec6ad8fce827714fc002813b1e0207747cf8fb5285e18cc7f68feb0f7620248909425027a3fc49ce8f708277001429f813b0b3218cc9d386bf0d823f04a1f860b0e1a3f1a09dc4af094a115407d800507420f5429f848b0a120dbc09d8fc11f7a1afc2248e4d12fa393c77e8519287e51147e3859b0f721a9c99e86451f8504ee29f80050276406c78494450f7244848e7413b895e129422a80fb000a0e841ea853f091614242d8877102763c323b8c4b1094a1afc2248e4f0ee216942d18c7f27d238d23b8c449287e1dc22d8c4af094a115407d83a107aa50bc2d88f0b1e1a21542248771a3c2392a2d8c4af094a11542d890210f76202c404937b2242314430d8f2b22963d2a2d8c53f287e1124305860d1c9a4f5481286a727611426a878eff0c6607744f48f9d1faa50fc305860d27aa3f4a245c53f01f600140f281db1df63c0417883a107aa129425784551e1a11243b28e4d1dee4e7435943c588ca4d9c9cf400581f600147f490130f92148c23383c502ba3d8209fc52302c23d841da87bf275e056c7ba84670ee1001629f8731000a3fbc245813d1ef6056c002853f0e623fbc245813d1ef63f540ed8fab1f824e7431982ed203604fc810448b8f8e1f349bd880f076a3d940b08fd503b63eac7e0863305da406c3dd9020800b12bc2528455074212ac002848b0a1204ac233847f11f216c4353853f027a1f1c9bd8161215d23e629f813d0f9a203c25783a1095604ac23f86c3063e1b0419182e50d46155c47c81db1fa63ecc3dd86331fa123e67cf84490ec9142624580050e6214240ab8f6b03b63dba284c53f0d8a1b0476b815b11f205847a890b126f6202c2b287bb0c164d947bc448b800a1cc42458d8908923fc47b8815b0a113626002848b01f6362475b87dd1daf056c7b847dd88ca12343ef87dd26f644849f5800128293ade0ad8f7c9b1312ac1d084af08fa129422a86b31e263adc0ed84651f59122e25583a1095e11f4398853f094a115407d8467027a1f2c3e687e7101e1594305848b08923adca0086ac89173fc47cf864505861142002c7310a7e12bc2528455000a122c09e87cb0fce1d94224844d1fe23d6c3228451055e0ae4a598fc909ee2f52245c4af094a115439880050916056c7be8f71089226362329389273d16c635f8ed71d6e1954224844d1b120a7c7ad448b89560e8425784a508aa1cc4002847d01f61acc4c6863305da16c49dc87cd101e1eec2454f1389560e84257847d1fae4e447e4498d931a3f0a2d8c0fb0d6612ac1d084af08fa129422a863305da4ee409f848ba0464e447f6413f8e62012c18c83230f76183430d858b10161c5c09f8153054e06b40d384f70402086c11985b11e260fcc79f413f863e0c8c1748f310496529a002c53f0abe4e74002813d1eda0bb41198f790c363cc2002c55f29660abc25783a109564e7423f86610a7e107435f86c10f8e1f2c3e6937b27424ebc4078565091601bca1c92e308924fac002813ea87314fc306876508923fb475cc2ed1f69122e9ce88f91eda18341768f78827f119c75d848b1d7204fc25d875091f33db43198f768c9f23e43278c22a85f18a49ea5423a2421b1436188e70a22157c8de8f9e8d371b0c360855f05a61a6aa0cc7c726f642baa08cc0517f619545ee540d8cca51caa00c6bf0d821c329fac2e703b24462284cf9f1f9201c42844be99f4a198418f83231f9e0b9c0ec82b717d14fa610d8418a3433d1c7f5806b0a3246829eac6c50d820934a8e53a7a74e3c22857d0291fe621747b34bd580aa42ba4f4cfd103ca3c2238dd00f0c663eea09dc1dd1f5503ee38d8bd5027603ec4c6c4af094a115425583a10cc211f47da93911f8103ee25583a1095e198423e852f0d8a1b0c25281830ae61444013802d003e556c07d8fb508ca27742248fc082772f5438d898d0a5e1b1436184a5030627a42b98511004e00b400f955b01f63ed414280891f861aa409d939d1f8254249ea413b9f823db42918449027527a65ea8fb5095e1294297845517aa1b1436181831f8615442888fc1089227a29dcc4af094a115425583a108fa406c7f5939100294ec67f69023007250943e3937b27d640825ead36d17a934ce7f9944520512f5631c842e8e3726349dc93b10a5e065c0448325063e1b0469985850e36096c5ea95090d563f1a5eacc071802179c5ea53b98a5e065c7df93b18c724db421953a78c663bf24c6c98d079a10c431c8d338c6a3f1a4c6c52f074212ac25284af1e0226347868d330afe154422a847d1e1e4e4622484651d6d34ce9c88d331e1d4e467868f010a5e0e8436286c30956129425781830cc2115423e844908ca39244ee93838ae614420cbc54f032d4db698c84b1094a18cc1598418a63312c42528413283a1042984d2fb0ff94bfe8e38fbaa5f712c42528837050e105a97ac58b0c1a16c2976d005106e3ee2971cfeb0c663ed295bc2b717d5480678488371df9478631d8f10a38f060c297882a812f1b143608559012e463e31485fea20b189480050ff80c217aa87ecfc10ada0e961d2880aa1931b14360860b0c1a17fc7df50518c8a0e8a7e2c03902713cf62998fbc9cab1b143618377293939462ff86251e2137d63088fbe85c71b0c360855f05c61a8a6d8c6c30d82530a3b4c73f0ed2145c7e047699f721da42b34daf8a82) (ReplayFast.packedGroup 6 0x76c78281631f9904ee002806b263214bc17d852f00d609ac00283a10d8a1b0c0c19005027614442a8855520161f041198f23298e109e10d8fb88467147c1c087b92242505209dc06b000a4014135852f263204ec2758f2307e6265209dc5b100d71b14360823300d6153c2ff86230c3e3f1a035c23304d6122c1f583ed027601aca0e861d1e5d01ae035826b09160fac7de406b846609ac24583eb07da04ec09c800526321b14360821d0c4e0dfc8078f271f4e086c39a81db0bbe3d1c7e8829f283201aa09dc00526321b042a2900f1e4e04ec42d84ea827704ec213450584a21812213c6c5064a0c7c36085ff0c0a156c12c4401a7e601aa09dc08f1e363e6c0288139000a0e840ee813b1df90dfe126855b0c1108ce002931904660dfc80c821d1f7d0dfe13583eb06fe0e8400293190802182c36286c3030614bc213437f84660014135931906fe40447df852f0a8a40641f5851f09d63ca401f83810f721ef43e19121270e1cdc28293b71e15141629784eb1e5212c425584a5095e0ee410085051e92039c05180ba8a0b012caad852f06320c8c8808fa90a9a01c4a0a813d20463de48b6951286ff09ac11980052632151480c83eb0742158c30983cf1c6d08ce002826b26320dfc11985050a8a403c3088e65000a4c6413582330a0a15141f68f270b373ef410d82708a8b1b1435f957a8467001498c826b06fe08cc135941d000a4c6410e848b0a130fb478d448b800a4c641d084008467182c002931904d60dfc2a2863d046613dc275848b201e3c9c28c93fa891709ac00293190742122a119c26b000a4c641d0823309170fac200c3cf1c6508ce135800526320e8480784011e4e0fb48758e330f720f4c890806b237a3d1c1198fa68803001498c80510436182c2a2928923410dfe36286c3030614bc2458511132a0fac1f6840106fe407c31b8fbc88031b1435f85d50801122e29786c50d7e155424585d50a0a3e9c8de87c71f7a4dec2758f27007e0fb48968523203514161f5860f1cc9122e29786c50d86060c305842707d60fb4200837fa83a1422135c00526321b1435f826b1fd214bc1bf8feb0baa18ac7f9437f84d63fa40028fe70d8a1b041bf860b0c1e4f5c7f6437f84d63fa429780051fce4c6436286c303060dfc213ce651c6626542b8851084d700147f393190a7e09ac79f806b0f9a203c7da821d235e3faa1fdc3ef01ce109a10ec6c50d7e14cc10e85dc84d73ed429f8563027200141d086c104d63c041e9806503ba48947cf87cd011e092c4078fed19de391c2f387150ac909ae025813b80e6505a09cc13902763d6c13581691e3d01ae035922484d704e409d8f5b00aa00147f393191f6a503c7f583ef181104ee002813926321b1435f813b1fd614cc2ee821d1f6904ee081800502723f9c98c86c50d861afc36081830b3204ec7f4853f0a2a184c2b3880907f6239c6028bf7180216b41f78bc91e3e086c31e848b284647047f8826b1f3d122e25286bf095e068422e94111fdd0fee09d83fa84d74484303836f02fa47d41c486670cda4cf461d859d182504ee5fc852f000a04e47f386c50d86060c09d826b0c1e3fb42a785050a210dfe1f78f1f09d63ed209dc6c50d8604ea135c13b11fa4e0c61a413b8af615c448185108273001498c86c50d86060c24581390a5e04ec1f5826b17ed04ee09c852f091604ec00293190306040c36286c3094a1afc257845d20120dfc227826b184e23bc2d185110ae2308a09cc48b0276010c08180052632129435f84af08ba1cc429f81392012113c6138c0b0b4648e209cc1391052166a398d00320260fac2278c0a8b6300147dc448b8276040c90580050742122c2b183cf08962fea245c13b0206482c0029319074216c41d2844f17f623bc1e7848b0d8a1b0c35f8183283a14cc79285110ae217522d8c10306321294a69413b894a12bc22a813a8b3714fc3099218874b406ca0e8f2a85f71b1435f82fb0ba909ae475826a86ff11245fd413b8276001498c837f200a40241d086bf08922fec6138c0b184a0f3c2d1857b18450e0601f93b286ff402429186c50d7e507429985d51e46182c01f82fb200614fc1d2856685f718ac806413b82760bec1f583ed07020dfa284c62b1e5d122e297840188023c9a1c0c0550a5e0e04a0e840189d63ef21c0cf27281e3c6a1bfc3ed07d60fec5fd837f070205742008f2528923bc2200d41d201e4f3478443fb800a0e841e742fb800a4c644758bf707421b143618183079e14bc135c5110ae6304209dc00526323d7c09f920b0276302a09fc3eb07da3d8ca0e8f14827711247b240fb8af652da002c13f0a7e001407d83a10d86129435f86c1095e060c22a873104d63fbc2b48809101a4484200813d1ee204ec2268f5b02a60f547809411284a4f4c142829f1fe211847e4942305f613dc428413b9fde12bc252845506320c8c5fd83d502a63d6c0ad813b1f9109ae09f8005289214fc135844908963c347b2815321ea3dec4049121027909ae09f80050a7e0fec8ce413f800a03ec1d084ab094a12bc7f48455202611245fd83d5027e09ac0a9847f1eea119c60f426b9f9e404c18c83231ec204ee153828f17bd001607d813b1fd20014783803907420f5425284af08aa404c22494451c9a1ee43df87c322424ebc39b942504d640547ba939d1f4a))) (q (ReplayFast.packedGroup 6 0x9ac17d82d30c160014a00900085a7001425284af05a60bec7fd8fcb07363ff422a8449220a308a1cdc1db07350bee36286c105f50b4e36286c105a60bee0dc8f0b0ab23942169c1390a2a001478182fb26f6202c2b2853d0e721f147ff426b853e001c00282d304d63fea1cdcfb7285e3e82135c039000a3edca178fa10e720774002826b1ff90b4e14f8007027214541cd83c320420b4c305940120490b4e1698fa90a8250fa169d42d05a6408c29e943e87e307741f843c38d8a1b042ac86090bfe122c11a860b07864b647cd83f180c60bf21cdc29f000e0e6c2458fd303ca1afc36083f10c161c34812448b8d8a1b042ac918e87e3408490294448737001c09c839b0a72158c044950f0072432487e439b8ac60224a87813907364dec40593f6873751147e0429f800e04e4306853b09160a7c7da8efd287e3f0214fc007053e122c29d81390c1a0e6c1f8937b0ada04e428a8fd503ca159c40793c11fde14541c08039222a0f940f285eb00be3cac39a8f4a8adb001c09c829f0c1a14ec245839b07e24dec2c5856d288a3f222b6c5150ac61afc0f2856d186e30e431d86b68adb12bc252845526f634cc31d88fb0c9d0e6e09c8515242a3c0409c8515094a12bc9bd883107023bc410d85df050a3c3422484e908aa0e142d68f110c76327a14fc29f091614ec09c860d0a2a15b4405880926f6181c2be83c30b5e3c04786838110ba3bc41cd8ef48b5f4dec09c85150b5e468c7cf8fab0702217478c8f550737086c1cd45af827217849bd85dd0a7614542d8863302fa077403184e728520abc2d746339f3e3ce41c0807f251e3c622eec515064a0c7c11a826309ce3e7c1c080391e32200c88a45b18a2a3eac2d8823509cd16c67f78f4b070201fc9478f2a8b5f08d49bd853b0c1a162c2d78db10d4e34ca2d7d37b0a2a158c2d7864528e6240447d863b0d5916be7f88f4d070201fc9478f2c8afb3bf41e18f9b03ba36ba2b6c1390a2a1592277d3ff1f350a7e245853b0272183428a80051fc23edc78184ef13020e04790821b0bbe3ff414f885d1eb913be29d860d0a2a0c641918fcb03ca4864405937b07023c8410d954f0bbd122e09c860d0a2a001425284af03723f847db87bb10164dec41883811e42086c2ef904b1ffa0a1422484e9070a16b464f863b2001109e9bd83f190161eea1f4c04b0bc20c9418f86e318523e847a08263047633ba1e1c4ab095e1584a168085279e0b4ca0542fb800a3f847fe885d02c23d7209cc00502723fe43198fb684674f5c7fd4139a38e1c6c1bb86c50d861b040c181390ab214442ff85330c4a407a04bd3e7012d04e609c86331fd6406429d81b91e1200e41198feb203609ae9f5882921e908ce31981b91e1200e44f481dd1f4e1584a16800f055e0b4c7bb901b002a11a40844139830604e41198f3d1ca908ce7cd81dd274e06e61e18fd882733ed409c85191f7e14ec2b4413990164dec7de941d1e3600fc88a83e50a8a18bc7e34007a632001c2139004800f04e47f380051fea471c8018519000e401c17d87ba800f06e47e680051fea471c80181391fce146436286c10ab213bc003860b0c023ee410d824d1e463e8c6ae8380800f04e40c186c30d8a00147fa83770ab214440d091c7200606e47e684ef20123f9c2b6880b101e4dec9e0885d1ebe001c2a0853d1f46402c9ce8f7321fe05747824007a0123f9c9bd90030a320db425286bf095e11549f58449000e0e146138bdf0b3a55c20dcc0051fea471c8019009027208047f38eeb0d7208cc7d1942d010a0abc169900b0372401c4208fb8837314f4322851906da162c30687bb0ce2202c40486e10dbe1c5c9bd947324f64bd42d7817f000e060433a83e907e21b240dc838a846700147fa900902723f9c11991c72006146413582fb90164dec1c082fa84d710540ee81611e0908ce11991c72006150428c86c11ebe21749bd880b0aca1eec305885b200d08ce8e390030a8205f428c836d06ee1b1425886c3095612940c1864717aa14448058f5f0ab2191442e932b200d04e60028ff5238e400c98c82331e46122c80290091fce14641c0937b101609ac7e687bb200e04e4277c1e503b63ee478282ed1f45122e36286bf242109ae7f383f304d63f9c25286bf095e11542248e7284d73f9c28c838126f6202c3dd900707e61294257900d04d61a9c80584550a7a11242b285a5190909ae64585a51f72189c7414233800a3fd48e390031fce4c64a0e85df200a0a14804848b053e3d7c227885d0afa01ac3df8645106a402c80684e90d4e168c2d28c8a827340247f384a50d7e12bc22a844918162f342d68c2680d7146442e857d26f613bc90a4005800a4c64135806b2012109c11981391e4601442ef81ab09160a7c7af885d0f7244847dc86c10e6a3d0c30d900710b6189c806448b8bbe04ee18c832321e504e60029319027209ac035813b2006109c11990050a3214fc36286c107024dec405848b0ef20a7c7e681db1f463ee43dd837f200d122e28c838126f6202c1f99009094a1afc2578f5f08ba113c6428e730b4a1592213c21d1f7108ce100826b000a01ac09d90030a32401411990070b1618342138f2307e64ddc1c0442780d60014213423380d6001411982fb884e3c8a119c06b000a04ec80181390d8a0c9418c86c1016a08bc1bf8fa303ba) (q (ReplayFast.packedGroup 6 0x1b0420b822101761acc38394db00d502ee002853500b21294257940881732f5422c406b981e0fbc797403f81120c9418f82992a1d00e6309860f2021001e36086bf0e0e3cbc1f78e64800b001401c91c7007e0224003841d07b24f9a01cc0391f6a001c035803f000a471c01c8fbb0c263f149bd880b09dd00e60358005238e00fc0448007083a4c640c180b91fd23e9401c851f07d605f489687b9202604fc80881390a8e02ea09fc3770d8a1b0c36085590a22216c313901682733d147d28325063e4044131823b19e502ee7f4851f06da107403f80bb2022162c99e8645202a157416840bb84a21daa05cc06b007e001c20e93190d8a1b04309851501723e7c0ee93ff07e2202411a860701760fbc78f84eb0e6a13dc79f91a30c123fb205dc005238e00fc0448007083a4c640cb40b9800e01ac309803f083a4c641f58fc526f6202c9ff8fab04d614ec1cd8fa880d700148e3803f000e107498c806b01723fac807803907da3c9c80d80bb1f4e15040ee80631f7a1cd47a380e901264f04407938c817702e400280bb203202144208fbc817702e47f58005238e403c01f80070c2214eca1f901a817301ac003841d2632507410e8509000e107498c83a480d700fc0448005238e001c20e83d9000a471c01f8007083a4c645fb806b043a403c0ee93e71f4d01ae00291c7007e060c7dd8fbd03ba14cc72a8f9a800b001c20e9319000a01ac05c8ff880d700147f0806b1fee001c20e803f01120f4c98c86c50d820fac7e28bf726f607744058fb71f420dfc3dd8ffa80d700fc0028fe100720224003841d26321b1436181830a5e01ac7fc851f07d644b43de8815017608040738ffb0a9e14441e8897881cf183c9c040bb800a3f84003806b1ff20fac01f80390a3e44b43dc852f06da1b1436181831e6a007c28883c31ff901ae00291c7000e107498c85450c56400201fc005007e471c7db803f000a471c78183b904023f842978007083a4c6436286c1030608742758ff91e42147c1f583810f7a2054035860b0c1e08ca035c6c50d864e047fd854f0c46269c288403f800e1074002806b1e063fdc025813f01763c84a0b800502723fe40258073007e3d0205dc13f0096001c20e931904360084a0b403f800e00147f083eb0d8200fc87580e701461ef49c387db017606e41008ffb0356216c3139000827f00147db4139800a001c20e9319017308747db406b800e107498c80b9027201ac784821d1df901ae1c284271f7a0e141e68427037e3c9c0e890192036146403c804b000e210410d8fa7034e0a7c142811900d604fa0e8c60b0b3506fe1c283cd084e1b1480c8559203611240e88519000e107498c86c107da43ac9bd880b037e01e42b2854107f63e9a213c377000e107498c86c50d86060c299821d0eaa14421e6c3770d8a1b0c0c18feb1fda14cc2ac8510870b001c20e9319070a3fac1d2c21d1f690e1629d80070c2214642b2880b26f643ac1d2853b000e184428c856510164dec42e8449070a057409f41d1894a12bc22a41398172001c20e9319201e08747dd40b9800e04e40e880b91fd2404c39d87bf26fe055c0ae81631eea3d847e7828f287902e61e68fed1fde129425784551d723e7c0b18fc903b61fdc7b881531f920c641918f5b054e0a3c05c43cd800e01e420e9319063e129419184af07d60f342b0942d08aa109c420902108924e4c73883e927c5109e7e083cd095e129422a800707d6107498c807908920feea16856127260fa43f28e7087d312ac25793cf27f10f3600383cd1f3615041358fc0879b0f347d4815702c63de43fb8fd2879b001c1f586130a2a107498c829f07373eac25284af08aa11244c58e6e853f001c20e93190a820a7c17881db181e189c35b8c10853f0a7c4c09114853f010c4c0838508923d940b08fd483a304e4003841d26323c1c7858f0107d63c340e8826ba35e202c9bd873a83a33c1c2a0853d1df63c3c042884103a2543c0cbc3d917ed04e609c81971e0d06e630783fa832f001c780826b1e1904e609c853b0a2a001c307858b083a4c640dc81970f76202c404871710320a7c79f87351e3e0fbc9c08201213e17ba14fc5ef046a08ec8d58f9e832f001c09c853b032e001c13583eb0a2a012c30783230e2e4dec9c090b104023d940d3816128d909ae213873a8373183c2f08599083a3ed431e83eb1cc9065e40591ae8273404c0038fe907d6147c025860f083a4c6425284af08aa112439d87bd0f7e205441a93810402069c142865d0d82112473a86bf1ce619146fd929d26d1001e002800704d604e40cb8ff703723c1a0cbc52f238e3c0c1e6819707d23fea09cc26b000e04e4002829f1fc23fdc1b6851f0a5e0e6c2b58f5d1ffa21743dc83c3200218d41f9c6ab0afd0f0e29c854f0aa215547fd8fff1f42162c322817d26790e6e002831f06463f2c1cd83c30aa215542b98fff1f420b9c0ec92b6878700147e5852f02721b1436181830a220f0c7db852f000a3f849b684eb11d60fcc79043c383061b0c362852f0a2200147f081d91f6e3e849b6910109d63d0479083f301ca21f21cdc39b15ce3eda1cdcfcb063e0c8c2a885551ffe4fd47d042fb8c76500214fc29f04d6471c00386bf0d82405c169c63b0e190a7e8e38fbb04d7001c002829f04d63f847f688db0c4a3fca135c29f000e) (ReplayFast.packedGroup 6 0x69e1bb837b27d904fe1bb837b11824fb446a4139a8b6255207bc88b02e6250a075c0f701d627d207bc48913c603ae2128884817721b421088b281470b343b7409389ee14042ec405f80be03a4049407b8a36159a01fc0a301ca479a005c3350b4a12ec3674007808a0e2a002c005000e002c03d8443007d01ee0058007000a1cfc03d9003238e15442aa8ff50f824e7c805407b8016001c002873f00760a14804851700f6401c05d87bb25d902ee003800b000a1cfc01d82852012145c18c80bb06460a9c2b18539101620c432e8645201615747fa87651ee63ee40a983d7261102ee003800b000a14d425284af17aa116401f407b8ab2156c2ab8ff50f8200e480540338e66110c9cf400b800a2004005853517aa12942578459034a0882005c0050e7e14e44008325063201ec399822107920f1c2028403085208bc0058fcf1e0e3c9401980bb1f4a51d440340bb8d7e1b042af86b31aad002e002880100f6088420283250632100c117873308520f941dd83c70792080439f853506ea1b1436184ab095e002c77f8f03274e02ec0ed8efb2382157c78586b308fa3c3c42a84651da502ee78685170a7212ac257938d0176202c2ab871725ea3c2a005c0050e7e01ec39983c7077608842028403085220041928319045e002c0f286bf0d8209ac60d40bb8d6611f46128c2b091230ba005c6bf0d823f2c78e8fd10066002c35987071fb902e609e8f6e801714e42ab855f1fa63e743dd81dd001610d47b7407b837e001201fc22125f63ee2003c00703a2001200acffb08ca408a003c007000a14d400a8485083a088497d873f007e157c36283750d86470425584af08fa37d440087330ac653f40d3406b9f6e11947e1403f883a001411092fb0a6a1ccc0038563100200fc6fa94fd18323e6c0ed8fb31d222f547e0844d1ead00fe0028535002a121439f8557083a088497d8007007e01ec7ab8bd500d500fe0028535002a121439f8557083a088497d800700760a1401f407b800a107411092fb089a3f02035cfb71f663e6c0358fc2807f3f0428b8fb71f363f0c03880398c8a5054940865c800f0054003800500720f2c80788371f7500e6002803b0e6606e400287330ffa14d42578138802b001c0028039002a00fc8e392ff106e403a01fc03f000900560028039000e005401fcff9106e3eda00ac07b083a001405c8183000a14d472a8f9b000a1cfc2ac8df5007602ec0c185351caa158c01f80eb09560dd425286c50962191c01c8007083a14e4031801501264f04407876881770014003920080f701ec77e807b0072001439f80bb0ac23eda05dc07b007202ec97f8fb6817701ec01c8fb7000a1cfc29a83750d8a12c425584a50306191c2ac8df51f663e6c031881f1f8501ee01c8007000a14d41ba86c5096212ac2528183106e3fe47848fd1238e3954323900f037a079403d4039800e1074002873f074200e49848287106e3c2479380bb1fa203dc80c877313d2076480785551f4d03de2a783d68177001420e80b9a5f602ec110403987421074002873f0a6a0dd436286c3094a12bc01c8555238204fc1eb873301ee02e4a8740f7800a200420e87fd01ee07fc6fa8c0083ff001c8079011283a1dcc792413f87421074362800506ea1b0c29a803923821cfc2aa800710023c247838df5027e172c1eb87fc827f0f5c72040399dfa03ac03280390c16001c002873f00761b047de8f9b283a3c6c019813f1f7637d401f80930e5e181c1218604827f182c35f86c10a9e3efc3b995091f8e1aac3834039800e001439f80391dfa3ef47dd941d0a9e3c6c8ae8fbe80733bf42b18005000e00ec032803f03fe03ac0498033007103ae00380eb00733ef4a0e8f1a802b158c0028535006a00e4a0e80151ec6207c5ea8fd08073001429a803306fa2f5409f4007843a001c77e821d053e3edc002873f0072155c2ad821d053e055c25584af090e0c7c19182ef1f363f0c7b684650586370a01cc005100216641928319043a08bc14c841d063e00e431e90a704be342456a8f3b05a303545cb429f800a0efc7ec4299800a0874003873f00b212ac18f86c1064615442aa8efd07961ccc04f807527ca0bbc71e8e471b521e2c5bb426b8e1a1ada119c4211d05087620e800525f608840e8c0bb037f00ec0dcc31906464a420cbc47f0d3901ae0ed82d6800f166420e80050e7e14d41ba86c5096212ac25281830112001c305806b26120a1c97d857104420f5c05d8e550c8e1acc09f83ef01d62b2209fcf251e323cb49a38f1c80d71074002873f00d6471c2ac863c80d7001439f806b0ae215bc721406b800a20041928089083a0f5c71387fc800f022420e80050e7e01ac00392ff032e06e41eb813e837312ac257855108fa069e7db8fc308ca3a6a0cbc60f1f76153c7df400781121074002803b050a1cfc98492fb044202ec003860f032e0f5c2ac8038832f153c2a8855520463f4c1d88fa8800f001420e92fb044202ec143930900d61cfc29a83750306065c2b98006832f022436284b1095612941eb8e550c8e2fa480a406b811210742b1861300d604fe0028535095e1ff439993091802543c09ccbd50f4501ae309856301121074002803b0a6a060c1eb8e5500d60a1c01f8c1880d712ac0028375030614d425286c50962022420e856307ae191c30985990d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2562ae809522b23c4204ac81d1efe00147cc803703c6018404a93c1101e146c20a81ffa7ce3eba024c0051f323f740248f1103be07fc10390170a360b5416b90011b6220747bf80612866547c7d742d7800a510c7cc42d5840e40ac3578207202e07fc0248f11000a3e64a219001285a3f740028f991e22077c95b8fae840f3f740028f9906320c8c1039029054a1ac41468d58840f007c0ff8fdd000a3e6436286c306320c8c2a880d10266144481482a5051a24d20ffc0491e2200147cc8fdd006e077c15782d5205101260248fc681a31b0c36094d8809307fc7d780d11fba012402e807900ea40047bf854d08be1ddc3e6942680930c6425292090092027a0ffc319094a551c9b08049809205c2068c0d11fba00147cc832509620c64252832302c253840e98f6705463ebc145954700ee507c79784f3203e08c420c8c531fe503467ee8005040e538480b80d1205614f416b40d1803e403436286c306ee3ebc0c2954705da157c2888f2f03fe4094298853b0c2203447f94377800a3e6428d85410ad2202c40493c90c0e44443ba8f6702a63dfa16bc0051f32146c2b4880b279244440ae8f66840f007c7ee80051f321b143618319094a1afc19184af040e3ebc0e988e305ae40ac2a88511221614b4814845528210b5e18f83230cc20b9c88c4207aa8e507c0ff4161800a3e640b08fdd03be074c7888e591f5d058600f80051f321b1436184ab094a12bc7e381611e22078c0ea90171f5e44040c291a70aaa507c7a78f7f0a2214b48148ff3040e18e422a80fb089240ac24084691c91081e7f9901f09621294806841101d20fac55941ffa03e40340028f99064a12c418c84a5082e3cbc11883ef040e31ea0d3d0ed266a0c3a09cc42521cd03ee2c285510266160207bc5db0a62104a075c18d041902ee82286da803f26f400f81a7139900b61958252803f273400f87ab137a0ddc01684b706f648c416b80bb2786137205dc967027223ba016c02d003e1fc44de84ef09c6107407d8434805b007c3f889bd12ce13bc1bd897f096e138c075841d0176147c4c4802d0805007e1bb8967137a276c99793990cc24ccc00f93270256120c07b84dd05ae275200fd32f12ce276c1a589bd09de22bc07b88d10d7e07fc45e84b70b6203ac46087fb0ff21cac455801f119226842d7889f108a0d9c19588a68b63259c4de89db265e4ccc27785b08c130cac8e545dfa752496c387413fa6664cbc993813f23d51776236902a8b630ddc8f58661090604ac99388b88b5f23548df88a28b3713448df457d884a15b61aa82ac8a8b134414c44e189c215140e995268ad7425c0ea92988acf00147c384491f2913f619284fc8a8f41ac0044545a4a6075c955451f90ee10844bc451586d6486a284c349134113f6002822a89df134426988d4891720140bb4487865e3afa242c2f3065655fc3ae4435938a109444143d389760f4a0d3c37b01ee069c74089f9091227aa213c32b0972094a201c987084a21da1fdcab9083e54b21bec6ff0f310dd6181837c803f0ddc1ba80f70af60f3c21483d5003e23421f8c7d70fe90fb6210825287430d741d043d3865e094a1e6c34706cd04de002813686f7046c1bd43cba63e18c436d43c98b924de2135c5c726f100b6263826a803f007c01684cb06824de42e480cb29dd0f0e3d6945e877f4cd418443a5823606921d0c5f904bd0e6e2e4947c86f70dd41bd8cb087170d040b8438583560aa21c0c4c7257d0dfe19d82a686fb09dc1ad952a86f30ccc9aa91cc85af1afc265934e827f04ac330848281ef259c07b832f06f20dd41bd813f128612ec05d893f25e6133c07587f3109e1b3c2cc82d7128a19642d2893b121a1324064841885af04fc49b894309760cbc1bb83750af60f3c20e8253114d07463f9884f239904fe19780f7027e074425d80bb06ea0dec97982cd11e623bc26791cd26ea03aa166c2f9061107464a188f705f24eac462413f81ee0dd41bd87ad109e04fc4a192f3239a277a09fc7b30f521eb442780f701760dec25d938b01d6133c4ee91cd127d03ae07584e281ef0c141bd947b01ee4c6c25d811901760cbc09f81d1091222f20e8c32f017603dc25d837b28f6094c075c98506ee0dd420e81d101d504fe09f84fd003e221c4608349035606944ce829f8842439a09fc4cd09a2134c267813e81ef0a1407b428786b6531205dc32f06ee069c9e180bb12ba0d2c1b383772786255c14387aa81770ddc9e181a7065e13f400f837506f60a7c25d80bb25e624244f882f72a7e1eb43d9884f0f5247344a6830502324c6c0d588d5034a134c4d78299112d0a7e197837506f64bcca7289df2a7e1eb442791cd01ed02ee14f80bb05e60bdc46e40bb89a212ec1a2832f06ee0de41ba837b2a7e4e3c3d587b30b324ccc99787a923d6138c330841d08fa120c24f812b08224c9c05d429f89a2069c19786c706ee0c1414f953f0f564ccc99791eb0cc2120c35886b302561c34993857b115d0a7e25d834505ee0c1426884fd003e046498d81ab11360694a2e88eb10e21fc414cc42109c50a1e997933306ee4f0c0d3895d09a247ac33088ab090604ac993426b86f20dd49864243813e3b4210ec4db096507fe1ba837b0c7d069e26d81a683ef134c1a78edc83a315ec1e741bf82fe06043bf41bd86a607da0dcc26521ad) (ReplayFast.packedGroup 6 0x4403182af000a00c420a8809101e44849e08069044a3e5a034c063000a1b0435380f70d3a11841c482251f1100c600a8003001e0124037800100c200f4008803110161052018c97b00d20054001800f009201bc0008061007a00442a0817d279200c4a3940698006003c024806f002a0004030803d00220af4160854105e21ae435f86c10c8a19942b48e5d1012181c77790211bee139c11b832f227e0d8a018c003001e012403780150002018401e80110d8200c4603405f83de167ca2882ca8063150400286b90ad2202440786072782139c2f481f1200e3e4c7768037033611cc02f8331006100461578061000a1afc3608f811f463ea47cd817b0a361844036853b00f60044032880b1f4203dc7d6806928e6162c7d386310e1901a63228faa80c300140ee81e31f0100f6000801500060124007806f000a00f47c98fa90a36018c04c403d8002005400180050d7e1b0429d806100c601a4a14803d0c0e3e0c0048f971012184435393ff0e1218c47c84061802a00040078fa300da01840ac8f6a80db00147c080370a7618449e3807a80d314ec00280632852181c40494791f2a00f628d80988003058c00a80030092003c03780050d723bf47828efb1e163be477485410c22146c0eb807b0392202c4048f032792181c40c80691de601fc01e80b503320004036819b08e63bdc40e8f0f036e05540dd41b7866200440be81b7058209d40ff940d0bd907fe2c7858b08a506660028ef903ae150403d880b279200f403f851b05fa055611a928e81ef1a9c6d8403d800a3be436284b1094a1afc778803d033211cc78482010c6203dc2eb4069847601a417e40158092055400a41618bc651ca0aac049001e00147c78fa503aa2fe2037c06f02aa3eec0028f831f36075c60141559f7600147c1851b1f36075c2a086a70ad23f047e1880b10124f24303844127b23d5c0aa8f6c80df1afc36086270e121a9c0b1850500dd056e002851b0a2e3e52037c0050d820584302823500de056c7818ef91df6075c4254161800a1b1436085590c0208d4037815b1e1e3be47798efb0a7a146c03481d70e89056e0ad851b006e078c0ff880902c2181c2738fa283ff10542b4853d1f590586404880f0c0e4f04273805f1e71056e0028f811f2a3e5c0ee84e7237651e2037c0051f1e400c7d290151e8a152c0348f0703aa03a40b0401582c63c1a007c003002a003c31393d4801f156c25584af02b6003c7db8f6d08fe510200ac06f0c16000c02484ab0d7e1b0425793e70e121a9c23e80151fea402c0b7c4651c79005625784ab08fa1afc3608e471c8a37ac71e929d002a18442328ff680df0124178806f040e400c0ff8f0702de452c16a8f44840f012403782f1000a081c0048bf903c607fc7824207809201bc9f382f1000a07fc103853f02de452c5fc82d71df23bcc28d840085af00140f18f3705ab03a455a4207800a12c425584a5095e3c0c95d81e317f107feaa3816f8006001419284b10632129435f86c11c8e39147208deb0c6253ec9a9834b082e31f41b18e3317561eb2037c0051f763e0c0ad8bf903c63bf43e2806e82b702141f483b6821301140844049800601240ad85530d5612c425284af28e216149f08455082218dc7dc8fbd1f6a3f041f584491c6905861ce849082b718d4a0040498006012435580958b0a18dc037c4af095611f40358e3c80931aac25584af05ad000e0028f9900920254800816f202e2fe40b08f6700de3fcc29383b50f7244840018faf00e20e24a0a8461040e0b54815400380920254800816f202e2fe40b08f67000a3e640378ff30a4e0ed43dc912100063c4422584af094a115c8d381ff0f8a3dfc2ee8e4880070bc40028f9903aa50947d7902b00061a6a037c01f012a40040b7901717f201242968741205615240b08f67000a3e6436286c3095612bc23e846500de260c3e58511274215547d781d500e23c440ad8f7f0586518a16bc0d1250e0b5636186c10aa21a62103c6a908ca40aa0ffc4ab095e469c23f406f87120ea47d7806f234e3dfa0b7c095200212ac257816f205611f42328bfd000a3e6418c84a502c2075c0f18faf1e22551c0b8416f809200147cc816f03ae078c7d787c51e2105be04a9001009214fc0028f990a3615a4814880b10124f248908441027a3d9c0aa8f7e812b00147cc816f012a405c0eb81fe812b05bc0b08f67012a40ac0028f990632129435f8323095e154c81482ab0522081c7f9845d089e360c49e882b0a56407c0cec6450a4a13c46c088390aea1c9c6bf85a50339081e00f8f67000a3e64814829106460c6415586c50d861294257852d0a221164226893c82df025481584ab063e0c8c257816f1efe120423483b71f5e0bbc1618daa82df05bc04a902b040e3ccc80b42079fe6012429e875702aa3d9a0b7c09502de15842a982d71f5e0b541038f1085af40ac7d784ab063e0c8c2578f7f09020bbc23482c30d5a375a0b7c095205600147cc84ab095e05bc80b851b278a202430382d71efe12049ec83b71f5d0b5e04a816f0092081c78882d5001e3eba16ac0051f3240ac80b851b278a00dc40793c128dd081e0ad804882df1b14361852d004e45f204ac04905e21b0c360855d103a3dfc04a901700061a6c06886991f5e11840369471055e01240028f991fe6149c0b7815f1ecd)) (q (ReplayFast.packedGroup 6 0x13dc04a40078a4e112c00340498a4e012433b8006833b1a0c2164199865e41b2089c391018e104a051c55b049a028c0e5401f803e044a0cbc01f2b0d056e00f949a82ab007ca6f413b803e537207dc01f245103de00f877a81a3007ca4c40ab803e02aa05cc01f0621026600f93d0812f007c8fc4095803e1622047c01f28d101ee00f85f280df007c9ac406d803e170a034c01f272d00c600f8848805f007c9344015803e1442008c01f005d003e26d86810de9000e02581ac8003007c018800f002a061400885630002000c36286c3095612bc721815b0d66157c9ce951f0a2211fc03685310a7e01bc0348f6f1fa63f4409e93ef0f7501be29f8563000a1b04047885b0c16189c31285652a1e2024053912103c202e2036c0051f9607847c4406983c201b471e4031802a4f9c0184049806e506a018c01f002a06140088001000a1b1425886c3095612942578031257614fc036806900de157c288851300924af44049121027a4f4c7b481531df101be25784b1000a12ac25292bb00da11f45fe406d800a118423284671f2e0b8c7b440318002004428d80690062012429f92bd1012203c89093c1027a01b40a88f6e80db0a349de8f7b02a63c32034c00506460c64000806c801f00540088001000601bc007851b00d23f247f081e10a7e4af44058809101e4f2489093c1222204f49de8f5b1ee2054c78040698a361afc360807b1f9614fc04a81e31f663bfc1768fd3012e15943088068812f14fc405880926f64484858813d1eb2054c7b740958a7e146ca2492bd0eae3bfc4048f5902a6448405c407b83c20b2403d8f0d28923ff203dc1e10f2e0b240ae8f64801f001425884ab094a12bc7c28f87257614fc0078009012a3be403d8f82812b0794a24407b8a320014aa382ed1e2e3e4c30893fa80df4f9c00a406b89a2213442b932f0f521b9c30884e2802b00440008015180600440008005002a1afc602831906462ffc5f784bb00d601b61528bdc80d7004400086c1002a301c35f8c05063e0c8c0358be505ce1a24330929d17f901ae14280110002005435f8c0500d6040c13a82f30f26046ca08406b8002004400a800506460c64151804917b90056002806b002a3e12035c00503c2076c7c0406189561b042578db1032d00560f081d71f39004600080150022057402440319ffa0a347e540118022005425284af006214b40269343276900c61918011000600c431b80150b0a1a9418f800100d60b9c0028319054a12ac25286c1095e11540308bdf1b0a34e4036821f08fa35f46a4866d05ee3f5a036c4af094a1154002832306320a9425886bf0d8201bc036406186460c7c173800506320a942b3807b08923f547d58061204d01ee191831f05ce3f247cf80611fe101be6bf8d830b463584169841080db12bc2528455000a0c8c18c82a51fa23fac80d8f911f4e11240e98bde80d70c8c25884ab063e129425785552a8e52cc174815326e500560088003006218dc00080050632129435f8323095e005477f8ef901f63c3c1528f0d051a01ac2aa941f0b023c2429684551e0211240ce8d8280d73c3c0028ef91dfe0c7c1918efb05ce01860e98bda802b00440188003000218dc07d8061083a01ac002832306320a9425884a5095e005451b821f08aa104403681df03aa4f9c7ce406d8d7e3004602941117ee168c80d4015895e12ac23e800506460c64152801503be2f745fe828d204e11947fe4015895e12ac23e80151fae3f2c032939e802b00141918319054a110c00a8fd5089a11247ac8fc900ae43e200ac6bf03be5044a409027002a3ff2035c00506460c6415284b10956129435f84af1f2a3e5c035847d25760194232939f1aaa1954729406b883a001425884a5095e28dc10f84551f0e159c2088f9107d638d2030c0050d7e1b0403082d30011018631b80610a5a16042aa8bf903be07547ce406180c21afc36081df00d30b4c7e64061800a0c8c18c82a50d7e1b0403682d320120b247f34031802200c4001800102761294257806100d201aa036c4af094a115435f94111fa901ae352813b063e0c8c035818505ce06147d99509014101ae00f86c30d8a1a9409d84ab095e20ac288847d0aaa0104035950917c101860018001095e04ec252806100d314b422a8fc100823ed42248d5280c3007c36286c300c220ac2888551012901862838582808300147d98f83051a3f02018c0110002000c18f832302ae0574020804726c20b940188049095e12ac240800506460c641518fb3063e0c8c1728f6d1f860ae42348d3a809300140248f851f2a0a3c7a94049a2de0a341488f58807b14ac01e4041894a4dc201ec62b0bad00c635280d0802300047e78011000a3e3c78381df17f100460028f8f00023f3c18c832302ba055c1518f611eea0a2c01893e7002100c67ba84ab095e3fdc23f84671aa900467d281d30081000600880490006000417d8fba802b019485540118002000c00880151f3600c40b18efc806300c4007815b03c63f0c9e28809224250949f38fb680631a9c34d4015801e05ec0ad86c10a82075c0b18efd0d421a9c7e08fc30c8a2394603856910162024a398607002a139c2f48fbe802b448436280970c4a3edc8ea83890aae01aa008c00305f60002007c00505f63e0a000c01502b60004001800f009201bc00a8061007a) (q (ReplayFast.packedGroup 6 0x79e1a681e68b2f0c6ca65409586b20252162c2f3058916261a293508b0b0ce4aa74583868e376a1cbc3971d9d160618d928481ef0c0407b4569860a4a422b3c4db0e4607f411b456589b608dc37c45418236115228fc51f0a81157637f956e8a8312e4604451f896e147c60a453f8e0207a228fc4e50a230d0408d90db140a116c47f845489cb12ec60e44a583ea560222fc42103ed0fce35f957c86f70d7419343778a0e13fc1f9432586924d043ae425b830a061c12d42ad924a035445a40a181420dda12ec4d1213502861a182ad06b226e44b180a104ba060c19f837b0a3e117c19288c711a622c426884b921ce519c19587fb09ca2292192c0a104ba060c19f837b0a3e117c26984a509c60c943fd84e5823214443959490894b12e4050825d13210c9626984e30ff61cac3f890e706120cac4a5945d12610ab6050825d0686117c19f818703060d7c15685c9046202d40b484a5064a249c48f88a1124614ec48e4325864a13944af88ad08421462272c4e511a622c445284d109721256210849489cb134c28c82c106561392192c94112d6281c19288c2855b117c286850709fe143c29f82ad124e281c461933113f90ab6050825d08be147c2ae8455023604644cc8541055a03544ff42ad918e0ab4469455d8a3e02d40b484a50a82146446388d3116212e415645419142248c494891d09a612e428dc32b0271129617f851088bf117c98f44958656439a22fc0a1067e09740c386bf03120c9c1ae87010dfe117c05a8a010a36232a22fc0a1030e0cfc0c182fd84de08a212ec33f030e060c2e980c90461028628384ff030a060c17e80a111da152404887010dfe15fa048c185030654840b180908143117c17e801d00560284065816b0a1a141c0c2802503060374476825d0a9217fc30f81e888bf26e44b189d709a222d449282c1065a244a17ec271003a00ac05080cb02d607a438289c884070cb416040a181420d04a9789b90aba115408c811b02a2057c0ae810306ee0d0c0c2818305fa1254101890f115a25a4499896f264625dc0b384b7066209d421286bd0ea207dc27182c305721fc485b845f23dd12561ae86ed04da076a101c343094a0d9c3d687ab0406125426984d111a512561a181391381080e3c8932f266612940c28495092e12dc45d891513de24f4a2e9327057e5184149877f0586080c85b42fd86ee0d0c2b284a506ce1eac3d9932f0f5215041ad82fd0e1d15066e388a912a61094269839d896e138a17ec18503060bf4175839d0cc21a94a5691eb0a8115961a1894f06b20d6c29f455d88aa04640ae8341014206140c181e9014a09c42ae952111c115760c28183094a42fca909073113203942699336882b0cb425b933e87970d0426583ca81430284133856505ae06140c1837708aa0d0c1ae815f0aba3b4447484210829159616b80a1030a060c22a815f0aba3b4447a455d8682132c28694130db513964a0842112710ea626984e487170ea449982f71261028605082d782ba1152050c4cb07160b5c050441591ea238446b88e9120e0cb425c9476814306140af81510142237c46b88e9016e34f2050c4ff003a060c20a811902360e7c2ae80b712be24e4050899e8abb243c48a890b014206d216bc18506ee0d641ad9579205e057c0a8841d05d6157416b86a5263d0b5e0c281830a160b5c47a889911b223a405b85188abb0d0498f86db0c5e1c3a2abd2af223d0c9619583248a970d2c1a3892e8a93349427045418a16241a29fc91f10ea25bc456933112ed14ee195824c8a4f10944e0451b8a36224428fc421084a269228dc8911256146611280d51009145e25d821e8a270c0ca47425b86ba096a288c18903060cdc151450585ee0d92050c2f9014113e6181839c89e706240c1884289e319b494e44ef85e6139e197948b0d991376395921a896312eca5744aba80a54e492344a986920d14454425b8bf2096a252c32b065a242a248c4d10dcd11ce21290e888cf12ec5e7445f84060b2a22ac4cb0715114e148917688830cd432c41db888207840ed91c883c30b0c0f0925288834acc0f091d6812306140c1921301224ad221ac429294510b6373860f09c50b5e0c2818305ad0fd61fa9042882b06140c190b5205a075485643ed94220fb44a34403a41e497c0ea906e88031a9417343f583b247b21f7d20320ca075492943ed8caa27921f5d173089245a21f4c2f306110ede1a4834b11a50ed60f480ca87530bd417c894e873b05249d2439b89b655da1bdc26507350dde35f834126b90bf635f834105fa4d72192c4d905810c8e26984d91d510c46657830885fb0d6413642c785e60b1a17dc5b505f61bec24f84a926fa0c5c2cb42fb86260c749be84a30b2d0956068825485df1a440f842ed8bf21bf2172c425192d09662d98a5314b6168c52f409984be026412c42e3884a2e5a01cc51d00710b5e27088d685ab282c3fe8fb0859309dc17f82a685830d24a5094a483fb07f427c42bd899604340b84127824e552a126c4b907d908ee25c83490b5a087a00fc0290046007a11bc6910d160052112c4d32949087e19794f0840f166486d41ff87e20fd20f8c4db0de9078615c82b524c1076e8eb82b72369075e05288888393027404d801083771b5c24f86f926ba02e2031c51900c607743a785ea836f140418082770a06) (ReplayFast.packedGroup 6 0x154c0db81d702ba08dc00181e6846f0aa4102c3b904260cdc153831b053a098c13741e783ce4bac8c29217052235420f3c1d32466455c1478d5083af154c2aa85510d56499c945928d0392054c03a916b20a223c493a41c98aa615442aa928d24ce46e417582b902b506de35585510aaa154c95392572586074c15b920702b6000c1dc82eb04ee0cdca89419ba54e076492b41978f661ea43d5932f0696134425d842d0a2d06262cc85ec830f15cc5fc4185904a209c997884f0925060e30c85ec80bf168c02f416b88ca50c4a0a415b8ae636a209ec291238a066a00ec01d0ac903de00e856681a3007412a40b9803a0722053c01d046d028600e81b6812f00740cb4095803a056a048c01d01ed023e00e80d080f7007405c406f803a025a036c01d012901a600e808e8083007403d403d803a01ba015c01d00d9009600e8068802b007400a401180220076048802b030a23b40c1816b09c2007401280a701420d8401e83ef2406494c958840711e2075c95280710a9a112489287b9224204f4a0a91c92566054c352845b07d900f60208313007a00ac0c288ed030605ac270809103120be41c58401128d029e0208339014e224c048803d00560614476818302d6138400e802510e60be41f792032562101c4788525112219540eb92a50d4a263495940a78682010601e802b11da060c0b580a7030e028443982f90082480c958815d08a5061e01e8091030e1c34360802b02d623b4053818504864d741c584a906ba1bc4abc82050aae249a0c3c02b030a23b40c1816b09c2061c053801d004a15ec04f80411269061e44880a10056060c0c3818511da05ac27080910a0e13fc2bf862b04561a849ae870b06b600ac283818511da060c0b584e109fe15fc12d80a103ce00f2053c18302d60624922404191da00ac0c2818307de100c14683f4807b00ac0c288ed030605ac2708091031200f4189833d0672243c499818d24060e2c2008970807b05ac0c490f300560614476818302d613840488875014225d41bb890f0a1a00f41db8635126601040c6935d240647b41c581d912e213e41ac90432af2029a1dbc02b030606244b785a5054a4ab490692cf051a24ca1bbc875014200ac0c288ed030605ac27080910a1a13fc0c39237045218ac06485d482d705ac1b0c1890232060c19c82aa83d310d4256939482d702444768183030a00ac0b1850b06ee18d4355850727c217b4183802b01221c2c12d8243112255e40b5902e812323b4015809083af23b401581850306481c92b81d3254d05e6195933e821712e40fb40df821649cc91081d52105017e25f821e805707a44b1832f00561aec06f81d704ca182c11a818502f2061c1db83670f561eb4999932f109e275c45a886711da244cab39461248e0d642a1895105ee0afc33289b9271e017c2d587fe8057061c0c280df03ae17e41ae8263004a00ac06e41e983d227420ebc1e913a2258c0eb80df046a13cc360836089e70cbc25d83b709e6225450688d309a604e2279c32f06ce1eac99784bb043e2f3c28e817909a24cfc37393990b16183c2a1864510d21ffa0ebc1d703d21c3436080df06c30d742a5827081bf037c1374205840a13cc28783d30a4e21fa102c86b119e228445688c71152109487488bf06c2542c45282051175143e4b78875037a247a279c4d3112625d44968949055b03546ef42438d820d6c9ae40df8c720ab4470891f10ea090c360850d0a0e13fc28780df115a035427981b3129e0d6c2a5c33d26b913ce43a8185223a18ec889896b084218f44af42ad90fe07a431c8243067a1b049ae835b055a1b0419e935d06860cbc1b387ab266618f44dc84f31246093445044f3844a22d2156c893125a2414467895b01aa0bdc18884d31405090e31c81e9055a25dc49788951426152c87687ad109e18f44d584bf043e1664121816902da13cc4a591cd13de4cec4fd8a07061f108487442ad83d218e415689750c7a257c25f863d12be247c43a88ad061e4ccc3f8854512d50ab60f4863910fe0ab4501863d135212e42a287f1266618b2156c32f055a21fa31ec0c90b96090a31cc96303d2246c4dc887f116a134c1608924855b0ab41db83670f564ccc4eb9405116918ce26982c083cf12a448d83670f560ab44e8892512a222d448986bb03d6079a316c893125a0c3c46743b5884a09121b0c18903063b6a121c18703060cf411841e983d20284444886b09a621d41a4815f09960d040b8889106820bc40508875003a00ac182887306560d843d987a90c721c141e483b483d30284437888910d6134c43a8349030a007401281830c664c6c43982f906560d843d987a90c724de40f4862d048518e60508271111a205ca33887a83d30d040c2801d030600ac38283c90af607a476880cb05ad18ce050889087df06140c183ee8c3f131c36d4613a2c64a0c37a459584fa492a01bc525006e4ef414681df0b29183640a88328c0f01cc47846018cfa09fc17445ff82661ada206c4db086e103448c45f384ca4d6a2f6c34122a117ae19a8be30d9d177611091828baf1c0c18195568b87438c4d042c586560b122c4c32b0b1110d626084348227132408942fb8e020bea2d9c4c326750bb61ae82ec803f006c00f45b1867653ca27ec4c729c5000e297800286330c6427e45af8b7e5252105c3310415)))) (q (q (ReplayFast.packedGroup 6 0x1349da84430eca054a01bc071273e110c225873325bd000e0198109007e1aac0c385730ade15442aa854f006e4a8c0e981d924a242741028002806f061c355803f021200cc01c80e30ae615442aa854f0aa614e4232804b006e0aa48fe81df0516417ca8a8d54806f119401c85730aaa00dc17a83c50886112c399927e806f155429c815b09da49fc01d80371001012e232807103a60adc1c4939f09da1f2c3e784430fce1e7c33981c10bce493c399930a807315442aa918b22e6466c0e981d9056e457c81d815b00060ee401bc219236d00ce084803f01c61aac0c385730aa2155427b8539006e012c036803322ce4634819807103aa454c01d88370e660a148c38443007100ce019917503b240f2019c08b206201940ef8033229d01b69a6804d276a110c3d1843700da1d9403a816f22e901d6026808b229a01d404f408b80e2119432282b7036d01b60b7918c809700dc084803f01c60dbc35581870aa215542a7853908b601b4045817d00e2012c8c691892306119432294150a460952025c55103a6012c22491552326000c1dc82b7043246dc0ad404b83a601c42a8804b00064e7c8b0406d80da022e1f591750fba45a2036c07100da1124045918d20665054a019444811701c40ec939f207901b681a81d9230500de084803f01c61aac0c385730a7211343b280370116074c0ec806d051e05ec22d8d53055237b40b582f702b5012e15485730aaa153c1dc804b0426086461491b7054e056c18d81b304c633c20bdc109007e1aac2b9855102f6055c12191b082f7154482782b30ffa00ec40088370e66086440b94590f4613041538417094e0c6c88782d28117038c01b8071089a1aac2a8808b273e154435580e3007e042429c876502a6061c121836082a701c49cf91df00ea23c2045c071089a4e7c970885d05c21ee201bc44d01c61aac2a88555006e49c404587dd24c9022e2aa855124e21194226871f0a9e1554936853927a6186c82a8607221900de071844d021200fc0c3806d051e00dc11a81090ade09ba01bc6ab0ae615442aa854f02a60bdc0ad808b02d60aa401b8d53197e116c1ac860704c505ae2b9816b043246dc01d845b1aa505ae2b7850109ee140c310823704d1054e0a9845b1bd9054e0b581530e6505ae1548d4282a751646a182a905661ff440088370f46205c260821904b5042601f80e30d5615442aa810924c2497c929806d22c9042601f80e30d56061c2a88539021245fc95992d7089a07643b2907102ae475a084c0e3007e1aac084807122ee4ac4226939e8213038c2a78539056e01c423294150f961f3c3f3879f08a219cc0e086450bce4b52036c44d051e0f1201fc0e30d56061c2a885550a7200fc0368071021205ec0ec82b702b60bac0a9816b20dd06de41d941482f70424071837700d90426036803f0d56061c2a892b30aa215540ec810920e101b601f85510aaa498401f80e30d56061c2b985510aaa13dc929806d0213054c17581db02b501b682980650392497c9cf844308921ccc833403f81c60dbc35581870ae615442aa854f0aa613dc29c815d053a06dc01f803700da49bc82a91ef08ca05ea036c38b0392410482f828d08ca191429281090cea415c41e80571062079c32e403f8a9e15542a88573030e1aac071815d053a06dc000856f0aa613dc159819b29ee01b414d82a10426056c1378235076e0e2c83090b9064e00fc127911a876f08d485b8327049e443401f905487170bdc0a8848308ca37ba0dbd2a1253e06dc82e8065273e110c224873324f90a760ae80e3030e14e414e81d303b20e2c15b815b00da01c40b5904c80db1aac2b7850109ee140c0cd829b00da09ba1c5c187053a07640e9815d0d561544827819b053651b214ec57302ba038c00086ab030e15bc2a8854f09ee14e414e82b3033653dc14d82a104260e2c97c9081218e0c9c1378235049e00fc899438b81c60dde03886ab0a9e14e4a0a84650f961f3c3f3879f06ee19d433981c10c8a179c97b437781c614e42a785510ae6061c355815d053a066c03882c302a204849cf91dd0e6611248ed429d80e20dbc1b0941508ca1f1c3e587e702c24874322845102a20a721b0d08103aa487a0b0c17d03aa41f483f86450a4a0584337429da486075484082c3207d05ee322942502f6149412ac7c70f9651cc3f3943483cf110c22493b520ad072603281df273e47f4221844923e2015c9da4037a0c247fc9388037254506de936905d03be47ea0cdc0552ab5038e2a98555030e1aac0db819b01c609540a881c881c7038c2a98555030e1aac0db819b04aa15cc2b7854f03ce07640ea921728420154973955b1e6a183c97287b50865038e2a98555030e1aac0db819b04aa15cc00085510a9e423483b90592122074c15b904702b6508402a908b2ab63cd4307884501c642220cdc19b20d109560db86ab030e15cc2a885550a9e154c12a926720b24a2c946916b03be41448f9927505661ff401d8733100220dc40b84c10f46516419b825b882e129c153831b0dfa0b4a12ac1b7030e15442a9825503a607648479091206e411c8288243210909562a98573030e1aac0db907725d646140ea844d242e090c22d8e3a84870acc2b9856f0ffa1ccc41b9574846f09dc03641e7a5d2076484641d786364d7a0dbc6ab030e15cc2b785550a9e) (q (ReplayFast.packedGroup 6 0x3a721b8cca7175a347c1968632840f32ac1b88c45096e09741038c9c88af32a41968456822b10ec08a4493865a109425c80b70b4e125ca33849907f21f6439587890925125e19687f30ff61e14395849388ee0c344d041899c3638842128ce10312097223bc0b70b4e083a234cbad1cee14ec6c34457975e093473c44538b9e16f400a44519d4235c4268839f865606121bbced5107e375214cc22526661fc426984b905310dbe25b825286db3a7c74c84bb073e08d45688e07065e0dbca5683f502720ddc2288b9319263a844d9836c88a30e4421a437787ea0cbc25d94ad0fd6439a1b7ce07073e2b441bb85f908a20d241b786dd175d1146197851708ce16645c9843507a6107471e948d1d1a19546b88e9d060a1d32219c06f00fa17ca1bbce0715a20ddc21984bb08a22eb48d28b1886ef381c1bb843386922e4a1bbce0715a2119c1bb87b5074a10cc228c7eb07a50e7e1cf8e9887170d2c1c5439f9c0e2b44197839f06ce1eac9998b93044a341221acb93049a3982219cb410caa2e7a1bbc4bb065e0ddc1298bad00be2e12216d2c10fd9108e2698b92878b0edc1e241b98bf20d7413281f500fa06e220cc4bb09c64dd43f4440d8eb24732201c03b08310fae3be83ea83cb0794831440189a61cb411243ff89b20d2402f84bf065e087c5e783670b5216743d5932f23d6491c2a18645059f17bc16783ea87fb1b0c23b43f786ba1b040fa81a501920cf41ee823109f652e402a81ac87bb0cf406481a5064e0f7411843f586960d245d9436f86920dba1f8c81507d50fbe1608b9e803b007439243ed803a1c4a009c01d00250fae00e87d0878b00743e943bb803a51ca1dcc01d09e90ede00e87208767007438c439f86920d1c597420b909e1aec39e9137092e082a1c8c26509490e2e1a38d22871310847304377884a108473b4373866619621b8ccab188a15b4653436f868a2d5a1b6c01d09760d2490d821f179e1eac28e859f265e4e6492386450a861ffa1b0d3810c1a197217dc32f0c650bd6597857d17590b86aa0801085af4cbc98a406d80de01b2169c3051a3906161a59329237d01ae0c2806b0c290b4632a8466856b0d5c35e816726664cbc15f82ca856719843594197803a13641ab832b06ce1eac99786e70dca150c2338517032e19443298812822b04549ca4289832e486a098c4d90d7a0d240b3832b04ea4c4c9d58dd30bc61eac09893330596501405480d90e8e07ca134c33b0591096e3418479094e08dc9c293390bea00f4369423784fe1932102d51728d60c1401e86850d6106ee35f92bf28d60cec250849f0b8216d40dd807b0636193437a85f5007907fe1828a0b1f6214d435886eb00f60b542f885af1001077e342867b0029066621e94f882f717c417d40578b9e1b6a00ec01d137501361d680c680970e34025401d83fe007425b89b0803b272c0cc801d1102274c026936f03bd013626886bd06e60dc427187f104d21e9a00ec9d9033207fc4e9817b003a26d424489b0803b015c102801d07563a04466816709a6056c26d804d0b9a16ec00a80a7087a120414082c2803b00740adc701263d007600e842b00ae0db41fd8fe3046e013200ec205068214fc2e685bb02b6029c00e81f106ba15643014205a63a056e37f89ca809b0db4102842f02b63f94271804d0fe501a61a08455057a045c00840578682076402b8391077601a498e86ff0512136c1d6825b07be0ffc15e801084b7132c35f8417096610fc063406980ae07641fe931f0dfe0a2426d83ab00d105ee0bd8e810511015e02b825b08a905ee4bd8e8106de0db416882b303b23f7c1028973119a134c1a4817b0256120c34a869105a652cc0b1927525ba0ad44ac42d389960d0414d83d507a20a3421782fb014d0b4626d843f028611fa159c4db058611fc24184ad05650b0e0a380c7056f054422a42b389b61a44034429d81360b5c063c0c1018e004214dc6e90dad0a3629585ec83ff06644e5828d13a60d0486d85990aba4dbc50785112a1626b4a5681fe851b066414689d283ff0db41b884b9083e07fca33428d89a2046c28884551102264c05a836d06e212e421083f707e2138a145c5a50bd5066645b84d30d7612ec0b3837106e61e9c3d5819912c90a264fb848913cd00ae214802a84d3059c45b405780ae46cc2f6425ba08a17b212ac5f505dd093e35f840d0a81090e26590b2846f134c45b42198bea003a102c4b70972266a0f4c30303cf09c414441df884a270a0edc70d014907661a084cb0176115402b839f0a6217b20e9c12b2abd072616183b283830094008839508ad06de2349460836709dc17f9248830f1b3c2cc948c82fb1cac284417b82ce0dcc1b8849d0ec605d20b7c32f275505ae2d1821e82c311a494e415b9326270c211888082a71cac0cc410985a23422071c84f0961027e10b80ca811705cc5764075a9a2552a038d2f12132076494d406d83ea0c5413e822b0be6014400840658b921c0498e404d86e20dcc3d2402b871a130408d92f303d2137c21d84390056030405c857107b1012e2bd842907b100fe27184d109a62f1201cc34721cd00de25c854480670cb499f4007a0e607649314003821200fc071836f0d56061c2b985510aaa153c27b8539006600e4001926f25fa01c423294150f8e1f2c9bd87e7006e4874003816125be) (ReplayFast.packedGroup 6 0xc7c386842f0a16137ca8244959c1a114608087b508c2114424a82070a1a13fc01b8557065e39a227fc4610fe21fcc3fd9333265e213c3958225280a491c06984ff1a19143608c8207060a1344287803709c6109411a8e691cbe30242868e6502a612c417b8265089a45da287c23508c21fc43f987fb26664cbc427872b280a491c06984ff0612552428744f3a66613761128d0a892b114408087b509e6149c23087f10fe61fec999932f109e1caca02924701a613fc758445182021ed45cc82070a4a13745cd41d1806e2e2a080c10103a212ec25c8451074a046c2d98e8a88a312dc25d84a5102e3b2a0e8c10103a20e945ce8e1109a60d2473584951af507460808e1102023acc2b384d303a215c466480d5058227fc197842508a115c61a484d306560b0409c8d1b1a5e0f242b88d3083a3159c1a484d3020207441c888170afe16266ca85591b3115fe1a484d3065604e47628ee70ae3054c8e641d18ace04047598d7b0692134c195813903a1054e0a9885883a33a5c7358eaf08420f2427181d11d69159e0808b9c88d30be4584410188d2040425c8567074a399a2b3c101096e11a47494565897212dc7384525806e2e02080c469020211842b28b990a4a13446bb82ad1a1515965cc85270fe21fcc3fd9333265e213c3959405248e034c27f84f31d61158e25c8e68878b051c1e24469aa1611a425d84b70a0e205c74a45078972140e25b8e5e88d3040423485030a0e149611a8391102e0d2c26885251af2146c75645258696134419781391aea26fc0cb4507869613442838563065614922b1c2c1027234341e48d088a0f069c66085511a05140e2b185070a0515162128d668a0707d42308d5f084215144ff85030fe21fec0668d7926664cbc395932728c204ac33082110612552469b951b057d141e230832b0a0e0d2c26881390aca0f241268e648acb0d2c268813903ea39a4756854504ca1fc43fd824126664cbc3958359264e51841b282b91b95158e23085628a0f134419582c10a061084283456389a2155c195832f0a4b33046bc83c90a49155e1a584d1058204e46798d0908420f242818d0c88d304042ab84688ab30cbc09c455797222cfc1a584d10656154409c8b9704d62e6a2a8c655215111a6080834b09a22cfc5c88b81065610842a281390fe6213c8e684688a9b12e46fc454b896e3812080c1011c1915060b88189817e0622206c5c90bd90406a858101097612dc91a88171c2d04065b281011a8e1344702840d1c16109427187f3102e213c29dd1cd1c1d10361c8826b19ba383c20694a48203351c5b284d109be381427187f10fe637ac999932f109e0894a02954d28c2473466e80cd0256198470781f51046120c108852b02d202fc06282bf002210fc080831b285a559a295c0b300d1129625b84a48a4f00dc7334525a9ae0b041958d748a1f34340488dca8a1b33cc0488db28a17367c4228cdc8a0f0d5c23381970caa265a281c4d3258e138c4ff87f10fe61fec069884f0e5613fe997946126664c9c258873d02de191428e9549002513d67008dfb239a3512279d31f0bda172438744dd89ba1fea276c32f267d13860fa82650451137e2108df889b30cac5a444a9896e12e45c144a5897239d224bc4211ccd11a699f832b168a0f245a44457978e0f245e044519b2a0f246cc443585e619542734433886e13048cc44158caa2d1a1fac26503ea136c1ae85f905da1a2c348843287df17e41d343c5828600421dcc2f314690e26047944e81db089406a80ec820b041474c436f96d601ea082c36f020a0db41358e9c86df381c082836f07720db456883c5071200cc9b78ca8877304141b683c91d390dbe703810506de2b4422b936f06d90dfe03d94e886df0db40328ea0803b0cac1a583670f564cbca3093332a9a1eb43c8801d0cae064c2c44105820a3a6215fc35906061d9c1bf4189818a0042082ce9b15a20db424b81891c0e109415f81050a220dbc1dc84b71d190dbe6558ebb065a0dba082c425020a0ee41e2c4b91cc10ee62698349068200cc99f875109c60cac3f887fb18ae4ccc395811902ea0c2416482b918d10afe568836d092e06247038425057e14445d98b19082a2e7a15fcad10312381c58c84931709041665584931cf5007699792470a86199409682bf0772041400e438b8b42064c10642bf86624cbc923854326661994aa482bf025a0a4c1bbc19103260f120c4c189092e0db435f8ad1102e0e2c76a8bad1cee00dc3f8932f28c20fbc422820706ed0fbe2348e1a87170db440b84971c0e0fbc1c584b91cf10e2e568836d092e062440b8e070fd60fbc3878baf263a0fd4a5686bf09c60e2c3f887fb02322114999872b08aa1a740ba830904464b6c15c8dc287df2b441b68207071612e46b1832b08690e2e56883f5295a04e41958d7086ff01a417480c504fa00421b8c665025a0f12113c15f0d65060e2b18182840f132c08c830520f6089c22a4189892e0db4568818908a20dc40c484250716081c1bf42f58e1e4c7a103d4ad084a0d0417a82070a2212dc19683ef1a21114674d8ad106da1fac24b818907160dfc3da84511a090e2e0c484b905e90dfe73d8b8529ae33da17ad4ad071604e4271832b0fe21fec999872b06120bc417a82251a46330caa4811906fe09dc66942f585ea2eca24bc36d1d02))) (q (ReplayFast.packedGroup 6 0x2fc06483e3096610f418f80650b2610bc19e86950d220a6c053864908a61b5c14686ed280e0fcc0fa80e103e3218408491228263068426d833d08aa0af408b813109020844241843d03e20924017852a84930ebc27f41f1a88e038437e85fd001a114c9ad41a1828e050c0c482b682631a2c34884fe82030a348b640318046132c05781470002136c0808481090610f41d780308203132c34586910063114c83d40298b7a17b2011d50b00020cf4011802907ea00c433c8e0d026203f61b4849709c500c6011833d00020fd40148679036600c47068497105a27fc06a8d0a80630004011833d07ea383418487ab266613745cc40298046000426480c9034a172c50481510232045c086815d0b660b64014803109b603f481784170c4e12b4a41847f075a353a07ec4db08521894a418d4e81470bec5d240318b960e4406484c909b600c420e84171c1a0c2425687ab08fe4ccc1d684dd16ed00c60649553019218eca914029804600042d981a5022e032408682d902ba04640a88a090b96132426d90ef057e00a420e84171a9e12b4a154029819200a42938629214100a670690ef0b960e4406484db067a16bc0f886fb014e0c741a182310c2614bc01481e50a3d00a601489ff07a6094c06a832b198d00a65e18467082a2e92011c0010e2243bc26d86c1067a38341248679085e04040fa835d25a20c9c37c81a101fa192491d80290036008c21f847108fe0c1c01893df02ca028c20384970ea5028e217871101464bbc89a821b2a51068600084db0e2243bc124810106ba1be496885fb014e07d433c8e0d0d820cf40d080a3092e20b41e98eb081470c243d987a90b2610bc388800925de4b2c27181630146134c2b58afe820310bc7068711020209bc96541318fe213cc09842ef86d2138a124d0ef09b60cf426480c9034a1ed408b810d02a209241ae92d10bf60fdc37c85d1014d092687784db0d82038416c83dd063a092437988230422167a124c1f105de1a2c124934487bb1be437d923b18590afe6e6944701c24ad412886fa8467109411941318ff61cac59a834721da13641b34101884a10847428cfb05f62e22054c425084237f2000c101000204c456684b9156202a457c820707922a3457a8a31065608e620f8252842712e456441318152084c1e48101000213445608239020211bc054821307920fac103834b09a20cf410087f1265e1b9c1ee823503ea04c40a48303278613e41ac82bf0422158430080bf0166114c125822e87d71a142ab4239a8ce2b52098c239144a2a0454982f3026108e66e38a2b04722a1a1eecad50bce29aa11cc32b04710ae69e193e709f108e61a587f1091e1fea054c101156a542c054810115b502a61098101000208042878ad9154a14940548303071d02a6552852520b6145429b832f069613441ee8a9305620ae4332866b09621cf41b293130a3a1eac2c59333056a50140bf823901520faa29bca27143a10d450d45258cc21a249cc88650e56145454583e91539145628a93988a1f084c080846f0a1e208c057806102562b641eec3dd1449143e330939910ca1cac90d8ad888eb02e40b2446f82022a921eec34b09a20cbc6e982f1071f1acc358857b0e190b7e5538aaf239a29f2109c10115ad02be19e81191f161502030c4a121ed000640b80af034a032426481011412045c0ae8151021a0b640308085075a000455d84f905be1c341c885cb06be084c10884170c6a089a109c70d0b9619ec35283dd14763b441098e2285bf04040648a09034a01840578117021a0b641d68abb075e1324358847508de19ec29285ff0029018606480af034a045c08682d902a205743da8483010e157c03093c30cf648ec12482df000248ac19e93ad26b50b7e0d281510906157c33d82492786057408b80c9067a48ac0fa85a9046109262e885bf002901860808abb0f6a06940a88483015e05740648117021a0b64043855f00c21a3c12442d98a1e0042124c0c9067a021c16c82df0b5208fc00a85d1071e14dc2bb822c80c306940a88483021a057408b87b5015e032419e923b00c216840fa9541064e004404382490b5208a22d0c1010f6a2ab41d28ae115ee2a2453a94652399100e25d84b715c502be40b87b5034a04042d0807f0b66282408b815d021a1c3400883df00fe02bc06484c9067a16d488184028b6b0384114824b01be28ea2d0c1a502a2033408085a10906198455f8a3d144116ce1c880e0804b0f7c01245a1834a1ed408b815d01c20e4438685a903ea06940ae8151019a032419e85a1045116a6aad803b07a9168612581011412037c2418a152876291a0f2c1e500e1167e218859d8826514c20b4593884a1084732457f80fe120a2b8c00529a90f86059821107c2077a2b3c5730af200522abc67b09fd14ee2108e6a8a4f425c8a380e521a114962c985ae8a1f00bc962450d884238ca285c5ed0b9e16f40ef8451002913fe22985ec892b14ec7024451887a193218fc029087e1e72080c31f1c2204043da831f173a11441038e6b1d6a10841e944519d660c7e08087b5063e12ec25c8451048639a2228c1010f6a141c18fd50b02021ed42288b65063e13fc999822519b90c7e0808495040e11445b287b5063e13fe3f880371bf10c7e04881f5046a0c14999932f2a9a51840958661090650b4255956704ca) (q (ReplayFast.packedGroup 6 0xbe43c283c289630cb492c416f85e205ba257c33d004d105667d8cff001631020f8c1f114d10e2625d873c862f1c049d140d189ee0342174c68d007a51aa068c5f501a107ee0fd801085cf05ec38083890b824df215dc7030bf21b7415d42dd893e0bb2152c75d18bd07360fd844e829b0cb41958c5c82970c8418b82a682471ad417482e70ade0732050c68906b20ce418080a104ee545c20a814d05ba00540a582a70246004415281fb054112ae196832b1495128630e907a891f0cbc32c447f831a53b223ec32d049911be210841888a74cbc999954d095604ac598444f86b2470a118c0050461112e1968cbc882b0c0487d44078e02066a1fbc41f084229ca1fac42115b10bf625c82fc87c72f1c3f48b2287bb13445ce43d5977e1fa458e43c1865a0cbc64640b389be2a92017c02f016501d619d807483c319840f040c381862ad2018c59300610a86150857086df1bfc1b742058e0a08120ffc70303fd0b0e0a182c2877b0c1498d4155869205521dcc001020906ee37f81ba846f19f411b425b8e02096a050c35901410ede1a48dd2827f134409f43a3867e172436d4399868e0d2459a4397868e0d2c1a48b3887270d1c1a48b32814f1c040bd833b2746128436a85c1007a029ca7c437b8a762b6a1b4ce0b083e37e20eac68903a90c7e1a382d8863b04ac1ba430789a62d9217ec4190fd216b424c878c85b316b428b42bf868e2682146c28d15490af625d84ec856f2b5453585e715b50a367078df9249a31b20d7c1af00ab01540288454846307d4118421d995a4f7a10cc219043909fe13f8014800f001c95a425d8a2648aa0f1c1e32425072625c81c884a306240b4924a84932bd420f8acc847f034c06783b68463070c036832683cb07140f2406d84fe0714036421d8d820872117c49f27f908b6296916c83cb1a5c1754087875a021a0eec18902d2052c2ca40e5a0ea0774224913101ca43120eed0c101ca44aa038c07103ca420c0ee927284531aa43204221845e14cc114414d838605349d24219895e54d419341f981aa07e2059c011031202ca10bc4bb097233fa0fcc5e7173907c6212842119f507560ef8649047d072620f856c8347109470540dd81ba2d920cdc4db260d05b621b847d01064f920aac34b068a2d8209ec553090504c6212825c81fb016c35940f9898e41ea07bc09501ed037606a8cdc8187109472040af88421002031c39307a9015e19f805680b70cfc2b984530db5012616c80c300210006a85800080632b5420f8ac080530cac01c4023a64a138a000c00100462b5a013c6c103ea0dea007c33d0022062408b81708003000400793c3029213e401881c32355003e0008029001e1c0c34088230af600c40ac86b4801f0004014870304c20c7400785f104320cf41fa80e10d02136c0248481006210f401385750d59012619e81470286062482491432b1202cc0378015078a068c118402980021a040248029086210bc41181a502a200c2024c68109b60cf4a8b81191f161ed416980dd028e055c05781890942128c23e8049075600540fc805b02aa1c8a02dc0e100c602cc02d83c4809303741cb804881bb0c1408c8681090653fc01840499f16051c0ab80af03123f6c024402980021a0401488230062008c0d0812b154a100c06e83090f562b6499993270a6d037606e83b91465037617c82f714f5018e11082fc8053000434084db0d8200a426480c9034a0544108859c8053008c0008e8100522af2024c68109b61284251816d00c211f40a38143078a412401783a72a3100a61fd840314422acc26984e30fe61fec427872b05be1cf40b785a31b8e0bcc543402380020cf40118029098a04941cd811b078a02fc0b8404589a625b2014c00100461a0426d833d005201140a3814302a206240d28171085612840ac815708fa3ccc82486b5074e1c0c070826f205d0116014802300021a0426d833d08c2120c030848100624f9c21e843f002e01e403f84f901ba06940b881650a1a10ac1cc830505060114355955d23d24c148cb90972532002422581d50091011602287030d590116360820101f20114a2682170d5a0c9c1ae86f103e101160048547008a478c93b9191260207249814045808a018c8e98131279214f440590f481f31b04a03835d04dd018e84a929700c64c4206ec00100461a04241803100fe0ebc03c84db0052084403080dd02321b0419e81690b3a14342938703044e4fc409e40dd8d0210ac2188a090e061ac2014c02300021a0426d833d104600c40a1818902a205c40ac84a108fa00a41de86b2805300040118681104600c40a18189067a05440b8815909b6128423e80f90946055c0d283d90af615e42c980fd00320374817826f0e4600a404a40fd8286136c1e2802f0166511c07086fd02aa0944aad822881f349741e0950280631a0426d86c1067a01842408211015e10f421f818902e2045c008802f0166511c07086fd064e095c27c80f88053190c014803101fa039486690cf21964144852413d833608b2098d311261e4654980844f0a46191409e40fda126421c84a9051207100c683c80e5218500a686e9145225e0e8c89c4023aa16008c01880290342000426584db0d8204c4064831f03120924241882300f237cc07e816902c903f617883090f661ea428380fc84931b0426d84cb0052) (ReplayFast.packedGroup 6 0x10cc08381f107720832083c81707020f740838b9c841b0d1c5cd91a5162907c625d84b7174d041e0c2832d1629036e021811d01b6041c269800103e230c40da8a4f1546110455741f180020c141a9824301ea48d40da8a4f1546102c5584107823a010c08380da836b109420041078002040419d861f077a4d2c91f410189a6116207ac6ff28a9036e0008a1f162252145b384b70afa2dcc7408b7101af0c1c1da405d897612dc74a4043823a0414000826d1732010c02e85db0e224b4c12c80d52252036c944926b0cf20834200405d8232090c22a80b500620d4c26980010a3247dc0da8aa48087046419c81051f1613249a581710182031c1e281010e22010c48c9537080a030c96540438e2247648c0805d020a0004021841d041a2aec411809b075a05941eb822d07a1010e07a80b506a614649658403080a011495c80d70086041c3a5888f07d9040600081f1041a10749a58339023213240b880c1078a3e2c0638abb053a208c1d6816502020f5a106c4d3294a109499987ab1c52142465a41f184860ce408c84c902e202d41a984d30002146455281b5096e2b820dad0e7065a29720bdc2e3144904865d18425144d047666080938126048408e817b066e046416484bb077204640d28ccf0f1604d453c845f1a0105ee08e8d0b012604840bd83971672134419784bb060a286409c81b482f72c9c18280010d0e52a208ecd0b012604840bd8cdd023a07fc0f0cd0309120ee208ec3b906920cbc26984bb09120784869811d03e2335c09c8a6283e30d24123875c83c30834536417b82f62ccc593832f00022cbc26786590f6a2ca2090cd0b1d9a342c049812103c207c466e8d0f060a182c1a4831283e333741a484bb048a1b1c386834904da119c226811923010786685809302420c145938b39072e12ec5938b0b234a06d61898b32824304840da81e103fe0d2425d83d3043e10741fb859903e2523406142a38e0609dc341835b0245091662191a51a29078618281e10e0602b408284890dd633c20f0c121036a0d2419784d309760f4c1b3821f083a0fdc3d5859903e24ccc993812b06ea07840828a6f0912083609c8d1483c30c1434084830d66084403084170822539ca5d41b589a630fc0da8cdf03fe33941da8a64836b30fc2698a65076a339438180ad03671224082412196162c9c090817b8e0602b4082848903fe2cb2090c4bb09d22ccc12291a5099e0d140d98b2e817b0d2487240ad860a5152001c0030d65024e04980ad066e342c2b4827902420b241698a0b1f62110c1828207034a49ac6748a7717b2336467f82d5017e13ac17b8421017205ec95483c71c3902b604980011a16081c69040939a1602b405e9437290a0414049936f03fe33643c58d30812750dc02c8cd90eba4ccc3d584ec80b30c14689827b290a50dc19c8fb1141601642ae954b0a22024c79a9254817b2c9c59b8b0b0676157412185b116720e5c5978b25245e1fe2056cd0b054602b49b78d0c815b09b408c8339060a02f468c8cdf015a29b468a850708aa3a0413487ab084a187c2048d1b19a2552495440bd84da046418284b7036a312c61f8a4918923a041348425189a30f4990878b03ee19840f08105025602f20dac4b704da0464182834d077a115474082690bda062c05a8599208a08343c187850f5a126c0da834f2a922684675434d89a633a453b8d2d06920cb409c42a3964e2cdc5858b2d096e4dbc74084e900662ce20d9c1b3164902b62848c42813f0c041a6404f85fe09dc19d811908aa2044151804f015a027a283ccdf14da33d42498c4289e7136c26e44ed99d2142462544e994321094599449b8936332a273c13503ed126e2848c3c88f3192c141446d8842151222ec4251ae90c0638093a8823b0c04341811c88b32a947058e0f076a31b2229d4891be1112e2448dec883712246c0440b89a2179c2d38616869b0cec1a64361898e174c83d4209865a08221a6d3a92a5e1c3a18bc4251a110c5657b8a5d063e2b22174c34b09760af4244842105d10c4e26884bb179e145c90d851d0f564cbc37393990b1619842a186450bde395c40d892107750ba619784cf06ce2f3c28b87ab265e147494e86e70cc60d8216dc32f08950b3e38284c727450a6e2688345065e12ec9c7953f09ce4c4c28e87ab0b164cbc9cc86450cd60b3a13ec275069a560c20d41c18982070212ac35b0d060c0c0fec1412ad5006e00d8017029d06360c68b1a83971bec253849f08b105ee958925309d23e340e592832796529c040882f254e14e495990652392448423693d2822309f40889148807b1c040bd80d1007906360c68b0080f71bfcab2855d05b60c5418987e10b7601ec00a86f70a9e1ab20ccc4fd098e1afc04a956f08721bbc30f840b08b903e60f58478811f131c14d81fd011d03de12a80f90b9a066407b42558d1603dc2e680f8835f0d04265922d035d0606983849f0dad00f60bd870105b617040c0803c814f1c0412a80a685af1c0418b93850d260ba214bc34b052d08de16b8452839f1bfc11b411d86b64cb40e786d10df9043e087811d002111e6999849a86df1bfca3583050b7a0dbc358423788f21a0c99c8303094e127c2fe85fb046e00544f986d289bf211c2844181811e14820bfc17f03020b2a0cfc19f00211376381847889b30d1c28243c381d6))))) (q (q (q (ReplayFast.packedGroup 6 0x33424b954101723912010cf8b09a60d2408c83d3065e054c1c4841d06ce16643d59333264e05dc09580cd092e13249a5954102c6004486c8079082208bc66a401ba92628b2003ce0d000e0bfc0af83390102006c7c58021173211541788eb3009a090c749404d89a612dc18487ab0f6604fc3d484e315ae390c026849680a30f2c138402188aa03dc053802124f209c41ae838103f60c8402882aa8037001c04084cb02be115417f81050132006c9d4954b00ea1c3c318831b06420f0204cc45505fe02640a58e0d05e204140a783bf0eb9053e2448dc081330d74180954b00ea09c422d832104f6014c2078531251202620a5c10501d312245c84081800e020407482f105fe052c0a7819b1b4a1e2c717419b86121eac999875d264e37940b08de282970bfc0a5814faa160db20a5cbc516de2d742788bc281d3001c04082ff05e208d45cc80e901f712ec25b8ec681d3383456b870b01d23acc1388eb11b92271c305829a81bf12ec25b813c8103001c0af808101be131499d40df80ba383400382f11732057c1a480df0e2209c4074832906ca460456787ad089a213ca578af681d3134c184831120e61ecc0748bf281bf001c178808117320d2426984db06ba1b0419c815f05fe17e417686610d161a4406f8a9b15760ca41298365062210743d580cd0f2a165c19380fb0aee0f644008e7c81bf0d24269830906221eac3d687b3019a1e5442787a909c603a406f94af1d61037e7498dc9089a11242cb94bd2069020600382ff05e20db45cc80811c19020e09a83b681030c244238dc880e31224749400781060464003931f000e11542c28321063605940388243058607641f184cb0102052c1e086370c76189c1e383d11576396c01b8e3881030204041c14b05ea001a040c119000e4c7c0b2807104860f8c19c84550996161405d910706360c84a8686370c760f64601407187c60ce41e5807080373b2476c84890f16373a003c6870672052c385811902ca006c1388071028e306c003917b09ee15540f181ab00a20c4a038c2a7063609e40cd401b8d0e052c385811902ca006c0a38c1b06720204a36831b0642037c038942d22f6020c2aa8abb29820aa2038c34d00e1020e08c942d22f613dc2aa83a90552539c9a588012a22020a06fc24b19c6037a041c4970a4d020600382a706360a9c8bd83210bee097a00dc11902ca052c38586870672006c153831b064209e40cd814f0102020c1fb80df0c4618a4a558c02821f09dc91181cd021d052e1f6814b06ba046422a84cb02ca1614190827b04f20f5c1c2827107ee029c0a7419b829e0a9c69580810f41052e0a583ed06ba1c4408c8165228204ac0cd8071273a02048bd855b29d1066e12284e5051620b40fb8bea829717e41ae83ed067204640a5816507420c8413c83f7029e136c0cd82ed0c6e18ec23d939d29560dd4066927902e2132425a8abb1be644ec4ff8b7c87ef34acaa143ed84ee488c19c86c1039a043c1534313a6960c4a1f1c27707410f5e03e8385812a368c83d425fa99e097c27b8ce307090f463fd872b07a2516c6f943d1969e31842848d9a878f0f3caa8879a8783128403e43a983564c6a1d0c339054d0b7616e817082970ce42fc835d05920aa40a583a1299e338c870438184e24f7a145cc3917ea30d41458bd086eb543413185f904e10d3e2868aba869b188c13143138bb600c42178271262e377412c41f983563cd40fc86b285c7486c14d95490f550b862128ad8859f0ed4549429d82aa2682146c4cf084509b612581c305c108a6353822883c74b340f19072848b45c460c41fb83f64f7a06fc0711e6a037a10fc42515b507e627d84f70d4504f6765878b1ba1002e5d1800b162d04265ad800b161d03d61a382bf02c236b206dce1328fe386201fc4b9007e108451640ad977e28bc2be8bc6808707ac216800a800704140568003023a036c08480f5008612e40578205077204f20efcafb0476298209ecad902522952021c043040a000436c87ad0f66213c3d487af006e0f8a084c20500020a3207acdf91702081426983b907820b0456040db81b6042407a811c821302b408e80db1bfe000455683a918e9036e08e8003015a2dbc06d800117160c7c58f40db9786090c053800109520d1c1ee8a2d163e0cb424b90e6815b041406d934b09920ce4056811d1f160c1408c8171016a03041e28165011202e40768ab481b73834056811d0772036a07ac00101b7134c56b8203193102b60828003173204749a584c906722d9416780010db21eac9978f8b060a04640b880c1018e0f140b280790136120c330868127322dfa021c7030159000e0828043023a000c70580db01ea042409e40f5840e09b4217803101c203d4891413d971212e40008a2b163a1084926832d267e2efc7408bc081b7047402180031c162e5c06d810989a60d1c00080f502ee4ccc3d582bf21da32da07ac10915a9036e19c861f0b9a16ec0ef9517002a0c14161813d0d65000e021811d01b6000c000948503f20d1c07a803100ba100410f422d87c62e3a106d467170107e607a8ced00020832083c41f170103d618280f50c0a081c13680e1085e00c4964912303f20ada001c107068e0c14219800300ba06d41dc805d043d000ea8b833b098e187c36b85cd0b76077c0018014843f29548d28ad8820f) (ReplayFast.packedGroup 6 0x1e2ca448c6281eb37b43a68e1280ef2b8c57280f5154d01d60108285000e000c049811908aa3a042f68269016a01c42cc848900ea160c03b40819cde46fc73a4077840a368203ac46102c60552010c285000e024c03a8077010249ac05a8b1f178628b40f587ef00860082040c0752a9616641428077000e024c93580b5163e160c5b74077850a001c001807700ea133c049926b016a06040d5804301020bec18a8abb00562bc2040caad0102066a0d5ce2d04062bda0c0ccbb18ea0bec52e409f94be31dc64682c10a3210949a9802b196d01de03a954b0b320a14003809324d602d403b84b9015e2ab42c18a5c80ef01d493580b52a9616641428007012601dc2c18dff291237ca03bc07524d602d41428007012629746458519013e01da090c1812176080c2014075850a001c03a800308c23b6203ac285000e000c2678461012601d410a8203070d040615f8787041100865c58bbd00562df2003c0211d9a001a06bc10509a6030c06b84e30976040464d85090f564ccc07bc75d1b95035e08287f10ff64ccc395875d01ae142463240d7820a1d746e384d3035603da061c031140a030a060c75d1b49026600290a280ef32d42128a5c80e34dbc02c4051868a2d7a010c021000e07cc11b80c101ae01c40828489174e2d5402884f1175101c60608121065a035c010800703e607c411b8119013201dc03881b30f5a288c42787ae83670a743d6884f027a00cc116413d88422e02090c0d70182008400381f316422c5c0d98237161e22743058119046a0264591829b05ee2bf206bc0c10042001c0f981f1046e046406b813d020a133c08484890242138a084c7f30ff6213c39589a1068a04245af413d82320084003823703e6030406b81f1060a02640fd8031053a1eb43d9884f0f52138c268822c81af2c8450b8b0f163a10941a2828921d22c8c04c8b18818300840608b67143e035c2448b6881af008400381f316e22c44183807708de2d8a060c021000e07cc5888b71143e035c5b640a18e064c1a010c02101420304082800726de08dc09e84bb096e092c85d413d800e00841828119067204f438185f9289e4c1c33f849f02e216142c0924109d64c6a09ec25f000e08dc010936f060a030408280a1047e04f49a581f92635097e0108007046e0c14060810502320ce41228703260e127c0b885850642367c2fc8703060a04d40fb80b3248216dc1bf413d89a6122409e8db508de2a5211fc23f0eb9091610284891b4108163c584891c3103060108007040a030403b86788183001c11b8021040a0304050824500ee097c54e823b152101dea8b8237060a3e2c08c833909920a9c0b8831b0642031c0a38d2b02ca01dca5a425f848a02840608007023202640108205060a0cb4269825f05622b6456784b1295e28e4226844905ee177498d425f95f62b341bd8418848b028406080070232026411b8305065a0d24269850921ce09343d5933302ee033412f82451b65097e08c9333264e04ac0b28f8b2696550400880b900f204fc723424581820284196824d0232001c04c8021040a182c11a837b131e0b8c734423fa6661eac14e40c18142001c5528021040a0c147c584d302320ce411f84c902e237ac06380c10172540211fce0f08de37e2050c0a1020a122464840a1846e319408c802101423e2c0038305013231b4a8b8339047e4d2c26482a702e20c6c19080c1018e0f1469581652a4a01de03b82630c4e4904020423f8c1608d4122823f04be32345e5891105ee0a6a11fc7f10ff608fca66425f806e2952122c2db14c20934647423f85ee55245e940a180424dbc0034021800e08dc050823f03e604140108245097612dc125c4df1ba109161a484d30912037c26f8dc681bf0cb48d2813915c5008600381f3047e08dc050810501be0d242698181091200846518559193d037e12280df0692122409e91a51b8e1e2c76242458692134c0c08163048508de08c83390591028611f800703e60c1405081fb0cf208da0fdcf8b02320ce49a584c9054e05c413881fa846f0cb4117c03104a5028611f800703e6046404c80a11f160d2418284d3067206041388243046e1fc4271822f0061090e16d8a61027232e211fc00703e60402117d34b09920a9c0b881fb86360c8406080c7078a54940b241f38232132c22a83bd283a41ea0f6c32d0692134c09c824d1d05078e3ae8d9e83570b3c6d3419b9c5238b41da8aac832b12ec25b8eca830312ec25b8ca282c712243c58c6682ab32942448caa82a731bc2448c70829f521c63c414b974612245d640fb8e02060206cd32f28c21af40338167056a04b433281ed01b21d0c1ed83b3077612741c18195088a14a207bc2a518e1008652b8a5d09120c14568802114a1029e35e81be81330c14a8b8681074e0254a9e86b280e305541b3405187de03a41b64021aa2e1a041d394f50129001e00380210d7e0cec038811908aa058c15390a706360c8402894b480eb01d4654407184ee0bfc03840819be600ac716846f1bfd01d62448ca0804300847064071821e0a9a026c23f03e500860038119009a0084516834909a60ca40038a5d15760d9c3d5933302ee033410a8f8b01725504564823b15b1008608c8007004201360b1949e80432e64003807106da03ec7c584d30692008465d832d0a12094c3d5933302ee)) (q (ReplayFast.packedGroup 6 0x4ccc997810502023aca0b6ceab018700ac72140a79dca00ac72d409d95ae00d6084834909a60cb40038035013a142416087ab0f5a4ccc42793270256029c02384bb076a0f4c28b841d0b3205b408d839b030e04143ae80c30bae36a20b6d327025613240b6810509b61a042408211087e105c06388231aa2473471d416d8eba122409fcd031d22489c6e0404789a60d240bb80cd264e04ac160813f073604143ae8d0d1b9655042eb830302221a0c0238010827f134c1608349027e041402e8d0d02720fbc756413f89123a52053c1090692027400380a7020a04fc233950b02da004e1a485170b56059c19685090f561aec0bf846709a60ed4999817701a64c9c99782c1273212441718645002505b674b86551af504fe05381052a16029c0828109013a00d400384d3069214243d5933302ee034c06780cd264e04ac997832d05823ad46bc805d1d2a273c686939900665504330841d1c8a0844089801103de372a053c10909a60d2404e85090f564ccc99387ad109e0cb41608035014e04fc25d90e9083a05840c38e46827f4ccc269834902ee0334993812b265e046c3ae81011cba379c69881150606550423a40a78212142424487ab26664c9c01a8e9502c23a5a04ec0a70d8204fc26d868103220e6c21b816d028602720c8c109000e00d456c8a810692119c32a8ace827f042400380a7020a1224567813f0056175c6a88485152504fe084803515b204142448acf023603ce06183d281b3020c54e40d789122b8a053c035014e041406b950b000e100c56c90a9159e195454040d7814e041401a8afb01ae542c57240d7800e2a34084834905a1029e0848adb011b0d244d08067823e1eaa01ac109000e06bc0fc80d909a60d2428487ab266605dc06780cd264e019c3d887290e921eb43c2932f065a0b04288826b02ce07ec08280d71ade029c74b8d031d224e64248813f2a8210942f285e303260eb42468069018e1f7c3f180b501e604340c183b3101e0e2c0788191011a00d49e2915a832710c415c80091b8206440c9837081af134c1a485090f564ccc0bb80cf019a4c9c033812b0f661ea4997832d058212dc12981391c82107418b845d137e3abcaa093990cc20844089801101ae07be15a81ef003907ee24481011d2d07e61a086ff2ac503662888acf03f20414161826b021212dc1a484d302ce0cb41f289a104a61eac395841d156a4ccc997932702ee03340fd86bd273212440bf8661056e150c56a8211046a550430785e30c22044c06c8011152507ee10f8af483f31444135810909a60cb428487ab26661d742448a9515be2b94181818503ce29b2084c109173107ce0198bc48213042413581c1172200ac5bb41cf8bae2c920e0c007096e2cfc5cd865509de119c8548b53068e2e749138b2a821304245cc41b782362464207845483371fec395819b061106ce25b82ee83370be45824109944a05ec0cd81b302122e6c15e81b70d82136c5c88919073642f41ca83df078906de1ee83b517810426512819b036605ec1468105036e12ec15e83b521d2138c5e0839317461fcc084811b109e0444181868307121d9c2cc80c72ae906de5cd81b38a222e420cdc00703362cfc5cd91cd0357216439582cd15fd066e0bd832d096e4cfc7408b9c8317542c082414186ae0d4c6754111828204420c0c39906cd058e5a28b4b0b3604720aac85f0eb6040207ac34501ea0e4a0a9c11f1099053e181814502c9052e341801082430cac05e411fa6664cbc080c1b72a99020e1798082814f029c4f640f5977a2efc0e78b5a80230c0c3b3835903fa004204ec4c109660f7c0e040478982006400b811f072a07040b284ad008e0274218841281af138c2128dc6815f1174540409f94da01de6218cf508de3462038c4211cbd01ae1a585c280871fe41b583e880431224710400b884a2952003c00b096e12ec25a807700420a14003809317364e8c3828043023211541de8059016a062c0808b668087016458b400b813e01dc1428021060a001c00184cf0126002c740848900d63ec493581ff031602d40808b7100862db2035ca2716f22e9c1da874d1745002e142800700ee027c01083050006024c03584891d9a002c5b38ba916f22e9c94e857b056501ae04f807700420a140038003012601c408c8455077a02d40c5810109122d9a005c4610912052c5d48ba7001616942f38355066a01aa04fc07700420a140038003099e024c50b8b11068e027c5918e8116420cbc09c8489163a07fc58b409f850a001c04980771622285c01080030afa2c74174936f164101de0108285000e000c267809300ea0ce408c8077096a12ec25c8171024202d47d89437013e062c080814f155e07fc28c84251c5501de03b80af050a046403a8021000e000c23080d7050a000c244809306a60c1426780f5065a0afc06f82c10f562b7c99982a30eba2a5207ac489154e06d407a4077815e0a1408c833900ea0084003800301263b3403b414f9c621e2c6d340778912133c03b90d526661eac15f82c9048902be0578285000e000c244811900ea00842308093029e035ea1b81ff01ad053e0a98ca305f6295a057c285000e000c244802108c2024c0578155286e053c17d8a610f1629320aac15502a6069c52b40af850a001c001848900ea00840498ca314be32f46409437015e) (q (ReplayFast.packedGroup 6 0x3e606180f30056011c04f811b06ba03d438185f90395036606c8a8a81eb11f425c832d047208ec57940f3820a030c1a484d30056011c04f832d001603cc1b387ab26661d7407a85d7199a0b0454840f5865a0d241b387ad109e134c0038415058207ac53f8acb04b2082a079c0c30056011c04f811b001603cc05084a7271503ce0798e68818700ac02380bb013e2e6ca498a248177002c5c0409f86821572023c1050016011c04f80bb09120854a498ec6808f030c023809f0056002c0ad84b903da0852061c09f001639e400580bb891239c204fc047005602ec082832d09a6002c74080c30912027c160812901ad030e00380c309720cb411c8235091203d4381944f0cc20b1c09f40f589720cb411c8ec329262b7a065c4891b05030e2448d6e817704140058052808f011c76c409d857e28b459a8b5d1342124c17380f4808f002c0158047020a002c25484cf1d020274210808c813b138c20c87f3145e2e9c427849303820f5203dc489174501ae19684e321ce1fcc18683470f0a083c05b8a18808f196c5c2402b801600ac08280470a121eac08f800b008e0cb41268e6a808f01ac023834b13421ecc3d481d0808f2e3c25c804680d701ac1a589a10f561ec43d9932f0e521ea43fc9399006e19845a88b7506060e3c9b78b890d6610940c1406b971e524c2498bc726de2f02029c4891cbd011e21081f2806b12245d4402ba95a001c082802b00d600d457c811f15121eac1668a42806b01ac003805300f600d40238a8b023e1eac1668a44806b002c01a800714fe21e40cb8aca80f7002c0ef8acc80a7046c196800b06824dbc86d845508b6166405a853100a6160c2ec80cb2512164403d878b013a12e411c8a7315320d64138936a813b29a4548850903d21eaa03dc32d159a01ec57a406b8016288c518834b145a01ac9b782d9145d01ae515806b28cd00ae10a810500160234015809d014e011c06b40a789122b9204ec489158500ae196808d001647dc015823909124dbc56f408d8912289a03dc4b90471011e0a987e8806b019c15f402b8912023473a400b801631b4023800b00f6029c015950b006a136c0038e051c1e38345b28d47066a1c0c26e80a1239a09846cf8cdd01ba21341a180f8805701ec005802b013a041203dc00b00f60c1c22c408fa1761b3432a8e1280f7002c02380699d023832023c00b18da002c023802b0176001c0059323008e2a94034808f16ca42ec271841d1c1a42ec0b3860b07ca384435e83571bd6351c7078e05239a19544269333265e52940bb954d28c2491c66e80cd019e04ac33085432a82084403d81130f4e00442238d9f2a9245e205dc00b008e00ac05d8104805700ac6f540bb801602762448e04811f2a94305932307ca1fc43f99333265e38445b294a5280a518492380cf0a8601ec047950b265e4cccaa6946102ce1af4082846b0f4a12ec707408f909e12546a3407b8b1a17bc3c0882080d3011c1358068808f011c034c00b1c19011e023800b2646002c22c4047806a002c99180471c161444212854b09c5011e0058e0b0fe24ccc02380350016001c7089405019e034c06e87f1265e518492385e30a864cccaa687f30f2214440f48e051a8e25846cf833104ea04b4aa4866506ee0a4c2268294808f002c5b24035954a002e01a8c99001600d404e80070016023c03d8c5b00d2030c2698349006a02ec3d59333008e12ec09c8c96818700d458a408f801600d4047809d805631f2047c035001601a4288808f0692134c04e87ab26664cbc06184bb048604040c540c3806a002c2888c9a813b0d2405d408f800e316c5918b2109a20d2c25d8139163a00ac5894069806a2952005c035001601a464c8b15011e027413580c2811f001c3fd872b02120d2404741098fe6213c0038b0d162e47345908e81163d01a601a8c99006a2c5403480c3800e316c1a483670f5a213c0848c9a80d309ac01a800b00d22c5404ec4d305ca0e746484069801600d43f887fb0e5601a404e80c2821331548e68c90813b00d464c826b0139030e1a487fb0e5602ee0038c5b06cd027601a8007013a0fa462e9549061102769998225006a001c836832b029a313c0f4811c811f3b8c62a40698fe6213c0038b0d162e2c8c58f832b096e4734268834b02722c841358b1c801700d40038a171496295c2698349096e023c53080690912138c0828a5d0016296c13584f314be10d4526408f94ae12dc26980071496023c2718a5d013a154452f409d84d6002c52d408f869201a600384ab21c900d6196810909a60d2401a8069013a142416087ab266602ec04784bb234a05b2047ceb102360d0412784fd020a1d746e48d0b1c860d6c0cc808f292e4e5205dc1090a121eb44278035000e02ec6bb91cd1d2502ee0848069013a14243d987a9006a3ac41a0853f1d263aac21281b2814f0d0429f4069806a04241a480690976469456b85090f564ccc99380bb2a1604140b080a6817714243d59333264e02ec23080131d6502ee08281611d9101a601a8109099205fc0348eb1068206dc9be80c30e1d01a6084809d0a121eac9999327025600d40bf932f1d664e6433082110212134c1a485090f564ccc0bb80cd0f661ea419682c1006a13247498eb11a1612dc0d983412a8204e4721841d1d56208c2e3806901761c720bfc5090f56) (ReplayFast.packedGroup 6 0xd2424484bb099e0cac09c8ace80bb0134082808f025a133c01d8bb11d5a017406ec2e10281023e267803b0656037433c814d091203cc1a4808f1d2105360188ead099e19e45cd814189c61fec395832b069204e43048a4481bb3a04026408f865604e41b98ac280ef0364517403b8146050403b8105011e1314026809f0016046c1d2833d022a04940b880b309c602fc3f8933300760aec0a58b6d0eba371a01dc0770166002c08a84e30fe6213c3f89333009a0a14070816d154a175c38180dd029a437c19986cd0522116c01d9108828301dc04784c5009a027c142800b02360e9419e8115024a05c40b080bf02820276257814b013a4e2a0b6caab16da33940548400828305041b98b63036a336a0b0caaf06e62a8a047c0a3009a3a04082815b060e023c85d800b067a06940648a09022e04340a881610722068c27187f10fe64ccc42784891c2e2d9c19986cf0eba16646d0935b0d0609b41754161820a056c026816100d61c0c375844a82c342ec2448b67036a337a0adc489154d023e00582852176028c03b81530fe6213c16f84f5020a01340598e0f066612241b9808f16ce0aec2008cde82a7028c082848909c62a9c2108dfa829b387c5b8414196e206d4674412d86fa002a026c12d02560134706800b00ca050425c8e6682834c9405181050656008c129819a825b04b4026813f902e002a096c04d025a002c0328eaa825b028c30593251c1a0cac2b282531db104ae1d2800a8147000400540518692014201ec349007901360058001020a3ac41998489014604ac096804d027e39c41268ba4827f01340058eb1066600040828489014604ac096833d0976046c9cd81230e22008c11987f30ff610bc427872b232e1b341478308824707d41ae8122809b002c75883330002041424480a3025604b419e84af06ba133c5648ae1145a0dcc9cd808315e202fc54d85f9009904b626784bb074a0e445708ba51d820d2409c412b867a07d41ae8001020a12242678e15074a4e6c6ff83731c52048e2fc826500f9028e0918eb10016000408284890732028c1d28ad71a1604a617d830f1715028e68b80a315c1048e0058001020a122470a8aad19ce0e94090cdff05322dba026c04d0201045661883a52175008e267802282270ee4005410f81aa2a0203cc599065a4d5a025c4b9096e3582012c57b0852012c1c68115079e01e406390f1004a1eda084c42508422e22083c4211b650406132858681ff1a0435a40fb87ea39a2065c6dd0be2032c181868306b6489c0ce81230aea09fa07cce130912386a07acb330cb22ca2079cb830cb22e8a01cc107007103ae19591e4805b12ec01640e38b460bcc8d440df85fe043a02cc20700b101c60388ace809b070c02640d186920502065c50101a1030e33d8450817b047466240bb8402002a001c2850005027607f847881270a14049406d86420872026c26500d900ae999816706ae501402682ca8037050c0a482828027032c6c5400b802638340098c6d0026002c00d802b0166106417e84d3016e287a015c02b0026383a03bc4cf1c0d01ae2448e128067057c22a402b8682132c01585990db500ae0098e812646006c25c802b000e2a9421084e30fe61e146a380eb17e100ae05b8aa48037002c6fc80138066006c2698013097200ac090806a806700cc009800b191500ce00d84d30026002c64184b9006601ae271842114a900fe08f901c8067001c0198c5b007d00ce01984b90036134c009936f00d6519c271842114b501ae015832b007f02f400d403380660414a85800b0026294c015832b00360d242698c8526de12dc09c8c888067004c005801b09a600ac1958a53058231047408c8f0692020c631901d26de07a2015c013000e315200dcb150027006c009847d15ae004c00d847d005600cc3d6884f0fd22b62019c509003500ae9b7847d09720cb411c8ad48037004c035801b000e00ac009806b168e0d0426584b9144a02dc210803300ee02743d687b30faa1ea4271849907f216649be8701007d027619682cd0302101c584407780262894210800700d62d1c0d7800b08fe01da035c01300d6027405d82cd142a524c58340bb8f5a213c3f48b9a813b3a04009806b013a0c243d987a9144a00dc5ce409d85f24dbc03bca1509262c0a035c007167d011e17c82f317d9004e015950b000e002c0238b81002635a42848e710f5a01ac0718e888027011c005867900562e041a484d308c20cb404e8e731586037c16080131cde01dc1f78e74813b001c005802b008e2e0404e800b008e2e041a482d11cd102761a484d308c20cb46b58a7f234a0b040098d67023a0fbc6b6406b8caa3a22023c0f30056542c00580bb26de0cb4281822e805700ac07a80c3008e11f411d8af6808f00ac07a80c30037006c5e1403d868e2cda015c0f50972030c023802b065a001c082806b047211f454484cf065a020c54d803d15e101ae0238105099e046c22a80b5068203d425c80c3098a00ac0038b47013a040407d8701263a16642c1806b0842286204ec6c7055e00f407c87fb0e56027207dc34101f6040619680f90fe61fec3c2872b13420fa41868a1d08ee2d6a07cc4cf28ce2ef207ac0c301e7002c73340c3820a030c079847d0692134c0158047013e0cb400380f901ea175c06c85ad063e4e3c08e82f314c5)))) (q (q (ReplayFast.packedGroup 6 0xfc4073405d844a1d8443180d50532134c009804f29ae28f47428e770cc219b4244800b1b723a0c0408e370606130c29080fc809f08943af874901aa0a640098e8b1d0e06d4212800b094a03bc19f804e80a3004c5668a8d06e62bd2014c0a315a2134c009802914f229cc5349467008f047c3f84029805a134c0098029159a29fc1cf8ac68053028c56884d3097200a40e48a87023e1eac0758a408053004c5468249005100ee0098af915e20724564402d80262ac45558aa303922992009c03b000e0cdc00986c1005a0d742fc81b90b8a07d413281010b7201f409d84e10abe0a8416e402d8076001c3da802d023a011c1a3803b000e0ee4028805d05f600e4874405d808e014419784bb005a04741a3803b000e0ee4267805d0072439a02ec05d008e0144197803b000e0ee4009806903fe12245674069800e0ee42678a9b026a0edc17b8a4280bb004c01d82ff05462b5a028c02d023a011c01d80070026014402e806900e24a545cd407180ca2f0a034c03b000e0ee40098299044a4ccc3d5848900e24a5403440719d120c04738405d80a200b408e803b00260b5c17f805d05462f0a02ec03b00260b5c07d829908023a240ff867880a300ec00383b90026014494a81ff01ad014657b803b000e000400981bb06020852023c03b000e1ed4016811d0076001c1dc84cf0026011c02884bb009a07fc0a987f1266601741128b6480bb31cc50f4051805a047401d80070026013494a8b71155e0a64700404d82422ab2023c02d023a00ec003801305ae04540598aa508022d9201dc03b0016004c15d83b9005a0cf4091939b083500f619e818926b500ee005803d005a047401d8047005a2cfc17d8d78807b0194009c071009a1b04009803d000e0d749a4805d0772133c6e380510f6a00c427184b909763a12038c03d000e0dbc02686c100260d749a4805d0772371c02887b5004612e474140518ff61cac3f893330eba2db4a2d8b02809b01c40268013007a0144360800706ba4d2402e83b9099e07d419b87b5023252e401882d3012a01d427184b50cf205c47d8821b00f901d63f887f30ff64ccc427872b00ea0d143ae945b21d22c1a03ac07516a2121c5af407587a6372a026c07100a21b04009803d000e0d749a4805d07721ed4267803100ea519c026802280eb1fc43fd93330e560c2441683d301ed01c601e800706de0144360801306ba4d2402e80070772133c3da807128ce399a038c00707721fc43fd93330e5637243ae919e80bb0cdc17f81cd01be09dc8519223033d014601e80070772133c00986c10f6a2114028811506d2138c3f8933303c62d92028c03d000e004c36088450f6a0ee41b78051097237fa028c0230fe24ccc0608b6e807b00f40168b3e80972cf42478b48807b00f401d802d015e0f4c6bc403d9d0200b46bb403b805a351a009c02d0076004c00583b9007a012c3da802d0076004c08e800b077200f40288347021243a45cd4051899e0d1c51784bb065e05ec873403d805a004c005803d06de2cfa009c03d005a047401d834709a6002c028801300ba0bec160822501aa0a64185875f26661e3c3d5823d03620a1c3da80699b7a516c604405d8016004c3da8013066e01441dc803d005a047401d905b00d22b1c57986bb09a6059c1a3805d21da145c3d5872b07ce4ccc24e846302e901a682d834700ba107c56582470eba122454894f31585017626983d309c61fc4999875d02ea0c7454e401380a2000401d802d023a2a0417d82991ad60e940094051807a00b408e86ff06fa0384018842f228e0dbc087404b823a0d1c50d8b4908e62d1201ecb99005a047401d800b007a012c3da8a8905f6365a025c00b0772012c01184b9009b12ec744404b823a002c1dc87f10ff64ccc39590d521da2bda01ec04b005a00f46bb404b807600b402684b91d060474005833f09a60d1c025821301aa0c4417881270ac9012e25c84d314fe012c06a84250916013e05a939a809b002c1dc8023005a04743f8933300160ee486a80470fe24ccc1dc875d21aa013c54d4047805a2a0201dc069001604545b2803b02261184016811d154a06d46a6845301f100ee0168069023a30c40b681b500762aba01ec7b500e900ee016811d037a2a9201cc13d144900b6005803d097600e4016803b065601341d282bb0772133c0238051027a138c3fd872b07d20f340e74051944a011e1dc84cf009a00e401e803b0656020c02382fb0576175c6674047809a00e401d85d70772133c1958083152500f60058039009a00b404f803b06560e9415d83b9007a133c0238ced145e0a7c5c64047899e01341958285008e0b0468640478bae036201cc00b009a00b401d832b050a000419e83a5024a04142678031007212ec27187fb0e56011c1e6939b01ea02fc04e404780620f4a01cc02d067a000408284cf074a0494026809f00760cac0238bbf19da28bc01c813927362cdc02880bf0295011e756856301b900b6051800b009a00ec02e8703020a133c1e482bb01c200b40d280c902be05740658047091201c45138b5505e63732038c489099e0cac0418d0305f62a52023c32b050a01dc0238dcc805b013415d83c9099e0cac33c808f091201c427187fb0e5600b41e68b2c811f01341e4867905760cac07d803d21cd0176082805d09122e442448e910076) (q (ReplayFast.packedGroup 6 0x3502029c349099e004c195851b01063782028c013046e35ec28d8eae809b09940fa835907fa04040e2823100de08aa00fc0131c21005656b80030016044c00a804d00a2014c1a5801f143628bc3da809109762874336803927b9007e02880030016044c00a8053069601340fa833d0002004c3c5805d02564e6c092809d20b60a240088dc714f6099418282d50ad2007c72b831b04f63b7c055405d822601443c580030016005402e809109122a5202ec4891505014e53e8a1f01221e2c5474051809a000c00580150226004c5468afb14621ed404884bb153e04d41bd81f6809b002c00a8207150100560268015022601441a5804300a604ac82d8011143a000c08980510656133c00a8285009a0d2c029812b20b6004403b86bd046a059c0aa81bf032d0046005833d273602fc092811b0256131400181f506b20444008800f0cc2053c9ee9525013609941fd405382260234089834b06561af4001823502ce05540df819701ae044a028c04d0016044c0ad8093143d013600a82850226133c001800b03ea0cf40098afb14620ccc2448ae5098a04ac08d939b1562014405f808304ca2a7c1ac8111001e00c6a92814e802b0a14001800b067a044c1e484cb00ae205c0268aa5008600c408d939b024a436c22d80bf271616f4a26822310a610ec21c80150ace02e400781c7029e152451a40318016205c8fb804d065600c499f404d80262ac45188249084e2b3201dc4d10696146a014c03700a5000e014800300762cdc00583b909122cb450c8013167204ac5938b2908420af2001c06906aa0174014800300160ee403884bb00ea04ac026807b00720af203dc00b067a4e6c05a811b02560d545b18421006e4f743fa866d0e922d34078811101120252026c129009901d600580e9077101c60058b9b07922e62034c05d0052004c00583b900e22ea40958b8f16e610841cb90e9001600a4001860b0026115c5e2405d944a00a603a806900521314269800b0256046c1dc833d042e05c403d80bf00ba02043c58047006e138c66681110312053c05c86ca811f10840bc4081802604ac08e8d3119d63404199824c80bb002c19e807b098a046c0b880bf0772004c53c878b14c604440c4814f0172299a014c113001601a403a83a500520cf41a984d3273602d402e822505320354040875f147a1e2c3c7808f0582541c076830b06560ec411e408f867a4e6c05f811b1b3a023c6f4405d805201743c58093013e0cac197809c813f0d4c01f409d953a50dc5454095829e0622049c78b067a4e6c05f811b151e04440c4814f01722a82047c111031202e40a7402980520a640408dff034e3a22040c29900263a2c17d8e0280530cf49cd80bf0236416c014878b155a2bdc54d832f04a604441a78189023e02e40a287ab02de059203ac06900064dbc03a807b823a04ac53a8ce70656093467e407580d2000c03a829926de134c005812b24b601341568d6880eb000c9b78ad680d301a40f0800a80d300ec034800b0772122474a82fb1c0901c6244811280d300ec03480a306da0d5c0388aa715c60cbc01f4071814612241b6406981460db400980a68077132c00183a3001500a60098af88007000c0148b96805b002c03d83b8805300a4095802c8053044c0148003007601a40f8857d09122cb2034c13f005900ee0098034805b00b400980a3295a00a4001803b171e2ce403484b928ce1fec3958071002616c45b08b0928b62dca01dc03b0afa01d4676403b823a2ca425c803b164d01d609885990682436a034c01316962e3c25c803b16e500b600980a3295a00a400184a9041a1fc43fd932f0e5600b4049857d00d201c605690ed16e501a60018013005212a405194ad041a1fc499787fb0e5600b4049857d000f001c0098207178900b60098163095200ec01691bf164d00ee00983970a3500b60098b3916e60cac1e640298226000c0098a2b143228c42448a27039204ac511400389a600a40038093000600b401d822505321d844318489009e1e2c034923d09a60a64112876110c61224027878b00d2001c00988171d860bec06d4069800e0cdc0098db901024f6c741404f800e004c743923d1d8900ee01680290006001c01d8489247a2b7a01dc00300262bd43c58a9904ee024c0038337007615a42448ade805b00a4049802d29ae06d40de84b700ea013a016c0930006001c2698069005a1e2c0e491bf10c61ea491e800700e20cdc82d8a9127b6008a038c5b1102e2a42016c0690006001c269801300e22bec91e8013159a1964197802c80e3001c00985b1102e2a7c5668249026a042a034c003012601a40e48489158601c45718289154d01a6009806915c901c61b0800680d3122400140298052023c0348113091204ac68a4069805204ac0348071011e025425b8d02812b0d5c08e84d30a363372034c08f002600a40388d2f00d204ac68d4069896e01a2047c071011e00a409594d700160ee42448e90811f023c0098eae811f01c401481b5096e01d609580131d2d01c608980290912002c1d28ace80bb004c56d4029805201740388cf301460414023803680e3004c6808d2f097201a608e84d30026034428d8cea80bb028c0098225053203543ad8761109e218c02e86c7097606f41b684011d0e359c4d18a3d248e0ccc05d86630cd217a436686cf0ca6) (ReplayFast.packedGroup 6 0x56148e640318002004c181800706b2000c00486c7006201040ed82550d061d9c0638039008e06ac8e68ba10236116c8e8803a808f135c1a480450a121eac999803702ea074c9cd40458002325201cc0010d8e076c1d281a5095e00e45d0810304e6195425e879305f22c02020c00115d2010452c80450caa2b7408d8a05156d011600085a5145244dc0be8858808300045148349074a44f456e40318002004c181800700060024363803103b609543418767008239fc00580430e7a12fc731404380022164395850919290106000833d03124e6c5ca803986660d241b3803780021eb44279116806300045748ac51452121c1a4803910b100ae88184e0801300dc0008009000600c4015803f80862d62015c003005a002601880030656004c003830300124dbc015800a8077000458d82711cda2c02015c34b03ce4072004c001000e132c01880030026015c1e48817085e00145ca800103ea0d641f98273040208d401d8ea30002059c1a5832b09aa1af499b929306ce033c00489b7182e1eac17c818f05960edc989858f025e00aa01dc055035900e63958609147d00c60098031006f000475340319d020004754402d80020cac010c4d701063712009c0011d49001e0008007005a0004003803102e600040038021002600c401a8a97000228a45548001065e1d7499987ab09b228fa01ac001003e00a47408a29152e1e2c5774031800235ca009c021000e08dc009401f8002022a009c001150a2d0c6a590d526661eac876800116862a146a590d50eb61e146c880131b26007c13583c926f2359403c8c58803f000432f4013800236446a586ff003e004a016c0bd02e629c2014c00102e5004e0008c59150a2d0c19680128043001c0108023800205cc57540218002363a00fc001150a364403280a48033473456e4015897e038a003c001000e2e52005c0011729001e0008d070006001c000833309ae0b045694007800200540058007000634a434f8d2704d64de41e48cf90b32311c05b83c317ad00560008a7100170004001832b002a000c0058001172a0cac009400b8002001c00182851452059c0058aef0d7a2bac1e481af14b2006454b81350cda0bcc13e40198002296418182671cda28fa005c0010032096c005401980022baa003c001000e34a400180070656000400acaed1772004e26b82c0800f001c0008d06800f0004001832b000e135400981851769004e00084d506560b040c28ae8800f00040018007177628a405286ff176d002e2428a96800f0cac26b82c1000b000456940039c12000600a8003001600040038b65000a04ac3da8391102e07c4016842500760af45a4400596ca044c05d801319da0064002801f0c16008421082e917190086305834b27ba19b41748b5e803f33b41a584cf02124f74271866d0fe62d7c5a88dc7109e121a002c01916ca044c001800b0026133c0fa833d017600145a4804b05d100665b281130016004c67680430032023c5a840198696000c0fa833d06b2007c13280390eda1784080804d00fa070c0e2801909c2088409b401f821205e2009c00b003e004c01084b90952496c59e40218016004c1e48021003e2d941a5802308422e2a009c021003e2d941a5800b0026042401184b909522cf402c85de8047002c08993dd0cda2d741038b3a8043007c35f80030016211459f401f8996002c1d18b65021205e425c8b80800b046417f90a3000a113a008c11b273604440188188800f00040898013000e2e3c0958034800f000408984cf0006002c0fa833d002a004c25c842109c61fcc3fd884f0e562dcc0038bc70712121c2cc8bc10be6099405f8319045600445a5884516c2516c58440118006002c19e811300260fa42448b611752010408d853508b5001e0098001022612e426780150842138c5b987fb0e56001c184846916950006001800b022600540088a0902561ed40d28391102e045c086800106ae008400f84b70976360c195803e803f044c095800300161ed41c88817034a00043c5810d022e282400f8dc7051200ec69f401f8226000c11a801f091235fc76189e1032d0086089800b002604540358245003f0d5c0058003084a1d440228661019a1d9c0244001801600040898013003e0d240ca84cf0026162426780130a361224762401f8026008470c4011802a008c089801f0f16004425c8d9d097636f41ab800b00ce36ec1b38207065634d2011c0150046004400f851f06ae12e4089823700ce18246af4023802a1534008401f802212e40098e6a8023007c02980110226007c3c581068023002c001802304ca007c089835703ea0d6412087f1006e00a40088e668047044c00f878b099e014400f800b0006008c0299325012211b2011c01f00ba0d5c08984cf0a36008c0088179084212247374023808e008a028cdc7084a014202ec01f0152014e08984cf00a3011c271404f801e0064017401f803e013c009837b07a63ad2027c04f081a002a020c1f506b20ff4020804c809f007c08984cf00a201a4029805d00de04d40fb8489084a1084027406f8026379c6df848f1bc101a6028801f0692000c005833d002601a40378119108a0bfc04c406f9b2a35b402f8d9880d3004c1a48113099e0cac28d824d1d0d014600f83490226133c005801300a2014c02e82071d650176009846d09ce))) (q (ReplayFast.packedGroup 5 0x640ed82650af617cc817862f0d69006e0008007020a208c008801503ea003c19e821100c200840b881dd04a20c6c00c81db04ca4f7a00cc001000e04145428aa915de28a454b832b0562542c00c4011800200540078007020a004c19e82bb004e136c3408823002205240ac815702a2050c00d81a503125624217939b02e21acc25a8a3717ce007c072955325263af200fc00115522bb45748ac5299205aa00ac007020a004c19e8015003e008c0a4815702a2050c1af818902e2128c017802508f607540998062804b008c0098159001e00541c740238002001c0828013002a0094344800517ce000c0058323004500960008007020a0cf4009801f0022084403084cd004205c40ee8be7000a000c011c30900161eac999800880330004542801915d9008608b810d005d007e0a3809b04ba021a00ac001000e041400984db0d02208c289801102b2055c0a1818917ce00542bd870301fd0056137952300090046240821100c210fc027400f800e041400981a107d63a042418211001e00440fa801520924f9c0eb82510a5500561d78085002a075c285401587924d8c27f401180020f24ab680050006002c34f832300121d8443186e71d51003e0038105002606841f584830756208c265805709fe030c140832103120f840074009800252946834007800200240b98001001228a411b8a97026a135c55494c9000e0054194817526661eac2828a3e800f00040048173000200240088305046e2aa45148a97026a001c577946d147e09cc17b8350800f000400480071552004411b8a97003e04640d28ac5065e0aec57494eb147d007e00a801f001100560048011046e1b1c01a4011804600260008d7300020044009800300120ccc0038025002a00b4a64802116b20bcc1bc829717422eec08d87a3094e0282010c0010012000c0088020805b00b400580010666135c0418db7292631aa016c001057600b401f8bba805b0004010c333004100560008015299200b45ac82f306f22e8408d8a0516f500560008333299200c45da8b59002a2e1a018c0010666135c0418dd900be36da012c011000600240008a9706660c9451440118002004c18180070006002419984610062489c0d48011072200dc5dd8b01031a135417c837906c62e843d580251c4a4cbc8f584650cc2485c3b39126806f000491380370a121eac08f8ea8806f00041c88c948023001c00980030062002400280110016000491380372926398a01bc001046a321c48b83ff19650046000922703520d6419981f504ca004401b8b8716022e8425f82f90caa46b2008c1f5067a0d640084037800200dc3048c211866) (q (ReplayFast.packedGroup 4 0x4005c00b00863a9c88b8d72802307640088001001a06bc009936f1d020014001800f0352005c044815d08aa02d41b387b10e92303407840178002000c052842f07b21aac13880451ae639b460b401586463b82007c0011b1900360008007020a004c19e800f003607d4006868107d61a2400c81db012e16cc13285f3045603140b4927900fe01cc69585a90029003600d800f001a09940038105002e0cf4671847124f200ac01e400d8002004c007801b000e041400b801f001a03340ed8a8515522bbc51481a9280a4ccc51f87ab0c1100360fa833d000e04141ae82bb074e11c493c80b10bf6003412b803d044213e42ea84c90431007e00381050026003c00b801b019a0cf426581a10792542c40b8483085e076493c817100660574001801f00424efc113402180020f6402d8be7087a120426683111729007e0d0835903ca180427f401b81c2003a00bc1470afd00562158228801f003c008c0011c7d003e000800f00260cf40038105002a07d4008801b0d12005c00c81db04ca025c2f9803d045603140b4801f0286492a00fc265063601b200bc0010d1219840fa8017028e0eb404d85a9010e06c400f81db04ca025c115401f80022a1455482c5152d006e0008011002a003c003810500260cf4411801b029205640ab81430312) (ReplayFast.packedGroup 2 0x200a400240018006001c082950b00020024006800a8013000456980010026001c08280111d0209aca85800d1c1200040d48b950002003c1b387ab265e4ccc1918009002a01144db8ea31d5235cc74780cf01a6491c2f1801d03d23712008c007020a542c008800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38813 : (runProg 6 (evenMask 217) (s38813,get4 s38813 0) p38813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h36 h39 h44 h60 h64 h76 h78 h80 h84 h103 h108 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R Z6600 u64 64),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z4698 u60 60) u112 112),(R Z7500 u64 64),Z1095⟩,⟨Z1961,(R (R Z5378 u36 36) u84 84),Z1961,Z1961⟩,⟨Z2835,(R Z5723 u96 96),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z4019 u39 39) u72 72) u103 103),Z6837,(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z4830 u39 39) u72 72) u103 103),Z7595,(R u93 Z1299 93)⟩,⟨(R Z2238 u108 108),(R Z5471 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3031,(R Z5810 u112 112),Z3031,Z3031⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4303 u60 60) u84 84),Z7087,(R Z455 u77 77)⟩,⟨Z1443,(R (R (R Z5203 u79 79) u84 84) u112 112),Z7742,Z1443⟩,⟨(R u113 Z2511 113),Z5558,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3292,Z5992,Z3292,Z3292⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4565 u36 36),(R (R Z7237 u24 24) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R (R (R Z5277 u39 39) u79 79) u103 103),Z1730,Z1730⟩,⟨(R Z2677 u84 84),(R Z5635 u60 60),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3525,Z6352,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R Z6692 u122 122),(R u65 Z24 65)⟩,⟨Z1136,(R (R (R Z4774 u36 36) u72 72) u79 79),(R Z7521 u64 64),Z1136⟩,⟨Z2045,(R (R Z5398 u84 84) u112 112),Z2045,Z2045⟩,⟨Z2872,(R Z5742 u96 96),Z2872,Z2872⟩⟩,⟨⟨Z194,(R Z4198 u79 79),(R Z6889 u24 24),Z194⟩,⟨Z1350,(R (R (R Z4849 u36 36) u72 72) u96 96),Z7628,Z1350⟩,⟨(R u109 Z2314 109),(R Z5491 u60 60),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,(R (R Z5827 u39 39) u103 103),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z501 76),(R Z4381 u36 36),(R Z7109 u24 24),(R u76 Z501 76)⟩,⟨(R u93 Z1493 93),(R Z5220 u79 79),(R (R Z7847 u64 64) u122 122),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),Z5575,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z6068,Z3325,Z3325⟩⟩,⟨⟨Z927,(R Z4604 u112 112),Z7309,Z927⟩,⟨Z1765,(R (R Z5293 u79 79) u112 112),Z1765,Z1765⟩,⟨Z2747,(R Z5656 u96 96),Z2747,Z2747⟩,⟨Z3586,Z6416,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,Z6793,(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R (R Z4795 u72 72) u84 84),Z7544,(R Z1172 u24 24)⟩,⟨(R u109 Z2128 109),Z5422,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2892,(R (R (R Z5764 u36 36) u39 39) u103 103),Z2892,Z2892⟩⟩,⟨⟨(R u78 Z282 78),(R Z4232 u79 79),Z6982,(R u78 Z282 78)⟩,⟨Z1378,(R (R (R Z4868 u39 39) u72 72) u103 103),(R Z7656 u24 24),Z1378⟩,⟨(R u109 Z2360 109),(R (R Z5513 u39 39) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5847 u60 60),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4450 u112 112),Z7141,(R u76 Z541 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5241 u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2579 49),Z5597,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3382,Z6136,Z3382,Z3382⟩⟩,⟨⟨Z962,(R (R Z4634 u39 39) u103 103),Z7328,Z962⟩,⟨Z1850,(R Z5309 u79 79),Z1850,Z1850⟩,⟨Z2771,(R (R Z5680 u39 39) u103 103),Z2771,Z2771⟩,⟨Z3639,(R (R Z6484 u24 24) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,Z6816,(R u1 Z90 1)⟩,⟨Z1199,(R Z4812 u72 72),(R Z7576 u24 24),Z1199⟩,⟨Z2189,(R Z5444 u36 36),Z2189,Z2189⟩,⟨Z2999,(R (R Z5790 u39 39) u103 103),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4270 u84 84) u96 96),Z7054,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1405,(R (R Z4886 u60 60) u72 72),Z7695,Z1405⟩,⟨(R u44 Z2446 44),(R Z5536 u96 96),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3229,(R (R Z5867 u60 60) u112 112),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4521 u39 39) u96 96) u103 103),Z7213,(R u76 Z605 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5257 u79 79),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2617 113),Z5618,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,Z6212,Z3465,Z3465⟩⟩,⟨⟨Z1004,Z4657,(R Z7352 u64 64),Z1004⟩,⟨(R u109 Z1917 109),(R Z5346 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z5704,Z2787,Z2787⟩,⟨Z3729,Z6536,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R Z6620 u122 122),(R u1 Z7 1)⟩,⟨(R Z1116 u24 24),(R Z4707 u112 112),(R Z7504 u24 24),(R Z1116 u24 24)⟩,⟨Z1966,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1966,Z1966⟩,⟨(R Z2839 u103 103),(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z141,(R (R Z4030 u72 72) u112 112),Z6848,Z141⟩,⟨Z1317,(R (R Z4835 u60 60) u72 72),Z7601,Z1317⟩,⟨(R u44 Z2243 44),Z5477,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3035,(R Z5814 u60 60),Z3035,Z3035⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4312 u84 84),(R Z7094 u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1468 29),(R (R Z5207 u79 79) u84 84),(R Z7762 u64 64),(R u29 Z1468 29)⟩,⟨(R u113 Z2515 113),(R (R Z5562 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3312 u96 96),Z6012,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4584 u36 36),Z7244,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1735 u36 36),(R Z5281 u79 79),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2681,(R Z5640 u60 60),Z2681,Z2681⟩,⟨Z3534,Z6368,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z6708 u64 64) u122 122),(R u65 Z28 65)⟩,⟨Z1142,(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z7528 u122 122),Z1142⟩,⟨Z2068,(R (R Z5403 u84 84) u112 112),Z2068,Z2068⟩,⟨Z2876,(R (R Z5747 u60 60) u96 96),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z206 1),(R Z4206 u79 79),(R Z6920 u24 24),(R u1 Z206 1)⟩,⟨(R Z1357 u122 122),(R (R (R Z4854 u72 72) u96 96) u112 112),(R Z7635 u24 24),(R Z1357 u122 122)⟩,⟨(R u109 Z2319 109),(R Z5496 u60 60),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3087,(R (R (R Z5831 u39 39) u103 103) u112 112),Z3087,Z3087⟩⟩,⟨⟨Z505,Z4406,(R (R Z7117 u24 24) u64 64),Z505⟩,⟨Z1500,(R Z5226 u79 79),Z1500,Z1500⟩,⟨Z2548,(R Z5579 u112 112),Z2548,Z2548⟩,⟨Z3335,Z6088,Z3335,Z3335⟩⟩,⟨⟨(R Z931 u84 84),Z4614,Z7314,(R Z931 u84 84)⟩,⟨(R Z1791 u39 39),(R Z5297 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2751,(R (R (R Z5664 u36 36) u39 39) u103 103),Z2751,Z2751⟩,⟨Z3613,Z6436,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z6798,(R u65 Z63 65)⟩,⟨Z1179,(R Z4799 u72 72),Z7557,Z1179⟩,⟨(R u44 Z2150 44),Z5427,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2934 113),(R Z5768 u36 36),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4240 u79 79),(R Z6991 u64 64),(R u78 Z293 78)⟩,⟨Z1388,(R (R Z4873 u60 60) u72 72),(R Z7663 u24 24),Z1388⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5520,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3176,(R Z5851 u60 60),Z3176,Z3176⟩⟩,⟨⟨(R u76 Z548 76),Z4462,Z7165,(R u76 Z548 76)⟩,⟨(R u29 Z1556 29),(R Z5245 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),(R Z5601 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3395,Z6156,Z3395,Z3395⟩⟩,⟨⟨(R Z983 u84 84),(R (R (R Z4638 u39 39) u60 60) u103 103),(R Z7332 u24 24),(R Z983 u84 84)⟩,⟨Z1857,(R (R Z5317 u36 36) u84 84),Z1857,Z1857⟩,⟨Z2775,(R (R (R Z5684 u39 39) u60 60) u103 103),Z2775,Z2775⟩,⟨Z3645,Z6496,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3959,(R Z6820 u24 24),(R u1 Z100 1)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z4817 u72 72),Z7580,(R (R Z1249 u84 84) u96 96)⟩,⟨(R u44 Z2199 44),Z5448,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3016,(R (R Z5794 u39 39) u103 103),Z3016,Z3016⟩⟩,⟨⟨Z360,(R Z4278 u84 84),Z7059,Z360⟩,⟨Z1409,(R (R Z4894 u72 72) u112 112),Z7701,Z1409⟩,⟨(R u49 Z2492 49),(R Z5540 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3242,Z5874,Z3242,Z3242⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4526 u96 96),Z7217,(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5262 u79 79) u96 96),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2652 u36 36) u60 60),(R Z5622 u60 60),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,⟨Z3493,Z6240,Z3493,Z3493⟩⟩,⟨⟨Z1042,(R Z4664 u60 60),(R Z7376 u64 64),Z1042⟩,⟨Z1930,(R Z5359 u84 84),Z1930,Z1930⟩,⟨Z2802,(R (R Z5708 u36 36) u96 96),Z2802,Z2802⟩,⟨Z3735,Z6548,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,Z6660,(R u1 Z11 1)⟩,⟨(R Z1121 u24 24),(R Z4722 u60 60),(R Z7510 u24 24),(R Z1121 u24 24)⟩,⟨Z1971,(R (R Z5387 u60 60) u84 84),Z1971,Z1971⟩,⟨Z2846,(R (R (R Z5731 u39 39) u96 96) u103 103),Z2846,Z2846⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4038 u60 60) u72 72),Z6854,(R (R Z163 u12 12) u36 36)⟩,⟨Z1327,(R Z4840 u72 72),Z7607,Z1327⟩,⟨(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u60 60),(R (R Z5481 u39 39) u103 103),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u60 60)⟩,⟨Z3042,(R (R Z5819 u39 39) u103 103),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z489 76),Z4333,Z7098,(R u76 Z489 76)⟩,⟨(R u29 Z1483 29),(R (R Z5211 u79 79) u96 96),Z7806,(R u29 Z1483 29)⟩,⟨(R u113 Z2521 113),Z5566,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6028 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z900,(R (R Z4590 u39 39) u103 103),Z7249,Z900⟩,⟨Z1751,(R (R (R Z5285 u39 39) u79 79) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2708 113),(R Z5645 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3564,Z6384,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z6751,Z35⟩,⟨Z1146,(R (R Z4783 u72 72) u79 79),Z7535,Z1146⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z5410 u84 84) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2881,(R Z5752 u96 96),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z233 65),(R Z4218 u79 79),Z6951,(R u65 Z233 65)⟩,⟨Z1362,(R (R Z4858 u72 72) u96 96),(R (R Z7640 u24 24) u122 122),Z1362⟩,⟨(R u109 Z2325 109),(R Z5501 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3101 u108 108) u122 122),(R (R (R Z5835 u39 39) u60 60) u103 103),(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨Z529,Z4422,(R Z7125 u122 122),Z529⟩,⟨(R u29 Z1505 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),Z5586,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3352,Z6108,Z3352,Z3352⟩⟩,⟨⟨Z936,(R (R Z4623 u39 39) u103 103),Z7318,Z936⟩,⟨(R Z1812 u103 103),(R Z5301 u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2757,(R Z5671 u36 36),Z2757,Z2757⟩,⟨Z3617,(R Z6449 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z6805 u64 64),(R u65 Z67 65)⟩,⟨Z1184,(R (R Z4803 u36 36) u72 72),(R Z7564 u122 122),Z1184⟩,⟨Z2171,(R Z5433 u36 36),Z2171,Z2171⟩,⟨Z2953,(R (R Z5776 u36 36) u60 60),Z2953,Z2953⟩⟩,⟨⟨Z303,(R Z4248 u79 79),(R Z7015 u64 64),Z303⟩,⟨Z1394,(R (R (R Z4877 u39 39) u72 72) u103 103),(R Z7680 u24 24),Z1394⟩,⟨(R u45 Z2385 45),Z5525,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3200,(R Z5855 u112 112),Z3200,Z3200⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4482 u39 39) u103 103),(R Z7203 u24 24),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5249 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),(R (R (R Z5609 u36 36) u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3418,Z6172,Z3418,Z3418⟩⟩,⟨⟨Z988,(R (R Z4642 u39 39) u103 103),(R Z7337 u24 24),Z988⟩,⟨(R Z1866 u108 108),(R (R Z5324 u60 60) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,Z5691,Z2779,Z2779⟩,⟨Z3663,Z6516,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3988 u72 72) u84 84),(R Z6827 u24 24),(R u1 Z104 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R Z4821 u72 72) u112 112),Z7586,(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2230,(R Z5458 u96 96),Z2230,Z2230⟩,⟨(R Z3021 u60 60),(R Z5799 u60 60),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4289 u84 84),Z7064,(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,(R (R Z4898 u60 60) u72 72),(R Z7722 u64 64),Z1413⟩,⟨(R u49 Z2499 49),(R Z5544 u36 36),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3246,Z5956,Z3246,Z3246⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4542 u60 60) u96 96),Z7223,(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5266 u79 79) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2660,(R (R Z5626 u39 39) u103 103),Z2660,Z2660⟩,⟨Z3500,Z6256,Z3500,Z3500⟩⟩,⟨⟨(R u29 Z1057 29),Z4672,Z7491,(R u29 Z1057 29)⟩,⟨Z1941,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z1941,Z1941⟩,⟨Z2815,(R (R Z5713 u36 36) u96 96),Z2815,Z2815⟩,⟨Z3758,Z6564,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,Z6676,(R u65 Z20 65)⟩,⟨Z1132,(R (R Z4770 u72 72) u79 79),Z7514,Z1132⟩,⟨Z1975,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1975,Z1975⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z5737 u96 96),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4190 u79 79) u84 84),(R Z6873 u64 64),(R (R Z167 u12 12) u36 36)⟩,⟨Z1335,(R Z4845 u72 72),(R Z7611 u64 64),Z1335⟩,⟨(R u45 Z2303 45),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3046,(R (R (R Z5823 u39 39) u103 103) u112 112),Z3046,Z3046⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4352 u112 112),Z7103,(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1488 93),(R Z5216 u79 79),(R (R Z7816 u64 64) u122 122),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),Z5570,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,Z6052,Z3320,Z3320⟩⟩,⟨⟨Z906,Z4594,Z7285,Z906⟩,⟨Z1760,(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103),Z1760,Z1760⟩,⟨Z2734,Z5652,Z2734,Z2734⟩,⟨Z3575,(R Z6400 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,Z6756,(R u1 Z39 1)⟩,⟨Z1164,(R (R Z4790 u72 72) u84 84),Z7540,Z1164⟩,⟨(R u109 Z2115 109),(R (R Z5415 u60 60) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,(R (R Z5758 u36 36) u60 60),Z2885,Z2885⟩⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4224 u39 39) u79 79) u103 103),Z6969,(R Z268 u14 14)⟩,⟨Z1370,(R (R Z4864 u36 36) u72 72),(R (R Z7651 u24 24) u64 64),Z1370⟩,⟨(R u45 Z2331 45),Z5505,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z5841,Z3105,Z3105⟩⟩,⟨⟨(R Z534 u12 12),Z4434,Z7129,(R Z534 u12 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5234 u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2575,Z5591,Z2575,Z2575⟩,⟨Z3373,Z6120,Z3373,Z3373⟩⟩,⟨⟨Z957,(R (R (R Z4630 u39 39) u103 103) u112 112),Z7323,Z957⟩,⟨(R Z1817 u103 103),(R (R Z5305 u79 79) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2764,Z5676,Z2764,Z2764⟩,⟨Z3632,(R Z6464 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z6809,(R u65 Z71 65)⟩,⟨Z1195,(R (R Z4808 u72 72) u112 112),(R Z7570 u24 24),Z1195⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5438 u112 112),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z2967 u60 60),(R Z5784 u36 36),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4258 u84 84),Z7040,(R Z323 u39 39)⟩,⟨Z1401,(R (R (R Z4881 u39 39) u72 72) u103 103),(R (R (R Z7686 u24 24) u64 64) u122 122),Z1401⟩,⟨(R u45 Z2398 45),Z5530,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3208,(R Z5861 u60 60),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4503 u60 60),Z7207,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5253 u79 79) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R (R Z5614 u36 36) u60 60),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,Z6192,Z3460,Z3460⟩⟩,⟨⟨Z997,(R (R Z4647 u39 39) u103 103),(R (R Z7342 u24 24) u64 64),Z997⟩,⟨(R Z1870 u108 108),(R Z5338 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2783,(R Z5698 u112 112),Z2783,Z2783⟩,⟨Z3679,(R Z6529 u64 64),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4013 u72 72),Z6831,(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),(R Z4825 u72 72),Z7591,(R u93 Z1286 93)⟩,⟨Z2234,(R Z5463 u96 96),Z2234,Z2234⟩,⟨Z3026,(R Z5804 u60 60),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z440 65),(R Z4297 u84 84),(R Z7083 u24 24),(R u65 Z440 65)⟩,⟨Z1424,(R (R Z4902 u60 60) u72 72),Z7728,Z1424⟩,⟨(R u113 Z2507 113),(R Z5554 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z5976,Z3260,Z3260⟩⟩,⟨⟨Z830,(R Z4556 u36 36),(R Z7229 u24 24),Z830⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5270 u36 36) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,(R (R Z5630 u39 39) u103 103),Z2668,Z2668⟩,⟨Z3506,Z6280,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1077 93),Z4688,Z7496,(R u93 Z1077 93)⟩,⟨Z1948,(R (R (R (R Z5374 u36 36) u39 39) u84 84) u103 103),Z1948,Z1948⟩,⟨Z2822,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2822,Z2822⟩,⟨Z3763,Z6584,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,Z6608,(R u1 Z4 1)⟩,⟨Z1101,(R Z4702 u112 112),(R Z7501 u24 24),Z1101⟩,⟨Z1962,(R (R (R Z5379 u36 36) u60 60) u84 84),Z1962,Z1962⟩,⟨(R Z2836 u103 103),(R Z5724 u96 96),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z6838 u64 64),(R u65 Z129 65)⟩,⟨Z1304,(R Z4831 u72 72),Z7597,Z1304⟩,⟨(R Z2239 u108 108),(R (R Z5473 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3032,(R Z5811 u60 60),Z3032,Z3032⟩⟩,⟨⟨Z459,(R (R Z4304 u60 60) u84 84),Z7089,Z459⟩,⟨(R u76 Z1449 76),(R (R Z5204 u79 79) u84 84),Z7746,(R u76 Z1449 76)⟩,⟨(R u113 Z2512 113),(R (R Z5559 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3295,Z5996,Z3295,Z3295⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4566 u36 36),Z7238,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1732,(R Z5278 u79 79),Z1732,Z1732⟩,⟨(R Z2678 u84 84),Z5636,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3527,(R Z6356 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z6696,(R u65 Z25 65)⟩,⟨Z1137,(R (R Z4775 u72 72) u79 79),Z7522,Z1137⟩,⟨Z2046,(R Z5399 u84 84),Z2046,Z2046⟩,⟨Z2873,(R (R Z5743 u96 96) u112 112),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z195 1),(R Z4200 u79 79),Z6903,(R u1 Z195 1)⟩,⟨Z1354,(R (R Z4850 u72 72) u96 96),(R Z7630 u122 122),Z1354⟩,⟨(R u109 Z2315 109),Z5492,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R (R (R Z5828 u39 39) u103 103) u112 112),Z3051,Z3051⟩⟩,⟨⟨(R u78 Z502 78),Z4386,(R Z7110 u24 24),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),(R Z5221 u79 79),(R Z7848 u64 64),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),Z5576,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z6072,Z3326,Z3326⟩⟩,⟨⟨Z928,Z4605,Z7310,Z928⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5294 u79 79),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2748,(R (R Z5658 u96 96) u112 112),Z2748,Z2748⟩,⟨Z3589,Z6420,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R Z6794 u24 24),(R u1 Z44 1)⟩,⟨Z1175,(R (R (R Z4796 u60 60) u72 72) u84 84),(R Z7545 u64 64),Z1175⟩,⟨Z2136,Z5424,Z2136,Z2136⟩,⟨Z2893,(R (R (R (R Z5765 u36 36) u39 39) u60 60) u103 103),Z2893,Z2893⟩⟩,⟨⟨Z283,(R (R Z4234 u79 79) u112 112),Z6984,Z283⟩,⟨Z1380,(R Z4869 u72 72),(R Z7658 u24 24),Z1380⟩,⟨(R u109 Z2361 109),Z5515,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z5848,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4452 u112 112),Z7143,(R u76 Z542 76)⟩,⟨Z1553,(R (R Z5242 u79 79) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R (R Z5598 u36 36) u96 96),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3384,Z6140,Z3384,Z3384⟩⟩,⟨⟨Z979,(R (R Z4635 u39 39) u103 103),(R Z7329 u122 122),Z979⟩,⟨Z1851,(R (R Z5310 u60 60) u79 79),Z1851,Z1851⟩,⟨Z2772,(R (R Z5681 u39 39) u103 103),Z2772,Z2772⟩,⟨Z3641,(R Z6488 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z6817 u64 64),(R u1 Z91 1)⟩,⟨Z1200,(R Z4814 u72 72),(R (R Z7577 u24 24) u64 64),Z1200⟩,⟨(R u44 Z2193 44),Z5445,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3011,(R (R (R Z5791 u39 39) u103 103) u112 112),Z3011,Z3011⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4274 u36 36) u84 84),Z7055,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1406,(R Z4887 u72 72),(R Z7696 u64 64),Z1406⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5537 u96 96) u112 112),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),(R Z5868 u112 112),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R (R Z4522 u39 39) u96 96) u103 103),(R Z7214 u64 64),(R u80 (R u76 Z608 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5259 u79 79) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2628,Z5619,Z2628,Z2628⟩,⟨Z3467,Z6216,Z3467,Z3467⟩⟩,⟨⟨Z1005,Z4660,Z7354,Z1005⟩,⟨(R Z1920 u103 103),(R (R Z5347 u84 84) u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2789,(R Z5705 u60 60),Z2789,Z2789⟩,⟨Z3730,Z6537,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,Z6624,(R u1 Z8 1)⟩,⟨(R Z1117 u24 24),(R Z4708 u112 112),(R Z7506 u24 24),(R Z1117 u24 24)⟩,⟨Z1967,(R Z5383 u84 84),Z1967,Z1967⟩,⟨Z2840,(R (R (R Z5728 u39 39) u96 96) u103 103),Z2840,Z2840⟩⟩,⟨⟨Z147,(R (R Z4032 u72 72) u112 112),Z6851,Z147⟩,⟨Z1321,(R Z4836 u72 72),(R Z7602 u122 122),Z1321⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z5478 u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨Z3037,Z5816,Z3037,Z3037⟩⟩,⟨⟨(R Z483 u12 12),Z4318,(R Z7095 u24 24),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),(R Z5208 u79 79),(R Z7763 u122 122),(R u29 Z1470 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z5563 u39 39) u60 60) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6016,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z883,(R Z4585 u36 36),(R Z7245 u122 122),Z883⟩,⟨(R Z1736 u36 36),(R (R Z5282 u60 60) u79 79),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2682 49),Z5641,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3536,Z6371,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z6712 u64 64),(R u65 Z29 65)⟩,⟨Z1143,(R (R Z4780 u72 72) u79 79),Z7531,Z1143⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5405 u60 60) u84 84),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2877,(R Z5748 u96 96),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z221 65),(R Z4208 u79 79),Z6946,(R u65 Z221 65)⟩,⟨(R Z1358 u122 122),(R (R Z4855 u72 72) u96 96),(R Z7637 u24 24),(R Z1358 u122 122)⟩,⟨(R u109 Z2320 109),Z5498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3096,(R (R (R Z5832 u39 39) u60 60) u103 103),Z3096,Z3096⟩⟩,⟨⟨Z512,(R Z4410 u60 60),Z7118,Z512⟩,⟨(R u29 Z1501 29),(R (R (R Z5227 u39 39) u79 79) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),(R Z5580 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,(R Z6092 u122 122),Z3339,Z3339⟩⟩,⟨⟨(R Z932 u84 84),Z4618,Z7315,(R Z932 u84 84)⟩,⟨Z1799,(R (R Z5298 u79 79) u112 112),Z1799,Z1799⟩,⟨Z2752,(R Z5666 u36 36),Z2752,Z2752⟩,⟨Z3614,(R Z6440 u122 122),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z6800,(R u65 Z64 65)⟩,⟨Z1180,(R Z4800 u72 72),(R Z7558 u122 122),Z1180⟩,⟨(R u44 Z2151 44),Z5429,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2939 113),(R Z5770 u36 36),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4242 u60 60) u79 79),Z6993,(R Z296 u72 72)⟩,⟨Z1390,(R Z4874 u72 72),(R (R Z7666 u24 24) u64 64),Z1390⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5521 u96 96),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3180 u64 64),Z5852,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z554,Z4466,Z7174,Z554⟩,⟨(R u29 Z1557 29),(R Z5246 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),(R (R Z5603 u96 96) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3412,(R Z6160 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4639 u39 39) u60 60) u103 103),(R Z7333 u24 24),(R Z984 u84 84)⟩,⟨Z1860,(R Z5318 u84 84),Z1860,Z1860⟩,⟨Z2776,(R (R Z5685 u39 39) u103 103),Z2776,Z2776⟩,⟨Z3647,Z6500,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3982 u72 72) u79 79),(R Z6821 u24 24),(R u1 Z101 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z4818 u39 39) u72 72) u103 103),Z7582,(R (R Z1250 u72 72) u84 84)⟩,⟨Z2205,(R Z5449 u112 112),Z2205,Z2205⟩,⟨Z3017,(R (R Z5795 u39 39) u103 103),Z3017,Z3017⟩⟩,⟨⟨Z366,(R Z4280 u84 84),Z7060,Z366⟩,⟨Z1410,(R (R (R Z4895 u60 60) u72 72) u112 112),(R Z7702 u122 122),Z1410⟩,⟨(R u49 Z2493 49),(R Z5541 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3243,Z5922,Z3243,Z3243⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4534 u96 96) u112 112),Z7218,(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5263 u79 79) u96 96) u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2653 u36 36) u60 60),Z5623,(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩,⟨Z3495,Z6244,Z3495,Z3495⟩⟩,⟨⟨(R u29 Z1044 29),Z4668,Z7390,(R u29 Z1044 29)⟩,⟨Z1936,(R (R Z5360 u60 60) u84 84),Z1936,Z1936⟩,⟨(R Z2808 u39 39),(R (R (R (R Z5709 u36 36) u39 39) u96 96) u103 103),(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3739,Z6552,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R Z6664 u122 122),(R u1 Z15 1)⟩,⟨Z1122,Z4730,(R (R Z7511 u24 24) u64 64),Z1122⟩,⟨Z1972,(R Z5389 u84 84),Z1972,Z1972⟩,⟨Z2852,(R Z5734 u96 96),Z2852,Z2852⟩⟩,⟨⟨(R Z164 u36 36),(R Z4042 u72 72),(R Z6860 u122 122),(R Z164 u36 36)⟩,⟨Z1328,(R (R (R Z4841 u39 39) u72 72) u103 103),Z7608,Z1328⟩,⟨(R u45 Z2297 45),(R (R Z5482 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R (R (R Z5820 u39 39) u60 60) u103 103),Z3043,Z3043⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4338 u39 39) u103 103),Z7099,(R u78 Z491 78)⟩,⟨(R u93 Z1484 93),(R (R Z5212 u36 36) u79 79),(R Z7807 u64 64),(R u93 Z1484 93)⟩,⟨Z2522,(R Z5567 u112 112),Z2522,Z2522⟩,⟨Z3317,Z6032,Z3317,Z3317⟩⟩,⟨⟨Z901,(R (R Z4591 u39 39) u103 103),Z7255,Z901⟩,⟨Z1754,(R (R (R Z5286 u39 39) u79 79) u103 103),Z1754,Z1754⟩,⟨(R u113 Z2719 113),(R Z5646 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3566,Z6388,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3845,Z6753,(R u1 Z36 1)⟩,⟨Z1147,(R (R Z4786 u72 72) u84 84),(R Z7536 u122 122),Z1147⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5411 u84 84) u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2882,(R (R (R Z5753 u36 36) u39 39) u103 103),Z2882,Z2882⟩⟩,⟨⟨(R Z244 u77 77),(R Z4220 u79 79),Z6955,(R Z244 u77 77)⟩,⟨Z1366,(R (R Z4859 u36 36) u72 72),(R Z7641 u24 24),Z1366⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5502 u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3102 u108 108) u122 122),(R (R (R Z5836 u39 39) u60 60) u103 103),(R (R Z3102 u108 108) u122 122),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨Z530,(R Z4426 u96 96),Z7126,Z530⟩,⟨(R u29 Z1507 29),(R Z5231 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z5588 u36 36),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3355,Z6113,Z3355,Z3355⟩⟩,⟨⟨Z941,(R (R Z4625 u39 39) u103 103),(R Z7319 u64 64),Z941⟩,⟨(R Z1813 u103 103),(R Z5302 u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2759,(R (R Z5672 u39 39) u103 103),Z2759,Z2759⟩,⟨Z3618,(R Z6452 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R Z6806 u24 24),(R u65 Z68 65)⟩,⟨Z1186,(R Z4804 u72 72),(R Z7567 u24 24),Z1186⟩,⟨Z2180,Z5434,Z2180,Z2180⟩,⟨Z2964,(R Z5777 u36 36),Z2964,Z2964⟩⟩,⟨⟨Z305,(R Z4250 u79 79),Z7029,Z305⟩,⟨Z1395,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R (R Z7681 u24 24) u64 64),Z1395⟩,⟨(R u45 Z2386 45),Z5526,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3205 u122 122),(R Z5857 u60 60),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4486,Z7204,(R u76 Z593 76)⟩,⟨(R u29 Z1567 29),(R (R (R Z5250 u39 39) u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),(R Z5610 u36 36),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3422,Z6180,Z3422,Z3422⟩⟩,⟨⟨Z991,(R (R Z4643 u39 39) u103 103),(R Z7339 u24 24),Z991⟩,⟨Z1867,(R Z5326 u84 84),Z1867,Z1867⟩,⟨Z2780,(R Z5693 u112 112),Z2780,Z2780⟩,⟨Z3668,Z6520,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3998 u72 72),(R (R Z6828 u24 24) u64 64),(R u65 Z115 65)⟩,⟨Z1254,(R Z4822 u72 72),(R Z7587 u64 64),Z1254⟩,⟨Z2231,(R (R Z5459 u96 96) u112 112),Z2231,Z2231⟩,⟨(R Z3022 u60 60),Z5800,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z406,(R Z4292 u84 84),(R Z7065 u122 122),Z406⟩,⟨Z1414,(R Z4899 u72 72),Z7725,Z1414⟩,⟨(R u49 Z2502 49),(R (R Z5551 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3255,Z5960,Z3255,Z3255⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4543 u60 60) u96 96),(R Z7224 u122 122),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5267 u79 79) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,(R (R (R Z5627 u39 39) u103 103) u112 112),Z2662,Z2662⟩,⟨Z3501,Z6264,Z3501,Z3501⟩⟩,⟨⟨Z1065,(R Z4676 u112 112),Z7492,Z1065⟩,⟨Z1943,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1943,Z1943⟩,⟨Z2817,(R (R (R Z5714 u36 36) u60 60) u96 96),Z2817,Z2817⟩,⟨Z3759,(R Z6568 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R Z6680 u122 122),(R u65 Z21 65)⟩,⟨Z1133,(R (R Z4771 u72 72) u79 79),Z7516,Z1133⟩,⟨Z1976,(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),Z1976,Z1976⟩,⟨Z2867,(R Z5739 u96 96),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4192 u79 79) u84 84),Z6876,(R u76 Z176 76)⟩,⟨Z1341,(R (R Z4846 u60 60) u72 72),(R Z7622 u64 64),Z1341⟩,⟨(R u45 Z2304 45),(R (R Z5486 u39 39) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3047,(R (R Z5824 u39 39) u103 103),Z3047,Z3047⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4362,Z7105,(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 Z1489 93),(R (R Z5217 u79 79) u112 112),Z7835,(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),Z5571,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3322,(R Z6056 u24 24),Z3322,Z3322⟩⟩,⟨⟨Z907,Z4595,(R Z7290 u122 122),Z907⟩,⟨Z1761,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1761,Z1761⟩,⟨Z2736,(R (R Z5653 u36 36) u96 96),Z2736,Z2736⟩,⟨Z3581,(R Z6404 u24 24),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3850,(R Z6761 u122 122),(R u1 Z40 1)⟩,⟨Z1167,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),Z7541,Z1167⟩,⟨(R u109 Z2116 109),(R Z5417 u84 84),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2886,(R (R (R Z5761 u36 36) u39 39) u103 103),Z2886,Z2886⟩⟩,⟨⟨Z270,(R Z4226 u79 79),(R Z6971 u24 24),Z270⟩,⟨Z1374,(R (R (R Z4865 u36 36) u60 60) u72 72),(R Z7652 u24 24),Z1374⟩,⟨(R u45 Z2332 45),(R Z5506 u60 60),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5842,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4436,Z7137,(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),(R Z5235 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),Z5592,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3375,(R Z6124 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z958,(R (R (R Z4631 u39 39) u103 103) u112 112),Z7324,Z958⟩,⟨Z1845,(R (R Z5306 u79 79) u112 112),Z1845,Z1845⟩,⟨Z2768,(R Z5677 u60 60),Z2768,Z2768⟩,⟨Z3633,(R Z6472 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z6812,Z87⟩,⟨Z1196,(R Z4809 u72 72),(R Z7572 u24 24),Z1196⟩,⟨(R (R Z2186 u108 108) u122 122),Z5441,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z2969 u60 60),(R (R Z5787 u36 36) u60 60),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4262 u84 84),Z7044,(R (R Z347 u72 72) u79 79)⟩,⟨Z1402,(R (R (R Z4882 u39 39) u72 72) u103 103),(R (R Z7687 u24 24) u64 64),Z1402⟩,⟨(R u109 Z2420 109),(R Z5533 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3209 u122 122),(R (R Z5863 u60 60) u112 112),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u76 Z599 76),Z4506,Z7209,(R u76 Z599 76)⟩,⟨(R u93 Z1592 93),(R Z5254 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),(R Z5615 u36 36),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,Z6196,Z3462,Z3462⟩⟩,⟨⟨Z998,(R (R Z4648 u39 39) u103 103),Z7343,Z998⟩,⟨(R Z1894 u39 39),(R Z5340 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2784,(R (R Z5699 u60 60) u112 112),Z2784,Z2784⟩,⟨Z3691,(R Z6531 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4014 u72 72),Z6833,(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R Z4826 u72 72),Z7592,(R u93 Z1287 93)⟩,⟨Z2235,(R Z5464 u36 36),Z2235,Z2235⟩,⟨Z3028,Z5806,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z441 65),(R Z4299 u84 84),Z7084,(R u65 Z441 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z4903 u72 72),(R Z7729 u64 64),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u113 Z2508 113),Z5555,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z5980,Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4559 u36 36) u39 39) u103 103),(R Z7230 u24 24),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5272 u36 36) u79 79) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2671,(R (R Z5631 u39 39) u103 103),Z2671,Z2671⟩,⟨Z3512,(R Z6284 u122 122),Z3512,Z3512⟩⟩,⟨⟨(R u93 Z1082 93),Z4690,Z7497,(R u93 Z1082 93)⟩,⟨Z1951,(R (R Z5375 u36 36) u84 84),Z1951,Z1951⟩,⟨Z2828,(R Z5718 u96 96),Z2828,Z2828⟩,⟨Z3764,Z6588,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,Z6612,(R u1 Z5 1)⟩,⟨Z1105,(R Z4705 u112 112),(R Z7502 u24 24),Z1105⟩,⟨Z1963,(R (R Z5380 u36 36) u84 84),Z1963,Z1963⟩,⟨(R Z2837 u103 103),(R (R (R Z5725 u39 39) u96 96) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),(R Z4024 u72 72),Z6839,(R u65 Z130 65)⟩,⟨Z1307,(R (R Z4833 u72 72) u112 112),Z7599,Z1307⟩,⟨(R Z2240 u108 108),Z5474,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3033,Z5812,Z3033,Z3033⟩⟩,⟨⟨Z479,(R Z4306 u84 84),Z7091,Z479⟩,⟨(R u76 Z1455 76),(R (R (R Z5205 u60 60) u79 79) u84 84),(R Z7747 u64 64),(R u76 Z1455 76)⟩,⟨(R u113 Z2513 113),(R (R Z5560 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3301,Z6000,Z3301,Z3301⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4568 u36 36),Z7239,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u36 36),(R Z5279 u79 79),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2679 u84 84),Z5637,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3528,Z6360,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R Z6700 u64 64),(R u65 Z26 65)⟩,⟨Z1138,(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103),Z7523,Z1138⟩,⟨Z2050,(R (R Z5400 u60 60) u84 84),Z2050,Z2050⟩,⟨Z2874,(R (R Z5745 u96 96) u112 112),Z2874,Z2874⟩⟩,⟨⟨(R u1 Z200 1),(R Z4202 u79 79),Z6909,(R u1 Z200 1)⟩,⟨(R Z1355 u122 122),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R Z7633 u24 24),(R Z1355 u122 122)⟩,⟨(R u109 Z2316 109),Z5493,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),Z3083,Z3083⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4390 u39 39) u103 103),(R Z7112 u24 24),(R u78 Z503 78)⟩,⟨(R u93 Z1497 93),(R Z5223 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2531 49),(R Z5577 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3327,Z6080,Z3327,Z3327⟩⟩,⟨⟨Z929,Z4606,Z7311,Z929⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5295 u60 60) u79 79),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2749,(R (R Z5660 u60 60) u96 96),Z2749,Z2749⟩,⟨Z3591,Z6428,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3857,Z6795,(R u1 Z45 1)⟩,⟨Z1177,(R (R Z4797 u72 72) u84 84),(R Z7554 u122 122),Z1177⟩,⟨(R u44 Z2139 44),Z5425,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u49 Z2895 49),(R (R (R Z5766 u36 36) u39 39) u103 103),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4236 u79 79) u112 112),(R Z6989 u122 122),(R u78 Z290 78)⟩,⟨Z1382,(R (R Z4871 u72 72) u112 112),(R Z7661 u24 24),Z1382⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5516 u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5849,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z546 76),Z4456,(R Z7149 u122 122),(R u76 Z546 76)⟩,⟨(R u29 Z1554 29),(R Z5243 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R Z5599 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3385,Z6148,Z3385,Z3385⟩⟩,⟨⟨Z980,(R (R Z4636 u39 39) u103 103),Z7330,Z980⟩,⟨Z1854,(R (R Z5311 u60 60) u79 79),Z1854,Z1854⟩,⟨Z2773,(R (R (R Z5682 u39 39) u103 103) u112 112),Z2773,Z2773⟩,⟨Z3642,(R (R Z6489 u24 24) u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z6818 u24 24),(R u1 Z92 1)⟩,⟨Z1231,(R (R Z4815 u72 72) u96 96),Z7578,Z1231⟩,⟨(R u44 Z2197 44),(R (R Z5446 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3012,(R (R Z5792 u39 39) u103 103),Z3012,Z3012⟩⟩,⟨⟨Z354,(R (R Z4275 u36 36) u84 84),(R Z7056 u24 24),Z354⟩,⟨Z1407,(R Z4888 u72 72),Z7697,Z1407⟩,⟨(R u49 Z2490 49),(R Z5538 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3234 u64 64),(R Z5870 u60 60),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z7215 u24 24),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z5620 u112 112),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3488,(R Z6224 u122 122),Z3488,Z3488⟩⟩,⟨⟨Z1009,(R Z4662 u60 60),Z7362,Z1009⟩,⟨Z1924,(R (R Z5353 u36 36) u84 84),Z1924,Z1924⟩,⟨Z2792,(R Z5706 u60 60),Z2792,Z2792⟩,⟨Z3732,Z6539,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3797,(R Z6628 u64 64),(R u1 Z9 1)⟩,⟨(R Z1118 u24 24),Z4718,(R Z7507 u24 24),(R Z1118 u24 24)⟩,⟨Z1968,(R (R Z5385 u84 84) u112 112),Z1968,Z1968⟩,⟨Z2841,(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),Z2841,Z2841⟩⟩,⟨⟨Z153,(R Z4034 u72 72),Z6852,Z153⟩,⟨Z1322,(R Z4837 u72 72),Z7603,Z1322⟩,⟨(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60),Z5479,(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2266 u12 12) u36 36) 44) u60 60)⟩,⟨Z3038,(R (R Z5817 u39 39) u103 103),Z3038,Z3038⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4320,Z7096,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1474 29),(R Z5209 u79 79),Z7789,(R u29 Z1474 29)⟩,⟨(R u113 Z2517 113),(R (R Z5564 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z6020 u122 122),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z894,(R Z4587 u36 36),Z7246,Z894⟩,⟨Z1749,(R Z5283 u79 79),Z1749,Z1749⟩,⟨(R u49 Z2693 49),(R Z5643 u112 112),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3538,Z6372,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R Z6719 u24 24),(R u65 Z30 65)⟩,⟨Z1144,(R (R (R Z4781 u60 60) u72 72) u79 79),Z7533,Z1144⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5408 u84 84) u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2879,(R (R Z5750 u60 60) u96 96),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4210 u79 79) u96 96),(R Z6947 u24 24),(R u65 Z226 65)⟩,⟨(R Z1359 u122 122),(R (R (R Z4856 u60 60) u72 72) u96 96),(R Z7638 u24 24),(R Z1359 u122 122)⟩,⟨(R u109 Z2322 109),(R Z5499 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3099 u108 108) u122 122),(R (R Z5833 u39 39) u103 103),(R (R Z3099 u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨Z524,Z4414,Z7119,Z524⟩,⟨(R u29 Z1502 29),(R Z5228 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2551 113),Z5582,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,Z6096,Z3341,Z3341⟩⟩,⟨⟨(R Z933 u84 84),Z4619,Z7316,(R Z933 u84 84)⟩,⟨Z1800,(R Z5299 u79 79),Z1800,Z1800⟩,⟨Z2754,(R (R Z5667 u36 36) u112 112),Z2754,Z2754⟩,⟨Z3615,Z6444,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z6803 u122 122),(R u65 Z65 65)⟩,⟨Z1181,(R Z4801 u72 72),Z7559,Z1181⟩,⟨(R u44 Z2152 44),Z5430,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2942 u122 122),(R (R Z5771 u36 36) u60 60),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z300,(R (R Z4243 u60 60) u79 79),(R Z7013 u122 122),Z300⟩,⟨Z1391,(R Z4875 u72 72),(R (R Z7677 u24 24) u64 64),Z1391⟩,⟨Z2382,Z5523,Z2382,Z2382⟩,⟨(R Z3181 u64 64),(R Z5853 u112 112),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z558,Z4468,Z7186,Z558⟩,⟨(R u29 Z1564 29),(R (R Z5247 u79 79) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R Z5604 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3413,Z6164,Z3413,Z3413⟩⟩,⟨⟨(R Z985 u84 84),(R (R (R Z4640 u39 39) u60 60) u103 103),(R Z7334 u24 24),(R Z985 u84 84)⟩,⟨Z1863,(R Z5320 u84 84),Z1863,Z1863⟩,⟨Z2777,(R Z5688 u112 112),Z2777,Z2777⟩,⟨Z3649,Z6504,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3984 u72 72) u79 79),(R Z6823 u24 24),(R u1 Z102 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4819 u72 72),Z7584,(R (R Z1251 u72 72) u96 96)⟩,⟨Z2209,(R (R (R Z5456 u39 39) u96 96) u103 103),Z2209,Z2209⟩,⟨Z3018,(R Z5797 u112 112),Z3018,Z3018⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4282 u39 39) u84 84) u103 103),Z7062,(R (R Z374 u16 16) u24 24)⟩,⟨Z1411,(R (R Z4896 u72 72) u112 112),(R Z7704 u64 64),Z1411⟩,⟨(R u49 Z2494 49),(R Z5542 u36 36),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3244,Z5938,Z3244,Z3244⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4536 u96 96) u112 112),Z7219,(R u80 (R u78 Z712 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5264 u79 79) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2654 u36 36) u60 60),Z5624,(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩,⟨Z3496,(R Z6248 u24 24),Z3496,Z3496⟩⟩,⟨⟨(R u29 Z1050 29),Z4669,(R Z7489 u24 24),(R u29 Z1050 29)⟩,⟨Z1937,(R Z5361 u84 84),Z1937,Z1937⟩,⟨Z2809,(R (R Z5710 u36 36) u96 96),Z2809,Z2809⟩,⟨Z3741,Z6556,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,Z6668,(R u1 Z18 1)⟩,⟨Z1124,(R (R (R Z4768 u72 72) u79 79) u84 84),Z7512,Z1124⟩,⟨Z1973,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1973,Z1973⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z5735 u60 60) u96 96),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z4046 u72 72),Z6861,(R (R Z165 u12 12) u36 36)⟩,⟨Z1329,(R Z4842 u72 72),(R Z7609 u122 122),Z1329⟩,⟨(R u45 Z2300 45),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3044,(R (R Z5821 u39 39) u103 103),Z3044,Z3044⟩⟩,⟨⟨(R u78 Z492 78),Z4342,Z7101,(R u78 Z492 78)⟩,⟨(R u93 Z1485 93),(R (R (R Z5214 u39 39) u79 79) u103 103),Z7810,(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),Z5568,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,Z6036,Z3318,Z3318⟩⟩,⟨⟨Z902,(R (R Z4592 u39 39) u103 103),Z7266,Z902⟩,⟨Z1756,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2720 113),Z5649,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3572,(R Z6392 u122 122),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,Z6754,(R u1 Z37 1)⟩,⟨Z1148,(R (R Z4787 u72 72) u84 84),Z7537,Z1148⟩,⟨(R u45 Z2084 45),(R (R Z5412 u60 60) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,(R Z5754 u36 36),Z2883,Z2883⟩⟩,⟨⟨Z247,(R (R (R Z4222 u39 39) u79 79) u103 103),(R Z6959 u24 24),Z247⟩,⟨Z1368,(R (R (R (R Z4860 u36 36) u39 39) u72 72) u103 103),(R (R Z7642 u24 24) u64 64),Z1368⟩,⟨Z2329,(R Z5503 u60 60),Z2329,Z2329⟩,⟨(R Z3103 u108 108),(R (R Z5837 u39 39) u103 103),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z531,(R Z4430 u36 36),(R Z7127 u64 64),Z531⟩,⟨(R u29 Z1509 29),(R (R Z5232 u60 60) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2558 113),Z5589,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,Z6115,Z3357,Z3357⟩⟩,⟨⟨Z945,(R (R Z4627 u39 39) u103 103),(R Z7320 u24 24),Z945⟩,⟨(R Z1814 u103 103),(R (R Z5303 u79 79) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2762,Z5673,Z2762,Z2762⟩,⟨Z3619,(R Z6456 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,Z6807,(R u65 Z69 65)⟩,⟨Z1191,(R (R (R Z4805 u39 39) u72 72) u103 103),(R Z7568 u24 24),Z1191⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5435 u39 39) u103 103),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z2965,(R Z5778 u36 36),Z2965,Z2965⟩⟩,⟨⟨Z308,(R Z4252 u79 79),(R Z7030 u64 64),Z308⟩,⟨Z1396,(R (R (R Z4879 u39 39) u72 72) u103 103),(R (R Z7682 u24 24) u122 122),Z1396⟩,⟨(R u45 Z2394 45),(R Z5527 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3206 u122 122),Z5859,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u76 Z594 76),Z4488,Z7205,(R u76 Z594 76)⟩,⟨(R u29 Z1568 29),(R Z5251 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),(R Z5611 u36 36),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3427,Z6184,Z3427,Z3427⟩⟩,⟨⟨Z992,(R (R Z4644 u39 39) u103 103),(R (R Z7340 u24 24) u122 122),Z992⟩,⟨(R Z1868 u108 108),(R (R Z5330 u36 36) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2781,Z5694,Z2781,Z2781⟩,⟨Z3672,(R Z6524 u122 122),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4006 u72 72) u96 96),Z6829,(R u65 Z116 65)⟩,⟨(R u29 Z1255 29),(R (R Z4823 u60 60) u72 72),Z7588,(R u29 Z1255 29)⟩,⟨Z2232,(R (R Z5461 u60 60) u96 96),Z2232,Z2232⟩,⟨(R Z3023 u60 60),Z5801,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4294 u84 84) u112 112),Z7066,(R u1 Z408 1)⟩,⟨Z1415,(R Z4900 u72 72),(R Z7726 u64 64),Z1415⟩,⟨(R u49 Z2505 49),Z5552,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,Z5964,Z3258,Z3258⟩⟩,⟨⟨(R Z747 u16 16),(R Z4546 u96 96),Z7225,(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5268 u36 36) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R (R Z5628 u39 39) u103 103),Z2665,Z2665⟩,⟨Z3503,Z6272,Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1070 93),Z4680,Z7493,(R u93 Z1070 93)⟩,⟨Z1945,(R (R (R Z5370 u60 60) u84 84) u96 96),Z1945,Z1945⟩,⟨Z2818,(R (R Z5715 u36 36) u96 96),Z2818,Z2818⟩,⟨Z3761,Z6572,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,Z6684,(R u65 Z22 65)⟩,⟨Z1134,(R (R Z4772 u72 72) u79 79),(R Z7519 u122 122),Z1134⟩,⟨Z2030,(R (R (R Z5395 u39 39) u84 84) u103 103),Z2030,Z2030⟩,⟨Z2868,(R (R Z5740 u60 60) u96 96),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z182 76),(R Z4193 u79 79),(R Z6881 u122 122),(R u76 Z182 76)⟩,⟨Z1344,(R Z4847 u72 72),Z7625,Z1344⟩,⟨(R u45 Z2312 45),Z5488,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3048,(R (R (R Z5825 u39 39) u60 60) u103 103),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z499 76),Z4370,(R Z7106 u64 64),(R u76 Z499 76)⟩,⟨(R u93 Z1490 93),(R Z5218 u79 79),Z7844,(R u93 Z1490 93)⟩,⟨(R u49 Z2527 49),(R Z5572 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3323,Z6060,Z3323,Z3323⟩⟩,⟨⟨Z908,Z4600,Z7307,Z908⟩,⟨Z1762,(R (R (R Z5291 u39 39) u79 79) u103 103),Z1762,Z1762⟩,⟨Z2742,(R Z5654 u96 96),Z2742,Z2742⟩,⟨Z3582,Z6408,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3852,Z6762,(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),(R (R Z4792 u72 72) u84 84),Z7542,(R Z1169 u24 24)⟩,⟨(R u109 Z2121 109),Z5419,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2889,(R (R (R Z5762 u36 36) u39 39) u103 103),Z2889,Z2889⟩⟩,⟨⟨(R Z272 u14 14),(R Z4228 u79 79),(R Z6974 u24 24),(R Z272 u14 14)⟩,⟨Z1375,(R (R Z4866 u36 36) u72 72),(R Z7654 u24 24),Z1375⟩,⟨(R u45 Z2335 45),Z5508,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5843 u112 112),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z537 u12 12),Z4442,Z7139,(R Z537 u12 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5238 u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2577 49),(R Z5593 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3378,Z6128,Z3378,Z3378⟩⟩,⟨⟨Z959,(R (R (R Z4632 u39 39) u103 103) u112 112),Z7326,Z959⟩,⟨Z1847,(R (R Z5307 u60 60) u79 79),Z1847,Z1847⟩,⟨Z2769,Z5678,Z2769,Z2769⟩,⟨Z3635,(R Z6476 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z6814,Z88⟩,⟨Z1197,(R (R Z4810 u60 60) u72 72),(R Z7574 u24 24),Z1197⟩,⟨(R Z2187 u122 122),Z5442,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2970 u60 60),(R Z5788 u36 36),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4264 u84 84),Z7045,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1403,(R (R Z4884 u72 72) u112 112),Z7688,Z1403⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z5534 u39 39) u96 96) u103 103),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3211,(R Z5864 u112 112),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4512,Z7210,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5255 u60 60) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2615 113),(R Z5616 u36 36),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,Z6200,Z3463,Z3463⟩⟩,⟨⟨Z999,Z4652,(R Z7350 u122 122),Z999⟩,⟨(R u109 Z1905 109),(R (R Z5342 u36 36) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2785,(R Z5700 u112 112),Z2785,Z2785⟩,⟨Z3725,(R Z6532 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4016 u72 72),Z6835,(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R (R Z4827 u72 72) u96 96),Z7593,(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),(R (R (R Z5465 u36 36) u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3029,(R Z5807 u112 112),Z3029,Z3029⟩⟩,⟨⟨(R u65 Z446 65),(R Z4300 u84 84),Z7085,(R u65 Z446 65)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5193 u79 79) u84 84),(R Z7730 u122 122),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u113 Z2509 113),(R Z5556 u60 60),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R Z5984 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4561 u36 36),(R Z7232 u24 24),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R (R (R Z5274 u36 36) u60 60) u79 79),Z1712,Z1712⟩,⟨Z2675,Z5632,Z2675,Z2675⟩,⟨Z3521,Z6288,Z3521,Z3521⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4694 u112 112),(R Z7498 u122 122),(R u93 Z1083 93)⟩,⟨Z1956,(R (R Z5376 u36 36) u84 84),Z1956,Z1956⟩,⟨Z2831,(R Z5721 u96 96),Z2831,Z2831⟩,⟨Z3765,(R Z6592 u122 122),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,Z6616,(R u1 Z6 1)⟩,⟨Z1114,(R Z4706 u112 112),(R Z7503 u24 24),Z1114⟩,⟨Z1964,(R (R Z5381 u36 36) u84 84),Z1964,Z1964⟩,⟨(R Z2838 u103 103),(R (R (R Z5726 u39 39) u96 96) u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z139,(R Z4028 u72 72),Z6840,Z139⟩,⟨Z1316,(R Z4834 u72 72),Z7600,Z1316⟩,⟨Z2241,(R Z5476 u112 112),Z2241,Z2241⟩,⟨Z3034,Z5813,Z3034,Z3034⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4310 u84 84),Z7093,(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5206 u79 79) u84 84),Z7761,(R (R Z1461 u84 84) u96 96)⟩,⟨(R u113 Z2514 113),(R (R (R Z5561 u39 39) u103 103) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3311 u112 112),Z6008,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4576 u36 36),Z7243,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u36 36),(R (R Z5280 u79 79) u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2680 u84 84),Z5639,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3531,Z6364,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z6704 u122 122),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z4777 u72 72) u79 79),Z7525,Z1140⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z5401 u84 84),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2875,(R (R Z5746 u96 96) u112 112),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z201 1),(R Z4204 u79 79),Z6918,(R u1 Z201 1)⟩,⟨(R Z1356 u122 122),(R (R Z4852 u72 72) u96 96),(R Z7634 u24 24),(R Z1356 u122 122)⟩,⟨(R u109 Z2318 109),Z5495,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3085,(R (R (R Z5830 u39 39) u103 103) u112 112),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z504 78),(R Z4402 u112 112),(R Z7116 u24 24),(R u78 Z504 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5224 u79 79) u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2532 49),(R (R Z5578 u60 60) u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,Z6084,Z3328,Z3328⟩⟩,⟨⟨(R Z930 u84 84),Z4608,Z7312,(R Z930 u84 84)⟩,⟨(R Z1789 u36 36),(R Z5296 u79 79),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2750,(R Z5661 u96 96),Z2750,Z2750⟩,⟨Z3595,Z6432,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z6797,(R u65 Z62 65)⟩,⟨Z1178,(R (R Z4798 u72 72) u84 84),Z7555,Z1178⟩,⟨(R u44 Z2140 44),(R Z5426 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2933 113),(R (R (R Z5767 u36 36) u39 39) u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4238 u79 79),Z6990,(R u78 Z291 78)⟩,⟨Z1383,(R Z4872 u72 72),(R Z7662 u24 24),Z1383⟩,⟨(R u109 Z2363 109),Z5519,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z5850 u60 60),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z547 76),(R Z4458 u60 60),(R Z7151 u64 64),(R u76 Z547 76)⟩,⟨(R u29 Z1555 29),(R (R Z5244 u60 60) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,Z6152,Z3388,Z3388⟩⟩,⟨⟨Z981,(R (R (R Z4637 u39 39) u60 60) u103 103),(R Z7331 u64 64),Z981⟩,⟨Z1856,(R Z5312 u79 79),Z1856,Z1856⟩,⟨Z2774,(R (R Z5683 u39 39) u103 103),Z2774,Z2774⟩,⟨Z3644,(R (R Z6492 u24 24) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3943 u39 39) u103 103),(R Z6819 u24 24),(R u1 Z99 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R Z4816 u36 36) u72 72),Z7579,(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u44 Z2198 44),Z5447,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3015,(R (R (R Z5793 u39 39) u60 60) u103 103),Z3015,Z3015⟩⟩,⟨⟨Z357,(R (R Z4276 u36 36) u84 84),Z7058,Z357⟩,⟨Z1408,(R (R Z4891 u60 60) u72 72),Z7700,Z1408⟩,⟨(R u49 Z2491 49),(R (R Z5539 u60 60) u96 96),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3235 u64 64),Z5871,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4524 u39 39) u96 96) u103 103),Z7216,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5261 u79 79) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2651 u36 36),Z5621,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3489,(R Z6232 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4663 u60 60),(R Z7369 u64 64),(R Z1011 u24 24)⟩,⟨Z1927,(R (R Z5358 u84 84) u112 112),Z1927,Z1927⟩,⟨Z2796,Z5707,Z2796,Z2796⟩,⟨Z3733,Z6540,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,Z6656,(R u1 Z10 1)⟩,⟨(R Z1119 u24 24),Z4719,(R (R Z7509 u24 24) u122 122),(R Z1119 u24 24)⟩,⟨Z1969,(R Z5386 u84 84),Z1969,Z1969⟩,⟨Z2843,(R (R (R Z5730 u39 39) u96 96) u103 103),Z2843,Z2843⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z4037 u60 60) u72 72),(R Z6853 u122 122),(R Z162 u12 12)⟩,⟨Z1323,(R (R Z4838 u72 72) u96 96),Z7606,Z1323⟩,⟨(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60),Z5480,(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60),(R (R u44 (R (R Z2267 u12 12) u36 36) 44) u60 60)⟩,⟨Z3041,(R (R (R Z5818 u39 39) u103 103) u112 112),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z488 76),(R Z4326 u96 96),Z7097,(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),(R Z5210 u79 79),(R Z7805 u122 122),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),(R (R Z5565 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3315 u96 96) u112 112),Z6024,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z897,(R (R Z4589 u39 39) u103 103),(R Z7247 u64 64),Z897⟩,⟨Z1750,(R Z5284 u79 79),Z1750,Z1750⟩,⟨(R u49 Z2694 49),(R (R Z5644 u60 60) u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3540,Z6380,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R Z6736 u24 24),(R u65 Z34 65)⟩,⟨Z1145,(R (R Z4782 u72 72) u79 79),Z7534,Z1145⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z5409 u60 60) u84 84) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2880,(R (R Z5751 u60 60) u96 96),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4216 u36 36) u79 79),Z6950,(R u65 Z232 65)⟩,⟨Z1360,(R (R Z4857 u72 72) u96 96),(R Z7639 u24 24),Z1360⟩,⟨(R u109 Z2323 109),(R (R Z5500 u60 60) u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u122 122),(R (R Z5834 u39 39) u103 103),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z525,Z4418,Z7120,Z525⟩,⟨(R u29 Z1504 29),(R Z5229 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2552 113),Z5583,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z6100 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z934,Z4620,(R Z7317 u122 122),Z934⟩,⟨Z1811,(R (R Z5300 u60 60) u79 79),Z1811,Z1811⟩,⟨Z2756,(R (R Z5669 u36 36) u60 60),Z2756,Z2756⟩,⟨Z3616,(R Z6448 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z6804,(R u65 Z66 65)⟩,⟨Z1182,(R (R Z4802 u72 72) u96 96),(R Z7561 u122 122),Z1182⟩,⟨Z2156,Z5431,Z2156,Z2156⟩,⟨Z2952,(R Z5772 u36 36),Z2952,Z2952⟩⟩,⟨⟨Z302,(R Z4246 u79 79),Z7014,Z302⟩,⟨Z1393,(R (R (R Z4876 u39 39) u72 72) u103 103),(R (R Z7679 u24 24) u122 122),Z1393⟩,⟨(R u45 Z2383 45),(R (R Z5524 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3182 u64 64),(R (R Z5854 u60 60) u112 112),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4470 u96 96),Z7202,(R Z564 u79 79)⟩,⟨(R u29 Z1565 29),(R (R Z5248 u36 36) u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R Z5608 u36 36),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3417,(R Z6168 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4641 u39 39) u103 103),(R Z7335 u24 24),(R Z986 u84 84)⟩,⟨(R Z1865 u108 108),(R (R Z5322 u84 84) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,(R Z5690 u60 60),Z2778,Z2778⟩,⟨Z3651,Z6512,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3986 u72 72) u84 84),(R (R Z6826 u24 24) u122 122),(R u1 Z103 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u96 96),(R Z4820 u72 72),(R Z7585 u122 122),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨Z2229,(R Z5457 u96 96),Z2229,Z2229⟩,⟨(R Z3020 u60 60),Z5798,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4288 u84 84),Z7063,(R (R Z377 u16 16) u24 24)⟩,⟨Z1412,(R (R Z4897 u72 72) u112 112),(R Z7711 u64 64),Z1412⟩,⟨(R u49 Z2496 49),(R (R (R Z5543 u36 36) u39 39) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3245,(R Z5942 u122 122),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z714 78),(R Z4538 u96 96),Z7221,(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5265 u60 60) u79 79) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2659,(R (R Z5625 u39 39) u103 103),Z2659,Z2659⟩,⟨Z3498,Z6252,Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1051 29),Z4670,Z7490,(R u29 Z1051 29)⟩,⟨Z1940,(R (R (R Z5363 u36 36) u84 84) u96 96),Z1940,Z1940⟩,⟨(R Z2810 u39 39),(R (R Z5711 u36 36) u96 96),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3756,(R Z6560 u122 122),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z6672 u64 64),(R u65 Z19 65)⟩,⟨Z1127,(R (R Z4769 u72 72) u79 79),Z7513,Z1127⟩,⟨Z1974,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z1974,Z1974⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z5736 u96 96),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R Z4048 u72 72),(R Z6862 u64 64),(R (R Z166 u12 12) u36 36)⟩,⟨Z1330,(R (R Z4844 u72 72) u112 112),Z7610,Z1330⟩,⟨(R u45 Z2301 45),(R (R Z5484 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3045,(R (R Z5822 u39 39) u103 103),Z3045,Z3045⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4349 u112 112),Z7102,(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1486 93),(R Z5215 u79 79),(R Z7811 u64 64),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),(R Z5569 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z6048,Z3319,Z3319⟩⟩,⟨⟨Z904,Z4593,(R Z7271 u64 64),Z904⟩,⟨Z1759,(R (R (R Z5288 u39 39) u79 79) u103 103),Z1759,Z1759⟩,⟨Z2731,(R Z5650 u60 60),Z2731,Z2731⟩,⟨Z3574,Z6396,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,Z6755,(R u1 Z38 1)⟩,⟨Z1161,(R (R (R Z4789 u36 36) u72 72) u84 84),(R Z7538 u64 64),Z1161⟩,⟨(R u109 Z2110 109),(R Z5413 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,(R Z5757 u36 36),Z2884,Z2884⟩⟩,⟨⟨Z263,(R (R (R Z4223 u39 39) u79 79) u103 103),Z6960,Z263⟩,⟨Z1369,(R (R (R Z4863 u36 36) u72 72) u112 112),(R Z7643 u24 24),Z1369⟩,⟨(R u45 Z2330 45),Z5504,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u108 108) u122 122),(R Z5840 u60 60),(R (R Z3104 u108 108) u122 122),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4432 u36 36),Z7128,(R Z533 u12 12)⟩,⟨(R u93 Z1531 93),(R Z5233 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2574 u122 122),(R (R Z5590 u39 39) u103 103),(R Z2574 u122 122),(R Z2574 u122 122)⟩,⟨Z3359,Z6116,Z3359,Z3359⟩⟩,⟨⟨Z953,(R (R (R Z4629 u39 39) u103 103) u112 112),Z7322,Z953⟩,⟨Z1815,(R (R (R Z5304 u60 60) u79 79) u112 112),Z1815,Z1815⟩,⟨Z2763,(R Z5675 u112 112),Z2763,Z2763⟩,⟨Z3620,(R Z6460 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,Z6808,(R u65 Z70 65)⟩,⟨Z1193,(R Z4806 u72 72),(R Z7569 u24 24),Z1193⟩,⟨(R Z2184 u108 108),Z5437,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2966,(R (R Z5782 u36 36) u112 112),Z2966,Z2966⟩⟩,⟨⟨Z314,(R Z4254 u84 84),Z7039,Z314⟩,⟨Z1400,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),(R (R Z7685 u24 24) u122 122),Z1400⟩,⟨(R u45 Z2395 45),Z5528,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u122 122),(R Z5860 u60 60),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4496 u112 112),Z7206,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5252 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),(R Z5613 u36 36),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3430,(R Z6188 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z993,(R (R Z4646 u39 39) u103 103),(R Z7341 u24 24),Z993⟩,⟨(R Z1869 u108 108),(R (R Z5335 u84 84) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2782,(R Z5695 u60 60),Z2782,Z2782⟩,⟨Z3675,Z6528,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4012 u36 36) u72 72),Z6830,(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R Z4824 u72 72),Z7589,(R u93 Z1281 93)⟩,⟨Z2233,(R Z5462 u96 96),Z2233,Z2233⟩,⟨(R Z3024 u60 60),Z5803,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4296 u84 84) u112 112),Z7082,(R u65 Z434 65)⟩,⟨Z1418,(R (R Z4901 u60 60) u72 72),(R Z7727 u122 122),Z1418⟩,⟨(R u113 Z2506 113),Z5553,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3259,Z5968,Z3259,Z3259⟩⟩,⟨⟨(R Z748 u16 16),(R Z4550 u96 96),(R Z7227 u24 24),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5269 u36 36) u39 39) u79 79) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R (R (R Z5629 u39 39) u60 60) u103 103),Z2666,Z2666⟩,⟨Z3505,Z6276,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4683 u60 60),Z7495,(R u93 Z1076 93)⟩,⟨Z1946,(R (R Z5373 u36 36) u84 84),Z1946,Z1946⟩,⟨Z2820,(R (R Z5716 u36 36) u96 96),Z2820,Z2820⟩,⟨Z3762,Z6580,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z6688 u64 64),(R u65 Z23 65)⟩,⟨Z1135,(R (R (R Z4773 u72 72) u79 79) u96 96),Z7520,Z1135⟩,⟨Z2044,(R Z5397 u84 84),Z2044,Z2044⟩,⟨Z2871,(R Z5741 u96 96),Z2871,Z2871⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4196 u79 79),Z6887,(R (R Z190 u72 72) u84 84)⟩,⟨Z1347,(R Z4848 u72 72),(R Z7627 u122 122),Z1347⟩,⟨(R u109 Z2313 109),Z5490,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R (R Z5826 u39 39) u103 103),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z500 76),(R Z4378 u96 96),(R Z7107 u24 24),(R u76 Z500 76)⟩,⟨(R u93 Z1492 93),(R (R Z5219 u60 60) u79 79),(R Z7846 u122 122),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),Z5573,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,Z6064,Z3324,Z3324⟩⟩,⟨⟨Z926,(R Z4602 u112 112),(R Z7308 u24 24),Z926⟩,⟨Z1763,(R Z5292 u79 79),Z1763,Z1763⟩,⟨Z2743,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2743,Z2743⟩,⟨Z3585,Z6412,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z6768,(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),(R (R (R Z4794 u72 72) u84 84) u112 112),(R Z7543 u122 122),(R Z1170 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5420 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2890,(R (R (R (R Z5763 u36 36) u39 39) u103 103) u112 112),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z281 78),(R Z4230 u79 79),(R (R Z6981 u24 24) u64 64),(R u78 Z281 78)⟩,⟨Z1376,(R (R Z4867 u36 36) u72 72),(R Z7655 u24 24),Z1376⟩,⟨(R u45 Z2337 45),(R Z5511 u36 36),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5846 u112 112),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z538,Z4448,Z7140,Z538⟩,⟨(R u93 Z1535 93),(R (R (R Z5239 u39 39) u79 79) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),Z5596,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3380,Z6132,Z3380,Z3380⟩⟩,⟨⟨Z960,(R (R Z4633 u39 39) u103 103),Z7327,Z960⟩,⟨Z1848,(R Z5308 u79 79),Z1848,Z1848⟩,⟨Z2770,Z5679,Z2770,Z2770⟩,⟨Z3637,(R Z6480 u24 24),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R Z6815 u122 122),(R u1 Z89 1)⟩,⟨Z1198,(R Z4811 u72 72),(R (R Z7575 u24 24) u122 122),Z1198⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5443 u96 96),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z2972 u60 60),(R (R Z5789 u39 39) u103 103),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4266 u84 84),(R Z7052 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1404,(R Z4885 u72 72),(R Z7694 u122 122),Z1404⟩,⟨(R u44 Z2440 44),(R Z5535 u96 96),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3228,(R Z5865 u112 112),Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4518 u96 96),(R Z7212 u122 122),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5256 u79 79),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2616 113),(R (R Z5617 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,Z6204,Z3464,Z3464⟩⟩,⟨⟨Z1003,(R Z4656 u112 112),Z7351,Z1003⟩,⟨(R u109 Z1906 109),(R Z5345 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,(R Z5701 u112 112),Z2786,Z2786⟩,⟨Z3726,Z6535,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z6836 u122 122),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R Z4829 u72 72),(R Z7594 u122 122),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R Z5466 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3030,(R Z5809 u112 112),Z3030,Z3030⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4302 u60 60) u84 84),Z7086,(R u65 Z452 65)⟩,⟨(R u76 Z1442 76),(R (R (R (R Z5200 u39 39) u79 79) u84 84) u103 103),(R (R Z7731 u64 64) u122 122),(R u76 Z1442 76)⟩,⟨(R u113 Z2510 113),Z5557,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3291,Z5988,Z3291,Z3291⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4564 u36 36),(R Z7236 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R (R Z5276 u36 36) u79 79),Z1729,Z1729⟩,⟨(R Z2676 u84 84),Z5634,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3524,(R Z6292 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z1091,(R Z4696 u112 112),Z7499,Z1091⟩,⟨Z1957,(R (R (R Z5377 u36 36) u84 84) u112 112),Z1957,Z1957⟩,⟨(R Z2834 u103 103),(R (R Z5722 u60 60) u96 96),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3767,Z6596,Z3767,Z3767⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38813 ok38813)
