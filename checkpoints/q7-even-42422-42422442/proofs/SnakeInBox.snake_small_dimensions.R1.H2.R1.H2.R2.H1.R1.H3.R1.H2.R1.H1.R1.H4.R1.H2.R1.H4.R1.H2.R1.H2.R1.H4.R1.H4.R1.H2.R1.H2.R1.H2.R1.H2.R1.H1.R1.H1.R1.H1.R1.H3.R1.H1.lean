import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 7969822192339821985828) (lf 57349)) (node (lf 119307280490633) (lf 7527028272577902870556) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953542185) (lf 747682759421771784) (lf 35737953542185) (lf 35737953542185)) (node (lf 12765570287955020955674) (lf 7969822176946659196936) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 79791760605864921497911300) (lf 3506497) (lf 8560262128882793775160) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 7896107270340352737310) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1564735) (lf 1107970730417373204) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 828739302619283468) (lf 7852597349) (lf 7852597349))) (node (node (lf 1171471) (lf 6198790635077291409424) (lf 8707908156658962727000) (lf 1171471)) (node (lf 15906218125) (lf 98967589650476) (lf 15906218125) (lf 15906218125)) (node (lf 48933166964745) (lf 1130512369261789222) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1153030366190682132) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626117) (lf 117657408552976) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 8265006136212335362102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535388905489) (lf 1130538761970434152) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679221) (lf 107764488110136) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 9076689887159191650340) (lf 2483101701)) (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 1107970729612066824) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 1153030365385375752) (lf 1810525) (lf 1810525))) (node (node (lf 110511187435657) (lf 3457357) (lf 7969885260326791331908) (lf 110511187435657)) (node (lf 10920940896786378440712) (lf 94569274638376) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1441187619047702584) (lf 1130538756467507222) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 90169483231246) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 7526983229984559317008) (lf 11745239183) (lf 11745239183)) (node (lf 16040452239) (lf 112161729380396) (lf 16040452239) (lf 16040452239)) (node (lf 119310502125705) (lf 1130533261190987832) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994218402152652) (lf 127553416003606) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 84023517546408279848181778) (lf 7895963151853741735960) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 134702322458773) (lf 8855337980866691924032) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055269986450) (lf 7305541231908302716936) (lf 133055269986450) (lf 133055269986450)) (node (lf 7986913385) (lf 135253084520516) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 7969822193439333613606) (lf 13221666949)) (node (lf 105014031999119) (lf 6715371534432717832222) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 1044920335097200652) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1153055654153191432) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 8781713136357328388164) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 1459221259950268420) (lf 15570526312) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15638257831) (lf 9076897040647423164430) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080250851336) (lf 94567664025616) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16174669969) (lf 7896107279136445759534) (lf 16174669969) (lf 16174669969)) (node (lf 1663115) (lf 1130537660042870852) (lf 1663115) (lf 1663115)) (node (lf 1080995317913796782) (lf 1153012774138593302) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 98966247473176) (lf 100615985488007) (lf 100615985488007)) (node (lf 93696104730989123407855638) (lf 1638472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 9076473698983914684424) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790460) (lf 2097232) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 7969876246530466807864) (lf 13355786375)) (node (lf 125906229502117) (lf 8855220868584682405918) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 1130531059349127182) (lf 4362575925) (lf 4362575925)) (node (lf 1153045214564942040) (lf 129751768203276) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321394720901) (lf 3457393) (lf 1153049061244076102) (lf 86321394720901)) (node (lf 1417261) (lf 8855355982071061905448) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 882795697320525860) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404873) (lf 17181081620) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475229286544) (lf 8265006135112823734324) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 990904631520952460) (lf 138004547862608) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177961) (lf 129753378816036) (lf 16175177961) (lf 16175177961))) (node (node (lf 48932092846103) (lf 117657945423896) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 6789140484234552836104) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326211) (lf 17181818990) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 9002839860469435924516) (lf 155659)) (node (lf 972861642219094152) (lf 6715389547731715719196) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639465) (lf 882790748243132424) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 1153022668803866632) (lf 2056413) (lf 2056413))) (node (node (lf 84122371432583) (lf 3195205) (lf 9076770962947600744504) (lf 84122371432583)) (node (lf 1035927981531652230) (lf 8265060166213724373022) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4228309039) (lf 16845553686) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 9002839847275296391180) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750411) (lf 7895891089861657165840) (lf 9003074076237361938520) (lf 25840603750411)) (node (lf 61027123585063) (lf 8855256905078282829868) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535120437257) (lf 1130533259983028262) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 140747421122580) (lf 7315742765) (lf 7315742765))) (node (node (lf 810731505810817156) (lf 6715317487938654404632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 109963377180726) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 1130537662727225452) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443654324) (lf 127555697705016) (lf 16443654324) (lf 16443654324)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 8781623046772594769956) (lf 4630618117)) (node (lf 103914386137229) (lf 105563585773596) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115288604825) (lf 1130481581190922252) (lf 106115288604825) (lf 106115288604825)) (node (lf 761933) (lf 1098953083654373384) (lf 761933) (lf 761933))) (node (node (lf 7379382255801213173892) (lf 3342673) (lf 972885277557784644) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 95668786282536) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575609) (lf 16845684774) (lf 12953575609) (lf 12953575609)) (node (lf 7449944167) (lf 118756785979406) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 6346436645261274316816) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746023) (lf 1409068) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595131529) (lf 1130538758749208632) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 135249997512726) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87421443301523) (lf 7084324427007554584600) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 112163071557696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 78074452492296) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986815033) (lf 127556637229126) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1153022670817132582) (lf 1543577607)) (node (lf 999903581552459918) (lf 92369580261406) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056381) (lf 1107970729880502284) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 82472767504396) (lf 1826975) (lf 1826975))) (node (node (lf 24740957921293) (lf 3211625) (lf 972886377069412422) (lf 24740957921293)) (node (lf 128105521160329) (lf 8265006128515753967656) (lf 128105521160329) (lf 128105521160329)) (node (lf 125907840311429) (lf 16846274670) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 90169885884436) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956873) (lf 95667175669776) (lf 9731956873) (lf 9731956873)) (node (lf 12953428113) (lf 112161863598126) (lf 12953428113) (lf 12953428113)) (node (lf 59928820162629) (lf 1130522267014070342) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856913489) (lf 1062931982679932950) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 131954818023496) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 101164197019656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248944352) (lf 134154915053656) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 1153029269094957112) (lf 11208417415)) (node (lf 1026919682362613892) (lf 98966650126366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4094074925) (lf 10403086356) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 6125057699778824273932) (lf 843877) (lf 843877))) (node (node (lf 112710479126669) (lf 3449251) (lf 1062968266563715152) (lf 112710479126669)) (node (lf 59926403915789) (lf 1376296) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 972867689868099620) (lf 14430036103) (lf 14430036103)) (node (lf 132506789159081) (lf 8560027921910960783380) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004497941) (lf 7527172381168909221904) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 17181925456) (lf 16040681671) (lf 16040681671)) (node (lf 1990771) (lf 17181212708) (lf 1990771) (lf 1990771))) (node (node (lf 48932092846089) (lf 8855401009271242670104) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 138004682096667) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 9002749773083725561864) (lf 123709622509721) (lf 123709622509721)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 7969876235535350530084) (lf 1204357)) (node (lf 972878684850651272) (lf 94568469331996) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543129) (lf 972862740790706184) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 8707745983091911983112) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370119) (lf 3342661) (lf 9076843020541638803512) (lf 110511187370119)) (node (lf 57727112241189) (lf 131951999451166) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575599) (lf 1130504671606538262) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 8560172032700990390284) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879765196806) (lf 6198808649475800924176) (lf 1153051262549065832) (lf 9961448981879765196806)) (node (lf 11142328850567594852366) (lf 8855301941074556616748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57730333810761) (lf 1130538757541249062) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 1153049057888632852) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238247673875) (lf 86871619387416) (lf 30238247673875) (lf 30238247673875)) (node (lf 103916265447573) (lf 123157516910646) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078755400) (lf 1130538762373087342) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986896951) (lf 135252279214136) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 990895282651873428) (lf 8855355975473992138780) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 833265998702641304) (lf 16845471756) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101304989) (lf 8707836055084459556872) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 1107993268392165444) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 7084360464600666636328) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559293) (lf 13154607172) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 6125057700878335901710) (lf 7449927751) (lf 7449927751))) (node (node (lf 6420178585566483398790) (lf 7895963147455695224848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953444525) (lf 98967723868206) (lf 12953444525) (lf 12953444525)) (node (lf 1044945627757707400) (lf 138001863278660) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648379043718709350) (lf 7231862349700968775702) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 100615985504407) (lf 8855211858086892765208) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772796967) (lf 8265105220901695832128) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 666607517010395144) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 135253218738246) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2617368583) (lf 3424553) (lf 8560262118987189125158) (lf 2617368583)) (node (lf 10773132750418941878276) (lf 7084324430306089467934) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 2056383) (lf 738675560569667598) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348696) (lf 90169349013516) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 1107994367903793222) (lf 81000833945388945089052676)) (node (lf 3154468875) (lf 109962437656616) (lf 3154468875) (lf 3154468875)) (node (lf 125357748953220) (lf 16510050422) (lf 125357748953220) (lf 125357748953220)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 8855247882485865283600) (lf 1543675923) (lf 1543675923)) (node (lf 16174817449) (lf 123156980039726) (lf 16174817449) (lf 16174817449)) (node (lf 100344827939109294114947084) (lf 1130534361642156102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792527921232) (lf 9076897045045469675542) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7896026205551489900678) (lf 8855301930079440338968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669479) (lf 8265105227498765598796) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 118756383326216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 134155988795496) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1122313) (lf 3440955) (lf 9076689898154307928120) (lf 1122313)) (node (lf 30239724199943) (lf 100066161770526) (lf 30239724199943) (lf 30239724199943)) (node (lf 499757) (lf 1130504671472320532) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 7969732107153134878732) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3375485) (lf 1062977062656868432) (lf 112711552835717)) (node (lf 90673421238057828838834188) (lf 131952670539816) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535120453701) (lf 1130533259848810532) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 828743700665794580) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182836929063844724740) (lf 109960827043856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1089971177462849682) (lf 123157382692916) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 130856783528134) (lf 1071975468972752984) (lf 130856783528134) (lf 130856783528134)) (node (lf 16443662547) (lf 11140726822) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330573028832560971784) (lf 6198817663272125448220) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 1130481580922486792) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687640) (lf 7969741112153366380552) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 80273610948740) (lf 3375385) (lf 8560181053094384680996) (lf 80273610948740)) (node (lf 1286299) (lf 98966515908636) (lf 1286299) (lf 1286299)) (node (lf 101717107974313) (lf 1130533257969762312) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 7969885227341442498568) (lf 1728667) (lf 1728667))) (node (node (lf 92919001325701) (lf 3260743) (lf 9003083065844430651448) (lf 92919001325701)) (node (lf 31338833158153) (lf 131951999451166) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 1044920335768289302) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 8560262104693537964044) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 85771570872336) (lf 1153056760107286632) (lf 87420906365063)) (node (lf 16040452267) (lf 8855337969871575646252) (lf 16040452267) (lf 16040452267)) (node (lf 119310502125765) (lf 138001057972280) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900154029) (lf 107762206408726) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447000599) (lf 6715371531134182948888) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025301) (lf 131953610063926) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 140754334695542) (lf 1728595) (lf 1728595)) (node (lf 135805928128694) (lf 118760409858116) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 9076861023945032040484) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 131951865233436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499755) (lf 1130511268005314572) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1153049057083326472) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3473761) (lf 9002983993249698086980) (lf 11476770955)) (node (lf 11342749833) (lf 7084369471799921393704) (lf 11342749833) (lf 11342749833)) (node (lf 1459221259950293061) (lf 1269840) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 6912794663) (lf 7969732108252646506510) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 7084324422609508073488) (lf 44531361898505) (lf 44531361898505)) (node (lf 11745435793) (lf 105564793733166) (lf 11745435793) (lf 11745435793)) (node (lf 1679563) (lf 1130531062973005892) (lf 1679563) (lf 1679563)) (node (lf 16175194343) (lf 8781388851895389683734) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782161559) (lf 95667712540696) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633258023) (lf 112163608428616) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881991) (lf 6124994647185017716744) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693417238545760312) (lf 15838576720) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 1153049059096592422) (lf 4765048839)) (node (lf 10773348927599370608644) (lf 94568603549726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 2056363) (lf 1130511268139532302) (lf 2056363) (lf 2056363)) (node (lf 141302345490649) (lf 108861046964236) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112709673787531) (lf 3244399) (lf 9002983994349209714758) (lf 112709673787531)) (node (lf 15772000427) (lf 109962437656616) (lf 15772000427) (lf 15772000427)) (node (lf 1468220762355195910) (lf 747687708499165220) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7584161833) (lf 129752305074196) (lf 7584161833) (lf 7584161833))) (node (node (lf 12013707411) (lf 7527091316375616405520) (lf 12013707411) (lf 12013707411)) (node (lf 1080969475363537064) (lf 7527091336166825705524) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 121509793800333) (lf 140754334302278) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363561) (lf 108862657576996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 31337759301653) (lf 109961363914776) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 134149546344456) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 1062950674377605176) (lf 40134926016521)) (node (lf 10847144912192706764806) (lf 8265006123018195828766) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953559197) (lf 972862741596012564) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 7231871351402665394188) (lf 1990891) (lf 1990891))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 1099008059235991632) (lf 7527046280383705464964)) (node (lf 12684992677) (lf 7084360466799689891884) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852103) (lf 1130538757407031332) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449976939) (lf 882786896194338836) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 117657408552976) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 131953475846196) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783495310) (lf 140754334449752) (lf 130856783495310) (lf 130856783495310)) (node (lf 16309182643) (lf 130853024677926) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 86871887822876) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 10402988040) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 1153012773199069192) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 9076545771971115532324) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 8560118002699601379364) (lf 90117)) (node (lf 119309428007061) (lf 92369446043676) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542169) (lf 1130494775062216712) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 8560117987306438590472) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605869319544422404) (lf 3522881) (lf 8707836081472738623544) (lf 79791760605869319544422404)) (node (lf 1035927981531660455) (lf 109961766567966) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4362592311) (lf 1130538756333289492) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 7969822179145682452492) (lf 7047258181) (lf 7047258181))) (node (node (lf 17043571204107) (lf 7379382255796850196496) (lf 9003056061838852423768) (lf 17043571204107)) (node (lf 130303739076749) (lf 7084369473998944649260) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1130522264866586662) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 972858889278717972) (lf 15772246187) (lf 15772246187))) (node (node (lf 6641530511650192507012) (lf 123154966773776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740197) (lf 105565330604086) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 140753058881640) (lf 62128917192781) (lf 62128917192781)) (node (lf 958517) (lf 108863999754296) (lf 958517) (lf 958517)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1153030367264423972) (lf 4630585349)) (node (lf 10478020865789331144716) (lf 100066027552796) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 1130538755527983112) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 972852292208951304) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261177481) (lf 3178833) (lf 8707755023276515573828) (lf 110512261177481)) (node (lf 10920940896786378424328) (lf 8855211866882985787432) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 175926223028284) (lf 11007123492) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 101164599672846) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 86871082516496) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 1071957876786708536) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080994218402152620) (lf 129752439291926) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84023517546404981246148614) (lf 8264898033328603856920) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 109964048269376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 630578719991365640) (lf 1761367) (lf 1761367)) (node (lf 7986913369) (lf 17181474884) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8560118003799113007142) (lf 13221798021)) (node (lf 855771350710796430) (lf 7084306415907579953182) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548467) (lf 1130531059214909452) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 78074720927756) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155085) (lf 3195235) (lf 9003074065242245660740) (lf 1155085)) (node (lf 12416524425) (lf 7379562412976084877352) (lf 12416524425) (lf 12416524425)) (node (lf 125907840344261) (lf 16846225512) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 82473304375316) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250834952) (lf 6641611572038928285712) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953428137) (lf 109962840309806) (lf 12953428137) (lf 12953428137)) (node (lf 1679437) (lf 1130538759554515012) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 828744800177422358) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 7084369463003828371480) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107957927) (lf 8265105225299742343240) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 1153003977105915912) (lf 118211661586583) (lf 118211661586583)) (node (lf 208914994659388) (lf 127557845188696) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 8560172056890246201400) (lf 10134610055)) (node (lf 810742502202318980) (lf 95668115193886) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362575917) (lf 1130533258372415502) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668572) (lf 134149814779916) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95117487743109) (lf 3482023) (lf 9076897071433748742214) (lf 95117487743109)) (node (lf 59926403964965) (lf 112161460944936) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 1130511269615927332) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388489) (lf 6789140490831622602772) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 7896071233846752313360) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 138005084799056) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248952557) (lf 130852890460196) (lf 17248952557) (lf 17248952557))) (node (node (lf 31337759285257) (lf 123155503644696) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288921) (lf 7969732104954111623176) (lf 6510288921) (lf 6510288921)) (node (lf 3350935) (lf 135256305746036) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1161938600137375748) (lf 3522833) (lf 9076626836764408348708) (lf 1161938600137375748)) (node (lf 972878684850667668) (lf 7527046286976412385308) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639449) (lf 1130511267736879112) (lf 3825639449) (lf 3825639449)) (node (lf 1810587) (lf 882780299124572168) (lf 1810587) (lf 1810587))) (node (node (lf 92918464454791) (lf 3227973) (lf 1153040264211398712) (lf 92918464454791)) (node (lf 1384489) (lf 8855355976573503766558) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 738672804676984854) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1153022669072302092) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750407) (lf 8855121781696298680336) (lf 9076897081329353392216) (lf 25840603750407)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745221) (lf 1071947981182058534) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584194637) (lf 8560262109091584475156) (lf 7584194637) (lf 7584194637))) (node (node (lf 810733704834072708) (lf 85772107743256) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573477) (lf 112162400469046) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750363153) (lf 1099009161364930670) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706416615604) (lf 129754720993336) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 9002983975657512042532) (lf 2483200005)) (node (lf 121506572181645) (lf 7527172387765978988572) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084382990303170461848) (lf 1130484879725854732) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 6241755165) (lf 1107960283043332104) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 1044942872669454404) (lf 7379454313395251101828)) (node (lf 12416524455) (lf 8855220874082240544808) (lf 12416524455) (lf 12416524455)) (node (lf 17248559295) (lf 12348489755) (lf 17248559295) (lf 17248559295)) (node (lf 7047274567) (lf 127552879132686) (lf 7047274567) (lf 7047274567))) (node (node (lf 10671480967) (lf 7379454313390888255504) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 8855401020266358947884) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 140754334187576) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080994217999302828) (lf 17181098006) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100615582834835) (lf 7527046284777389129752) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 117660629778496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 81372987424776) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 129755660517446) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 9002893904764476096550) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 8264898036627138740254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 1130538755796418572) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3228009) (lf 1044943972181082182) (lf 42333143965709)) (node (lf 8560118005452542083208) (lf 8855301938875533361192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125358017413317) (lf 16375832692) (lf 125358017413317) (lf 125358017413317)) (node (lf 16577781927) (lf 91269397528596) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 6715425569931664982032) (lf 9731940489) (lf 9731940489)) (node (lf 16174817453) (lf 131953073193006) (lf 16174817453) (lf 16174817453)) (node (lf 44535388872717) (lf 1044943975603830854) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 140747555340310) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 117661435084876) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 107761266884616) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248944320) (lf 135254426697816) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 891813886658396216) (lf 13355901063)) (node (lf 1026919682631049348) (lf 7084369466302363254814) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4094074909) (lf 16845537300) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 6789140486433576091660) (lf 876645) (lf 876645))) (node (node (lf 112711552868493) (lf 3539321) (lf 1098997064119550032) (lf 112711552868493)) (node (lf 11068316684945203691532) (lf 117659019165736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503777927) (lf 1130522264732368932) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 8560036929110215540756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004465157) (lf 109960827043856) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308936883) (lf 112162266251316) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 1044953871208480856) (lf 13624729743) (lf 13624729743)) (node (lf 7986913395) (lf 101166210285606) (lf 7986913395) (lf 7986913395))) (node (node (lf 10330573011789929414664) (lf 117657945423896) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515577) (lf 698134917183275016) (lf 1515577) (lf 1515577)) (node (lf 119311441666201) (lf 1153011673687425032) (lf 119311441666201) (lf 119311441666201)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 8560172045895129923620) (lf 1138823)) (node (lf 237595) (lf 8264925057125391384604) (lf 237595) (lf 237595)) (node (lf 3825541145) (lf 1130522262853320712) (lf 3825541145) (lf 3825541145)) (node (lf 1826971) (lf 9002893888271801679880) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111943) (lf 3162439) (lf 1153049060304551992) (lf 110512261111943)) (node (lf 31338833174537) (lf 1294366) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575583) (lf 1130512368188047382) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 891789697402585100) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 6641530507245635469328) (lf 1153052362060709992) (lf 87420906365067)) (node (lf 11142328850567594819598) (lf 105564659515436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933703852041) (lf 140754334040102) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016382146554406048989228) (lf 90170020102166) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 30238650343447) (lf 7895918115857467949080) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859493557) (lf 1490998) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396644407632368042000) (lf 1108019659154571380) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986667575) (lf 17181376568) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 9076843009546522525732) (lf 10000343173)) (node (lf 990895282651873420) (lf 112160655638556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 864792845495894168) (lf 1130494775330652172) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14832738461) (lf 1153040260990173192) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3375457) (lf 140750642348100) (lf 1138699)) (node (lf 128105521160359) (lf 98967321215016) (lf 128105521160359) (lf 128105521160359)) (node (lf 17248559289) (lf 16845930564) (lf 17248559289) (lf 17248559289)) (node (lf 7449927719) (lf 6789140487533087719438) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 8264898028930557345808) (lf 1187857) (lf 1187857)) (node (lf 11745468561) (lf 100067235512366) (lf 11745468561) (lf 11745468561)) (node (lf 1044953874296258696) (lf 972885282054144068) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503521126143666995246) (lf 7305649325995941199894) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930791) (lf 117660629778496) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151126) (lf 8559955857719852957704) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7047159865) (lf 17181491270) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4764852231) (lf 3457321) (lf 9076770953051996094502) (lf 4764852231)) (node (lf 10773348927599370633253) (lf 7527046288075924013086) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1466539) (lf 1130494775464869902) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348688) (lf 91268860657676) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 140750776565830) (lf 81000834017446539126980612)) (node (lf 7181033515) (lf 7896107275837910876200) (lf 7181033515) (lf 7181033515)) (node (lf 125358017388676) (lf 16846340214) (lf 125358017388676) (lf 125358017388676)) (node (lf 7584161895) (lf 9932767252) (lf 7584161895) (lf 7584161895))) (node (node (lf 3422724115) (lf 98965710602256) (lf 3422724115) (lf 3422724115)) (node (lf 16174620817) (lf 131953073193006) (lf 16174620817) (lf 16174620817)) (node (lf 130305886871749) (lf 1130537660177088582) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107241) (lf 91270471270436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7896026205551422750854) (lf 105563317338136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 8855401037858544992332) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 127552476479496) (lf 1777753) (lf 1777753)) (node (lf 141303352131776) (lf 135255500439656) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 40133852209159) (lf 3473723) (lf 1153030368606601272) (lf 40133852209159)) (node (lf 10846928735012546469894) (lf 7379562407478526738462) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 499741) (lf 1130512368053829652) (lf 499741) (lf 499741)) (node (lf 1990885) (lf 8560027917512914272268) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3391869) (lf 1099005860212703312) (lf 112711552966797)) (node (lf 11611234469) (lf 7527055302971760164908) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964805) (lf 1071946881670430756) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110232232) (lf 8560117993903508357140) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182836931263069331460) (lf 112159850332176) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 122059348295822) (lf 1098997066737025112) (lf 122059348295822) (lf 122059348295822)) (node (lf 16443662515) (lf 118758396592166) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 6346391615862070296604) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 698139315229851656) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 8560036922513145774088) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293449) (lf 8707610890496253411364) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1089541) (lf 3408153) (lf 8707755005684329529380) (lf 1089541)) (node (lf 1302683) (lf 98966515908636) (lf 1302683) (lf 1302683)) (node (lf 101717107974297) (lf 1130534357481406472) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056395) (lf 8560181037701221892104) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370117) (lf 3293511) (lf 9076897063737167347768) (lf 110511187370117)) (node (lf 57728185999397) (lf 6715389554328785485864) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 1130531059885998102) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 8707836057283482812428) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 85771570872336) (lf 1153052362329145452) (lf 9731956871)) (node (lf 12819226791) (lf 109962706092076) (lf 12819226791) (lf 12819226791)) (node (lf 128106595147973) (lf 1130522266074546232) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057823949) (lf 108861718052886) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447049751) (lf 7084306412609045069848) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 7527172407557188288576) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 76974940848136) (lf 16309215443) (lf 16309215443)) (node (lf 1112522164304265398) (lf 127556503011396) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 9076870031144286797860) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 1277980) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516139) (lf 1130512367516958732) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 9003074032256896827400) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3490145) (lf 1153040265016705092) (lf 13624254603)) (node (lf 15637749925) (lf 7379517376979811090472) (lf 15637749925) (lf 15637749925)) (node (lf 1459208065542299652) (lf 2056272) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 7527046280379342618640) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174669993) (lf 8265006131814288850990) (lf 16174669993) (lf 16174669993)) (node (lf 15772262603) (lf 1130533261996294212) (lf 15772262603) (lf 15772262603)) (node (lf 16175194287) (lf 9076536757075279380502) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 6715425574329711493144) (lf 100615985488019) (lf 100615985488019)) (node (lf 65425170161703) (lf 8855355999663247949896) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 6789077433839769534472) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056435) (lf 15972810832) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9076897053841562697766) (lf 9597689991)) (node (lf 99517413531813) (lf 7379481342685233922078) (lf 99517413531813) (lf 99517413531813)) (node (lf 2056347) (lf 1130512367651176462) (lf 2056347) (lf 2056347)) (node (lf 141302345474265) (lf 9395896332) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95118293049483) (lf 3285391) (lf 1153040265150922822) (lf 95118293049483)) (node (lf 11745452171) (lf 112161460944936) (lf 11745452171) (lf 11745452171)) (node (lf 1468229558448218118) (lf 1130494776941264932) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 62129453998121) (lf 130851816718356) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161191059) (lf 100065222246416) (lf 14161191059) (lf 14161191059)) (node (lf 1080959579624636560) (lf 100067638165556) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 130305886822541) (lf 138003205521488) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194345) (lf 11006509092) (lf 16175194345) (lf 16175194345))) (node (node (lf 48929945346069) (lf 7896125281440327368728) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 1753174) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 135249057988616) (lf 48934106505241) (lf 48934106505241)) (node (lf 3219847) (lf 17181802604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 1098979471933440056) (lf 40134926082057)) (node (lf 10847144912193109417990) (lf 105563719991326) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12685058221) (lf 1044920335634071572) (lf 12685058221) (lf 12685058221)) (node (lf 133056612319460) (lf 747674509326467084) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 140753326932048) (lf 7527046286980976582794)) (node (lf 11611185293) (lf 7527082324569524437036) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874311) (lf 828753601303609382) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960491) (lf 8560172037099036901396) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321931657349) (lf 131951059927056) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864341) (lf 7379562420672666271798) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978770662473870) (lf 1130533264412213352) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224480056519836713138) (lf 134151559610406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280507017) (lf 86871887822876) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772715033) (lf 16845438984) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 7231952413996934955016) (lf 761939) (lf 761939)) (node (lf 3244301) (lf 1153012775078117412) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3408145) (lf 8707691955289546227748) (lf 155653)) (node (lf 119309428007049) (lf 8855193845887406506012) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543157) (lf 828747552714588168) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 8707691939896383438856) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209030) (lf 3547567) (lf 8781623057767711047736) (lf 79791760605869320014209030)) (node (lf 1035923583082487942) (lf 112160789856286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362592303) (lf 140754333892628) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 8560117989505461846028) (lf 7047258149) (lf 7047258149))) (node (node (lf 25839664226315) (lf 7526956208386795044880) (lf 9076843038133824847960) (lf 25839664226315)) (node (lf 8707709974640019669132) (lf 7527091331768779194412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 1044926383417786406) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1044916484390387732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702645114753925252) (lf 131951059927056) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973740181) (lf 7527172402059630149686) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 140754334580840) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443654372) (lf 12348686392) (lf 16443654372) (lf 16443654372)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 8560262117887677497380) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7379562406379015110684) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288703129) (lf 140747891343368) (lf 106115288703129) (lf 106115288703129)) (node (lf 794717) (lf 1044909887320621064) (lf 794717) (lf 794717))) (node (node (lf 110512261243017) (lf 3211601) (lf 9002902928456405270596) (lf 110512261243017)) (node (lf 11342766245) (lf 94569274638376) (lf 11342766245) (lf 11342766245)) (node (lf 175926223028280) (lf 16845668388) (lf 175926223028280) (lf 175926223028280)) (node (lf 15369543845) (lf 108861181181966) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 8855148803294062952464) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971431) (lf 123156845821996) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906181) (lf 1130534360702631992) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855504637150434525356) (lf 130851950936086) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279848181766) (lf 8855193843688383250456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 112163071557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 8559919828922833928200) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986913337) (lf 13288210502) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8707691956389057855526) (lf 1105927)) (node (lf 999886538786652302) (lf 7379454321087469649950) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548459) (lf 1130533258238197772) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 6051198665889813790732) (lf 1827031) (lf 1827031))) (node (node (lf 24740957888523) (lf 3309923) (lf 9003083072441500418116) (lf 24740957888523)) (node (lf 15637881001) (lf 7527136365566029725736) (lf 15637881001) (lf 15637881001)) (node (lf 112713432342661) (lf 15838961772) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 675621313334919188) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724190736521) (lf 95667175669776) (lf 79724190736521) (lf 79724190736521)) (node (lf 11611218065) (lf 112161863598126) (lf 11611218065) (lf 11611218065)) (node (lf 44535388921925) (lf 140754334285892) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856946281) (lf 1153029266813255702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 7379517368183718068248) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 8855401035659521736776) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 90169080578056) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914457788476) (lf 129756868477016) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 1026919682631073957) (lf 7527082316872943042590) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362575901) (lf 1098963530759962638) (lf 4362575901) (lf 4362575901)) (node (lf 140752589668568) (lf 135249326424076) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112709673787525) (lf 3252619) (lf 1153055658313941062) (lf 112709673787525)) (node (lf 59926403964941) (lf 123156577386536) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512007) (lf 891802896575283236) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 7231862348601457147924) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944596496403) (lf 8855301925681393827856) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 109963242962996) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097464460) (lf 138005219033168) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248952553) (lf 134151425392676) (lf 17248952553) (lf 17248952553))) (node (node (lf 48929945329673) (lf 131951596797976) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 131956428636256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (node (lf 3416479) (lf 17181868148) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3490067) (lf 1153022670682914852) (lf 1106053)) (node (lf 7969822186296669536392) (lf 94568469331996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 1130512367248523272) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827027) (lf 7969876220142187741192) (lf 1827027) (lf 1827027))) (node (node (lf 110510650499207) (lf 3260741) (lf 8707908139066776682552) (lf 110510650499207)) (node (lf 31338833174565) (lf 112160789856286) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228243487) (lf 738675561106538518) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 882782498147827724) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961376916589078724614) (lf 83572547584016) (lf 1153056759033544792) (lf 9961376916589078724614)) (node (lf 11142328850567594852390) (lf 7527136367765052981292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933166948361) (lf 1130534359494672422) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194605) (lf 8707908119275567382548) (lf 7584194605) (lf 7584194605))) (node (node (lf 810733705035423876) (lf 6346391613663047041048) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702322573461) (lf 7896125297933001785398) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843385361) (lf 1130537662861443182) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443539636) (lf 130854232637496) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 9076770951952484466724) (lf 4630683653)) (node (lf 846763051944411276) (lf 109961632350236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495992488) (lf 698140415009931276) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761885) (lf 140746615816200) (lf 761885) (lf 761885))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 1062957271447371844) (lf 7379454317793297612932)) (node (lf 11342766217) (lf 95668786282536) (lf 11342766217) (lf 11342766217)) (node (lf 12953559225) (lf 12349300792) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 135249460641806) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222791) (lf 7527028265980833103888) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 117659287601196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296258756) (lf 1130512371275055172) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 6125057705276382412822) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 131954281152576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 6789068426640514777096) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597337) (lf 130855172161606) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 9076689888258703278118) (lf 4764803079)) (node (lf 1351717) (lf 8855193846986918133790) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 698139315632504846) (lf 1564843) (lf 1564843)) (node (lf 53332555800657) (lf 675616915288408076) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217707533) (lf 3309929) (lf 1062958370958999622) (lf 42334217707533)) (node (lf 3154485291) (lf 105564391079976) (lf 3154485291) (lf 3154485291)) (node (lf 112163609419908) (lf 16846323828) (lf 112163609419908) (lf 112163609419908)) (node (lf 15503777959) (lf 101165002326036) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724123619464) (lf 7527082309176361648144) (lf 79724123619464) (lf 79724123619464)) (node (lf 16174653585) (lf 1425454) (lf 16174653585) (lf 16174653585)) (node (lf 59928820162573) (lf 1130531063107223622) (lf 59928820162573) (lf 59928820162573)) (node (lf 1657386792662171728) (lf 8707908120375079010326) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551489900690) (lf 7896071238244798824472) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135802505339063) (lf 131955086458956) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 108860778528776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248813248) (lf 17181638744) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 7969885253729721565240) (lf 13356032135)) (node (lf 1368103) (lf 7527091324072197799966) (lf 1368103) (lf 1368103)) (node (lf 499765) (lf 1130493676355878932) (lf 499765) (lf 499765)) (node (lf 1594336947366314084) (lf 7231862344203410636812) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 95118293049477) (lf 3187075) (lf 1108004263508508752) (lf 95118293049477)) (node (lf 11068532865973856059428) (lf 8855446054063609479208) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575462789254) (lf 1044925283906158628) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110461608) (lf 7231952420594004721684) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 83417800140907063963435012) (lf 7896107262643771342864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 8855355988668131672116) (lf 12282388627) (lf 12282388627)) (node (lf 14966907023) (lf 1130531064315183192) (lf 14966907023) (lf 14966907023)) (node (lf 7852679219) (lf 107763280150566) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 123155503644696) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 1130480481410842632) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622395033) (lf 6789149491433807593480) (lf 123709622395033) (lf 123709622395033)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 9076680879959936892964) (lf 1204359)) (node (lf 253979) (lf 95667980976156) (lf 253979) (lf 253979)) (node (lf 94298575369917379513745432) (lf 1044920334828765192) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728715) (lf 1153029265873731592) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3211591) (lf 9003074058645175894072) (lf 84122371432581)) (node (lf 57728185999399) (lf 117658348077086) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292335) (lf 85222218137622) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 972854491232206860) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 6715317483540607893520) (lf 9076897090125446414440) (lf 96216999387275)) (node (lf 11745452199) (lf 7527172396562072010796) (lf 11745452199) (lf 11745452199)) (node (lf 57729796874249) (lf 1130511270958104632) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873101) (lf 91269531746326) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830836387863) (lf 86871619387416) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973625493) (lf 117659958689846) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226405969936) (lf 1130538762775740532) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 135805928259798) (lf 108864805060676) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 1153049058962374692) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845361676440) (lf 1130504670935449612) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123160135041180) (lf 8707908112678497615880) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 1006739467) (lf 3408225) (lf 8560262135479863541828) (lf 1006739467)) (node (lf 128104447402121) (lf 8264952085320225423400) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 13288824902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 7231862345302922264590) (lf 7986798663) (lf 7986798663))) (node (node (lf 9346855575561) (lf 92368640737296) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174669997) (lf 7379562416274619760686) (lf 16174669997) (lf 16174669997)) (node (lf 1044953874296242312) (lf 1130522266879852612) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503521126143666995246) (lf 7969732112650693017622) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615582834823) (lf 95667712540696) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772698647) (lf 123158187999296) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 9002677715489687502856) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862694456) (lf 14496235600) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2617434119) (lf 3375405) (lf 1153040263003439142) (lf 2617434119)) (node (lf 10773348923201055662084) (lf 94568603549726) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1466523) (lf 1130504671069667342) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 101164465455116) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321394720907) (lf 3162479) (lf 8560262136579375169606) (lf 86321394720907)) (node (lf 11745468587) (lf 8265042157312772997160) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 2097307) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 118757188632596) (lf 7047274537) (lf 7047274537))) (node (node (lf 82814444134824463330082835) (lf 7084369458605781860368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174817425) (lf 7084369478396991160372) (lf 16174817425) (lf 16174817425)) (node (lf 112713566560397) (lf 1130538759688732742) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419363565) (lf 101166076067876) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 129751499767816) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 17181769832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 972878680488017976) (lf 22541666230281)) (node (lf 10847144912193109426215) (lf 7527136360068471586846) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953559221) (lf 85222083919892) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 8781388846397831544844) (lf 1925351) (lf 1925351))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 1108013059601662032) (lf 6346382602072256233604)) (node (lf 11611234445) (lf 95669054717996) (lf 11611234445) (lf 11611234445)) (node (lf 57729259987013) (lf 1130534359360454692) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992018976014504) (lf 9002839851673342902292) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 86321931657363) (lf 8855355968876922372112) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 1474612) (lf 29140480991253) (lf 29140480991253)) (node (lf 130855441318030) (lf 1130537661385048152) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577880275) (lf 127554489745446) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462613) (lf 7084261378811794538524) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 698140414741495816) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905540248) (lf 8707610875103090622472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326217) (lf 8781397866791225835556) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 872488965) (lf 3424537) (lf 8781541981979301953572) (lf 872488965)) (node (lf 1269907) (lf 7084369465202851627036) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 1098963530357309448) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 8707754990291166740488) (lf 1663131) (lf 1663131))) (node (node (lf 110512261111941) (lf 3342663) (lf 1153055657374416952) (lf 110512261111941)) (node (lf 57727112224777) (lf 7084324435803647606824) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 1130537656955863062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676933) (lf 1153051256375050252) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 6346391609265000529936) (lf 9076897093423981297774) (lf 96217938927759)) (node (lf 11745419407) (lf 112161729380396) (lf 11745419407) (lf 11745419407)) (node (lf 110514274869385) (lf 1044936279022436408) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823917) (lf 10066984982) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84022336846697872777953286) (lf 7379454317788934766616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702859460773) (lf 109964048269376) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 6789032397843495747592) (lf 14430134419) (lf 14430134419)) (node (lf 135805122822326) (lf 129755526299716) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 9076897052742051069988) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 117658213859356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 417835) (lf 85221547048972) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 1153051256106614792) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476787339) (lf 3514795) (lf 9003056050843736145988) (lf 11476787339)) (node (lf 101716168319113) (lf 7527091329569755938856) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940561512800755716) (lf 14496784472) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577798375) (lf 9002749776382260445198) (lf 16577798375) (lf 16577798375))) (node (node (lf 1224988445433233416) (lf 94567664025616) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953444497) (lf 105564793733166) (lf 12953444497) (lf 12953444497)) (node (lf 13758980235) (lf 1130534361507938372) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 1153011674626949142) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 7084360455804573614104) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633159703) (lf 117661166649416) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 7305586267904576503816) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056427) (lf 16375513168) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 7305793459875714990136) (lf 10134560903)) (node (lf 99517145063557) (lf 7527055295275178770462) (lf 99517145063557) (lf 99517145063557)) (node (lf 9224227824150015983770) (lf 972862741193359374) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1153045214564942040) (lf 118756651761676) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112710479093899) (lf 3342703) (lf 8707908146763358076998) (lf 112710479093899)) (node (lf 15771984011) (lf 7896125290236420390952) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504451858438) (lf 828752501791981604) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047028777) (lf 134150351650836) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475363537040) (lf 7379562419573154644020) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 130306960629901) (lf 127553751547984) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952559) (lf 118758262374436) (lf 17248952559) (lf 17248952559))) (node (node (lf 31337759301641) (lf 8855355973274968883224) (lf 31337759301641) (lf 31337759301641)) (node (lf 135801968320663) (lf 1835104) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 17180983304) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 134156391448686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79790579942186610048679940) (lf 3440961) (lf 1107986671322398776) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 7527172388865490616350) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058205) (lf 1130533258775068692) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 7969741114352389636108) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 140753461166160) (lf 7527046286980775231620)) (node (lf 15906218149) (lf 98967589650476) (lf 15906218149) (lf 15906218149)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 891794095449096212) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 1179664) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 7527136373262611120182) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 1130537662458789992) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007063) (lf 6346436651858344083484) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655849) (lf 738675560167014408) (lf 3825655849) (lf 3825655849)) (node (lf 761883) (lf 7305739390291907379208) (lf 761883) (lf 761883)) (node (lf 3293453) (lf 7231952429390097743908) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3440913) (lf 8781478931584518651940) (lf 155655)) (node (lf 828746454143238280) (lf 92369446043676) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 1130504670667014152) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 9076626821371245559816) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869320014209028) (lf 3178821) (lf 9002983986652628320312) (lf 79791760605869320014209028)) (node (lf 1035927981128999046) (lf 7896125284738862252062) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 4362592287) (lf 10403102742) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 8707691942095406694412) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 83572547584016) (lf 1153049062452035672) (lf 25840603766799)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 1130531060959739942) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1098959680724140052) (lf 1941613) (lf 1941613))) (node (node (lf 810733705035423890) (lf 6198808653873847435288) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 134702591025331) (lf 7896107283534492270646) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418129) (lf 1130534364192292972) (lf 62127843418129) (lf 62127843418129)) (node (lf 134706416615604) (lf 118759604551736) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 2483134469) (lf 3473693) (lf 8707836070477622345764) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 105563585773596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101716973658265) (lf 140754333794312) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 1062924286098538504) (lf 6510321693) (lf 6510321693))) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 1153030369411907652) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 7379481348182792060968) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223011896) (lf 11141341222) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892455) (lf 9530114062) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 86871082516496) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 1130537659237564472) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218401956012) (lf 134150485868566) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 84023517546408279781031942) (lf 92369177608216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 8855355995265201438784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 8707493781512778776584) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986815065) (lf 118760544075846) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 9076626837863919976486) (lf 1006706695)) (node (lf 999903581552459926) (lf 7527028273677414498334) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548443) (lf 1130537656284774412) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 8559955859918876213260) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932939) (lf 3178857) (lf 9076897070334237114436) (lf 42333143932939)) (node (lf 15637749897) (lf 105564391079976) (lf 15637749897) (lf 15637749897)) (node (lf 125907571875973) (lf 16846258284) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 8559964871516177481748) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956877) (lf 8855220860888101011472) (lf 9731956877) (lf 9731956877)) (node (lf 16174653609) (lf 8265060175009817395246) (lf 16174653609) (lf 16174653609)) (node (lf 51132727140421) (lf 138001997496390) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856946257) (lf 1153030366324899862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 8264961083723387158552) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669491) (lf 117661166649416) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 91268592222216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419248833) (lf 130856380121176) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 9002893914660080746552) (lf 13355835527)) (node (lf 1026915284316102788) (lf 98966650126366) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 532541) (lf 140754333843470) (lf 532541) (lf 532541)) (node (lf 140752589652184) (lf 17181016076) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293082253) (lf 3424633) (lf 1044953867785797712) (lf 95118293082253)) (node (lf 59927477723173) (lf 131952670539816) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503909063) (lf 1130512369127571492) (lf 15503909063) (lf 15503909063)) (node (lf 128108474212521) (lf 7969732111551181389844) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004465171) (lf 105562780467216) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 8855337974269622157364) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097415308) (lf 17181139024) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 135250937036836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 48932092846101) (lf 1245208) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 137997836312584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 8707601867903835865096) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 17181884534) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7305793448880598712356) (lf 1138821)) (node (lf 972878684850667656) (lf 8855211860285916020764) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543145) (lf 137997836746760) (lf 4362543145) (lf 4362543145)) (node (lf 1827019) (lf 8560172030501967134728) (lf 1827019) (lf 1827019))) (node (node (lf 92919001325703) (lf 3293509) (lf 9003056044246666379320) (lf 92919001325703)) (node (lf 22542605918217) (lf 117658348077086) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 1130494776001740822) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 7969876222341210996748) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448974183116652550) (lf 5829873768000938803216) (lf 9003074085033454960744) (lf 9961448974183116652550)) (node (lf 11142328842320922066958) (lf 105564659515436) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 57729259970569) (lf 1130537658029604902) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 9003056024455457079316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 7526983234382605828120) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 112162400469046) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192721) (lf 1108016360619688046) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 134152767569976) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 8781695104366632828964) (lf 4630814725)) (node (lf 990878240020267148) (lf 112160655638556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495992472) (lf 10403020812) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 8560262102494514708488) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 1098986069003206724) (lf 7379454317793767399558)) (node (lf 15637749927) (lf 6715425583125804515368) (lf 15637749927) (lf 15637749927)) (node (lf 141300197728441) (lf 16845832248) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986864231) (lf 17181032462) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745353871) (lf 92368640737296) (lf 11745353871) (lf 11745353871)) (node (lf 11745468585) (lf 131952938975276) (lf 11745468585) (lf 11745468585)) (node (lf 972888033719779464) (lf 107762542051396) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929839) (lf 6789140491931134230550) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 87421443301511) (lf 7895981166252251250712) (lf 87421443301511) (lf 87421443301511)) (node (lf 1499191) (lf 1572928) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 7305577260705321746440) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852597305) (lf 134153707094086) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1543626759) (lf 3375401) (lf 140748629082150) (lf 1543626759)) (node (lf 29140078370853) (lf 92369580261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564827) (lf 10403037198) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 8707538819708075819020) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217805837) (lf 3342697) (lf 1098987168514834502) (lf 42334217805837)) (node (lf 7181017131) (lf 7527172394363048755240) (lf 7181017131) (lf 7181017131)) (node (lf 1026932878649892996) (lf 16509747227) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266164902) (lf 107762072190996) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 98965710602256) (lf 1204243) (lf 1204243)) (node (lf 12953395345) (lf 117659421818926) (lf 12953395345) (lf 12953395345)) (node (lf 59928551661581) (lf 1130533262130511942) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662138960) (lf 1153049058022850582) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026202252887867526) (lf 8265006119719660945432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 1671244) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 9127460872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303352131776) (lf 129757942218856) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 8560181064089500958776) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 8264961087021922041886) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 1130494775867523092) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 7305649320498383061004) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3219847) (lf 140751984590928) (lf 112710479093893)) (node (lf 11068532865973856059404) (lf 123156577386536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 1130531060825522212) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 7305739396888977145876) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182836931263069331474) (lf 8855337954478412857360) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 1130533263338471512) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988168) (lf 131951596797976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813353) (lf 698136016694919176) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687688) (lf 7305658325498614562824) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178761) (lf 7969741127546529169444) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3277079) (lf 7969885242734605287460) (lf 1204363)) (node (lf 221203) (lf 7527082315773431414812) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 1130531058946473992) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 891787498379329544) (lf 2056403) (lf 2056403))) (node (node (lf 92918464454789) (lf 3227975) (lf 1153051259327840312) (lf 92918464454789)) (node (lf 57727112241161) (lf 123155906297886) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292319) (lf 972862741730230294) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 1044912086343876620) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956875) (lf 7084252365015470014480) (lf 1153055660595642472) (lf 9731956875)) (node (lf 11745452175) (lf 109962706092076) (lf 11745452175) (lf 11745452175)) (node (lf 57730333745161) (lf 1130512370469748792) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 101165136543766) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238247673863) (lf 6641584554839210524696) (lf 30238247673863) (lf 30238247673863)) (node (lf 134702591025317) (lf 123157516910646) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716473473078722576) (lf 140754334679156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 135805928259766) (lf 13153992772) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 9003074047650059616292) (lf 13221568645)) (node (lf 1302559) (lf 123155772080156) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 882790748511567884) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 9003056017858387312648) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3440993) (lf 8707836088069808390212) (lf 9597722763)) (node (lf 12416524453) (lf 98967321215016) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 16845946950) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 7305649321597894688782) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898509) (lf 6641602564839673528336) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953444521) (lf 7527136368864564609070) (lf 12953444521) (lf 12953444521)) (node (lf 1663051) (lf 1044942876092203076) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 8560027923010472411158) (lf 16175194347) (lf 16175194347))) (node (node (lf 118207768879239) (lf 8264925054926368129048) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508519) (lf 131954281152576) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 82472499068936) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693418338057388088) (lf 15570108496) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4764917767) (lf 3391789) (lf 9003056034351061729318) (lf 4764917767)) (node (lf 10773348927599102173188) (lf 8855211861385427648542) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 2056371) (lf 882790748645785614) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 107761535320076) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 95117487743115) (lf 3211631) (lf 8707836089169320017990) (lf 95117487743115)) (node (lf 11611234443) (lf 8855337967672552390696) (lf 11611234443) (lf 11611234443)) (node (lf 1468229559387750471) (lf 2097403) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7584161865) (lf 127553281785876) (lf 7584161865) (lf 7584161865))) (node (node (lf 10134659219) (lf 7379517363785671557136) (lf 10134659219) (lf 10134659219)) (node (lf 864786797510852752) (lf 7379517383576880857140) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 130306960629957) (lf 140750777180230) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194349) (lf 107763145932836) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 7896107267041817853976) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968418983) (lf 131955086458956) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 130851011411976) (lf 6510288983) (lf 6510288983)) (node (lf 3187075) (lf 134156257230956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 1044936275599687736) (lf 40133852274697)) (node (lf 10847144907794660253702) (lf 105563719991326) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953559213) (lf 137998642053140) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 9076536751577721241612) (lf 1990887) (lf 1990887))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 140753058463824) (lf 7526974222789667537028)) (node (lf 15906218155) (lf 95669054717996) (lf 15906218155) (lf 15906218155)) (node (lf 40136939708425) (lf 1130537657895387172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 7305793440084505690132) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 112159850332176) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 130856783528078) (lf 1130538760896692312) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507029) (lf 7526983236581629083676) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558553) (lf 1130485978969063432) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866572952) (lf 9002758780282980319240) (lf 123159866572952) (lf 123159866572952)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1409359877) (lf 3473689) (lf 9002902910864219226148) (lf 1409359877)) (node (lf 1269899) (lf 7527091322972686172188) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 1130537656016338952) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956932425629850) (lf 9002902895471056437256) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001391241) (lf 3391821) (lf 1153056756886061112) (lf 92919001391241)) (node (lf 57728185999369) (lf 7527046293573482151976) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 1107970730551590934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 82472901722126) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671497359) (lf 7084261372214724771856) (lf 1153056760912593012) (lf 10671497359)) (node (lf 16040452263) (lf 7896125292435443646508) (lf 16040452263) (lf 16040452263)) (node (lf 128107668906183) (lf 1130531062167699512) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057627309) (lf 118757322850326) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517438318590189256710) (lf 92369177608216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702859460757) (lf 7896107289032050409536) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309182611) (lf 7231754255613330292744) (lf 16309182611) (lf 16309182611)) (node (lf 1112522164304265398) (lf 134153572876356) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 1153056755543883812) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 131951865233436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11584834534455200006170) (lf 972862741059141644) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 9076897037348888281096) (lf 15101321431) (lf 15101321431))) (node (node (lf 13624270987) (lf 3539297) (lf 1153049061109858372) (lf 13624270987)) (node (lf 128105521160357) (lf 8264961092519480180776) (lf 128105521160357) (lf 128105521160357)) (node (lf 1459221259681832964) (lf 16846094424) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15638257863) (lf 9002893891570336563214) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250851340) (lf 8855211853688846254096) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16174817455) (lf 109962840309806) (lf 16174817455) (lf 16174817455)) (node (lf 1925323) (lf 1098986071620747332) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 7305658333195195957270) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 7379508360984463310872) (lf 118209782145171) (lf 118209782145171)) (node (lf 93694038668630720082395158) (lf 131954818023496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441649815) (lf 675614716265152520) (lf 119311441649815) (lf 119311441649815)) (node (lf 208914994790492) (lf 16509747280) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 882806687403638840) (lf 11208302727)) (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 1044920335231418382) (lf 1548349) (lf 1548349)) (node (lf 123709958095064) (lf 127552744914956) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552835723) (lf 3408241) (lf 9003056051943247773766) (lf 112711552835723)) (node (lf 1053937981860438154) (lf 8265060171711282511912) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1468229559387742214) (lf 1130504672546062372) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 108807456308923179341512744) (lf 135249863294996) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161207443) (lf 7527136352371890192400) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475363504272) (lf 105565196386356) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 1062970472097464516) (lf 138004279394384) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141303419347177) (lf 127554355527716) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346057) (lf 112160387203096) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 1966192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 6125057697579801018376) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 135255903092846) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760533807327459983364) (lf 3473729) (lf 140749837041720) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 109961766567966) (lf 100617059360903) (lf 100617059360903)) (node (lf 12684992669) (lf 1130537656821645332) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 7231952416195958210572) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980976582788) (lf 3383707) (lf 140753863868496) (lf 7527046286980976582788)) (node (lf 12684992653) (lf 8855247897879028072492) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745223) (lf 1130511269750145062) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 8560181044298291658772) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190661) (lf 8265105194513416765456) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 105565330604086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62127843418185) (lf 1108013062084804712) (lf 62127843418185) (lf 62127843418185)) (node (lf 958579) (lf 17181229094) (lf 958579) (lf 958579))) (node (node (lf 101715094446217) (lf 7379454319987958022172) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 1130493675550572552) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 828737103596027912) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 7305739405685070168100) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p37905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c00980f883a3074476681e51f0d07460f181e91da907360e88015039949ce93992751ebe0a647c45275853a0a7c7aa52739ba6372414d8dc4a4e336ac6ec837d1b8949be01d8262a4db121c31d88ac87df101c1f78401138549ae209840f137949a629c85728f1b1e3476a8f8703b23c7a3c6c78d1d9a0784761478d83ce076c78b418382ae060a3c4c78d0ce61e22395c01701ba450a393c72b0ce21c9a933c629019a474438882ef24cb23e442cc8e310b1498e2bc8571017e04c2930c2cd0621497e352826aa4bb1bf43a0525b816e03d2124c4470882190c1245259824a006292bc3cd078e117292ac49709320a22929c6a504d605e400c80dd09a5494624a83dea49f055c0e5524d8cde492e3388740a49318442b948cf90ee233a923c69d22e949163eb88c6a0f741ec87990e70f6241da921c02705d2095283dd07b21d61ebc83a507b8f661eb483d524182ae062291fc0b7026148f6322861e8f3b02dc07c47998f3219dc3ce51e9887e47a4478515b8436456c30f523b8d960a2291cc62f23b148d63019234a46f190432f92358c0e15c2333c62f09a5091e32482468ccb199c301866490d323a443452338f262722918c6a109a5465624c919484670864119522f8c86197a916c0b701ed48ae16b8018a45330743d18c10a3ff01348ff5227876e09e2449c7ef0faf1f5c44984daa44b04ec7de510b8d72136a844d10b0f5e1eb4844510ba1361ecc885522380b21372910c03709a5487e1b3845ca43b0eac21a521b83f6473290cc7a50f46420290bc04103094856363867aa427210c3f7521182be16dc2d0520f8c8215ca906c2b10d8e017c142520b80b6474a904c783129d481e04088399072481647787f0a407210c4635201a3ce228a8ffc4db010247f644988ed0fdd47ee28a84fb181931fe693837718fd47e629391f7806e13428fac67b0f761dd430f51f38d361d5439187cb0f0a19dc1988740a3e31aec37651ef8ee61e128f6c3ff08222dea8f5c00b106e23b43ea51e991fe21b2479c485093d1f9647987e5116a1942565c6dd1595239e23284a08f6b23dc3da87e78fce239a3dfc6250f7d479e4768892a3cb182c30e8560a3c7017405451e18f0a475e3dd91d6a3bf334465e87a71981477634185070979476e34d8784a3b3190432f51d78ee2187a8eac3770d0a00ac12b51d385aa02f409840ff82ae061207dc0fb001e03fa89dc497227522b64568650a37312148dc51d188e21c443e251cf8ca622b625185b3917622f444042bd8436091a0c6c5b3115a20c20c3c18700220632058c0350d460e5c15e8268815f02c400680aea39b017405751cb808213323edc7f10fb3002c3ed87d8903b23a440e51c78d2e132a8e1c3cf05660a1a752c04900960134023804523863a9478d8f6f063a46f47d491c70d963ec43d48f83055647261e78280a38f46f47d491c105123e0c1ee87a91f6147163428254a38704ec0248f1d0276012c02380451d4e3dc418e86cd237a464c8e08fb707ba3e143d48fbea3830aac1e78286a37f1b0414351bd8d820abc1424323817a0c8c098436f86de11728ddc36707c146e623384a2a1eb01040c450eda1da41d483b87a720f943b687690e70f5643d2876c7b30f5243b28dbc157039d21ae46d886aa36b1a742ab84caa3671a742ab84d2901f23bc40748d591da23528d8c6a50086133a447c8b1111d46be4778838a35b1dbc3cd51ab86e610ba8d4c3ed132d469e0ac845c908316f43cd47e38fc621028d2c0190183087c06051a386360c5422e51a18c5e20d629c85608fdb20d432987ed117d466e00b81d2905b466c416519f8d960a1a8cec157039120a63188828a33723fc45951998ade3e928cbd1830ca54656324821b025e09228c0c2192301464e36682888ff723943fd517f843245fa8c8c88d1023236c40848d191ca23428c7c76f0f0946363178560a31723bc44451898d9a0a1a8c3c8d111ca222a455c8ff1155461641288b490af23d442b5183a25622d2456c7e711594606319917f88f208ca8bec88f116220fa079c63301e545ee0d9820ea2f3222447788c8a2ef1e0c23687c2a2eb1bf439151738d7a1baa8b8c66f0f2d1bd637a87ad0f5e3e1a37acf890f623f0a379c6f30cde1bd28b7cf8f1f921ecc7e8516d894e23ea470c6c30f2d237e479870d0fca237c3a847e98fd223828a9c46f22a545ae895916388d6458a8b4c0ef0465459e29e861ea2cb1e8c3d08fc2a2c718b43c187c2a2c3120c8a0515f90f6209647a8824a2bb451c24f515b82be091a8acc87b10c323d4430515781e2097c182512da25a1d428aac70d05dd454e316870d0f8945461b3914f85aa11ec22e514d842618b4112514b880a1e0c24f91498f82451e895887aa28b11f40be8230a28708cc117847d031145061b283c0a27f1084107513d8c5a1f0a89dc21b0362091a89cc6a109a144de41b884391da210a441c7ed110523063eb88c10cd92176471885c90b723fc42d513582ae0062899c21b049144c612e82caa25f1d343e2912d91be44ae47a88f2a25321e4893c8ff105903ce10c80f3105311fc11947eb890a119410984a30192220411384a78fd620a2252c82511ea2012118c219046110de253843709494496109862708ca0892891c2150c76121c11e4657814a084232ac6570bf21952890c53f0ae1) (ReplayFast.packedGroup 6 0x1a4c97948b180b24a7a457c0592639229e3d09218844b084c1124239842a08e211fc215047d22863199168844f084c11342238426088a44fc3ed22c108f610a823c8477085411d48858a164daa415c8851055202e442880a82ab22f40aa4877917a22ea410c8bd10411f8643b87e08feb21dc3fa489b9162226a3fec8b10ff921d647188a090a7238c429480991c62022431c8e910c5214647488508fbf23d43ef487391ea227a300c8ff0c01219647f886490e3239445347f991de1fe23eac8ed0fa919b6462866c8c0322bc300443f90ea10fa437c871087d2036439843e8fbf21bc21f4155901a0552005c7df00151f763ee800a8fab1f5400547e18fc2002a956c69b25594bde02992f6a57b080c95e53ad8c6248ba948c06b252149f6102927ca5a3016496852f58a024bd2921c68b2485442e02c910aa3ab0a6c8ea51c180d24702191c065064520a610c882882c308740b0477b8f761dea116c219045908be10c822e846b086411a47058f7a1c12122c21b0489092e10d824a8487086c121513d88e644f21eec06907b94cfe364933ea38701a48e152f980ca4be28c9c06d23254eae02980591d614ea6229844d07c14736156814923994e9e0d48018a74b0ab40a480aaa7470b0c9d0c14b014d4e7e0898018a73b07e416191cca7370ac49a3539980be0ab418e8284a72f181c2bb53958d42173a9c9c2c30292029a9c8c14925814dae016936aa71f14842de9298a70b180c972c6070ae5483634e92e4a2a3190c2fa4329892a4542192c2b100be4834363832506524e129c6c37303114e2e02f82b125c5213643b884ca71312cc21a535d852a4d729c3c0b502194e161439383878611729c0c13106ae48fc1af80bd26ff1d8c182537d8a7215929bdc6c30f29480e90186dea6f300dc293929aa6ef1bf4890519f8d5649121eec3dd233d4abe95786dea6eb1f6444a53738c2a17429b8c6cb05054dbe29c8570a6db0a1c14283c323451cae319872aa6d71a0c25f536985564d1a9b3d15f0939475e8eb861f02be16829b2c15b0c3d4d8e9598794a6c301b436682ab23120a141e191a307261e229afc30b04ed4d763569306a6b70aac1e78432a6b34bdc18592ca91271aac4495357826a02029aac06907ba48ea9a9c69b231d4d4635584da8cd719ac36f534f803e0794041534d824e00629a5c5ab09b94d260fe85f2a68f0f3c8c452e38d964b8a467c7f5119e1b7a9a2d20501054d0e0a881db03454cd60ff9334a51f01ac94753418ada187a99fc06b0b8a13b2940c05525014cee163933aa5bb0b1c96e533d8012043a99dc75b0ddd15e63ad85758aea183c2bc5339846e072a3ffc8ed0ffd236647288d8a66f080499ac0330159237639a884d10ee237296bc69725ad4cce01e84d0a66302cc087486d91fe21b421f48db8d7e236a997c15103b600b40b8532d8cea1bb2995c2ff02990f1e1d783c7082e09ec1838356a6531dbc3ca5327a61a4bda992d31f00fd4c462d59310a6471a4c37e87530e494c8633484daa63f1fd443b889d09b14c4614986b926224c761da92d0a637080498cc03301514b1e02c92c725a14c5e0f980aca62b00cc053530180b24c02989c059010e4b1e963884ca6234ae426e530f89b64c360878803112d4c2e35e86eca5cf185430785c691132224477805925cd4c260168151097e068c443881391da204a983c3b504f14c1630a85c6a5cb00f49725303862e11721c2c391070a1172980d2c52572021a97fc5390aed0f3637c8712878f0f1c1e682fea5fb168c3cc4247848e48fa97dc15103454a3e35f851f251d4be618e91bca53f0ef494f92d125734ae444d52e58ab6133a8fbc5590aaa187a46dc69725c9205e40b88db23ed4bde35884daa5eb013496252f3855e1d8437643db87ae0f6c22e52f18a361bba461c8ef118619b2977c6bf0a364bb634b86f0a5d7481403f52e987321e2a973c89522154b26964807ea44f012c043c6b7244d02160428001010d4b9628d86eaa5c70f4414352e1804612fa8dbc1f5236d4b7e9558720a5bb1d6c37952db904a20ba902d20511114b6601192a8a5af010496752d58d820abc969c7650dd94b4635c8278a3871b048e152cf8a4a1342966c6b911c21e6433c85a30e82137418392cb91364ae413b52c98fea4b1e43b889d22154b1635a85a909b94b0e18f91bca583081416180ae85ff0bfc17a845ca57f462c44a52bd801a005495dc39903114ae6458884aa56f183c2af47d78fae221a95ac6c311c24ace33c8740a5630c042ad80f88b7716ec2dbc5b70c3d4abe8f388c6a55b1c8c955c6790f094aa634684bea3ef226426c45cf8a3a47da2e6c5cd0c1a173a953c76f0d4219ea952c5f709c217c2951c6a123f14a8602481a3000a020a941c3bd2505067e26e819f24fe226294fc6b50b5e137294ec0830fe722c43f9529b83f6017405652998d920f9e03084ec87cb0f9422583e6a52f00c40a2879ca52b1a543785293839e0734008811f0151200e4728802a52319dc947c5bf09d94a36008800d03914a2e00681caa5130a4c13b921301054a1e33b831d250b019414252838d5a015413c528182a207641da82790346212493fc8db102d49f616483ad8a5602ba1d4c3ad08860ea293dc64509c2171a93cc63f0cbd46260369188a4ef19043314af988ce11c457c52758062)) (q (ReplayFast.packedGroup 6 0x211a569c4ef051602944ab85270f6625b24ebcfff1fd22364735496da02e3fbc46c8e7092af40647f88e7311b3014405a813722164b1c44b83af1006073411b810c90030b0c0048093014a028c7ad85211001211e2cb888710861f5413c814f075e073a400c801277a3b247aa81e71eb920069e389068beb1b7c9ed86810f663ad475e92a31d710026004805f0bea4b349b645f5855a00222cbc0292795069e80f81118ede4dea004c00927e65052087c19909b900267508f531eb645444ab896d021e211c057813311b220040a58f590b2e013c88588971132200c93f85f5021a044400480b504de069c2f98e4a8beb25b47ad910b112e21c47af81951ca215d436c8595178a15343ab8f608b2f275c2d58f5f1ea63d7488588970bea21c436c864b0b2d23668a88f12908f043c4b6915105860a2c7898f591ea6503c7aa410f92ae454403093d9108e02bc0568133006200cc087480191b25044569410f9e26013c7a98e511ec6501c05a830b1002043a569c99d15a6065452248d9933a2b4c0cc8aba908f0b0c94c93c28cd73cdc7968f3900a20c2c3a48277108e210c46c88c70cd61cd2a0cc44107d11f763ee810ea82f00dc9e9c697099d25b64ab85f312d94ee63078662a6b31ab435c90189e7719bc8fc4bc38d7a1bc24b6cf5b2772018495d93d292af25b49ac8f3b12ae45445e19415a5ba15d25e1c0311786052ca00c05f055a02aa5e1c20528012d0623c82309503124c121496d9d424d6479d895722a2052c7ad857525264f944b68a81020e50145a08bc30e76163c5e254138f663ae2a08c49704852a06a028a80a81f0ed4963535980c24a6495d9359040a4f0e9e18f54a81b15dc29c940b817603da9eac36902c14d6603092bb25324f5279dcf5b1e764d629fec7590dd54b9615a805f01553cee9728f3b12ae00c426692690c8217ba9e7c36d02c14b9679d895700623d6c9f792e49e77255c01893ce977b18cc11749579ca23d6c8a893fd177a08149ac93c712ae3d5c2a59385106a2ee24abc06125324aec96683e51e763d547af89571ea5500e3ee810ca6b34d647ac84f11ead4d6603092bb1eae141c7af47dd90061f725decbbd1d41404e307865e977b3d6c9ac93f327fa404c8a88f5928062ef23ebc02927961aac3eb53ff855a017c9b553bf8d56014c01487d727954d669ac81ff1eb64f1c9df93fd202645442ba896d1eaa027c044936b27fe3d4a9acd3fd22a24d629f5c87111154efe9fe915125324efa4abc3b5052a2aec04f89569e773cdc79787a91e754efe9ac81ff277d4d667898f5d009e3d7c7648f571ca222140a88025016a4faa809d35900c24aec80990110a0e40928d2c2450c1a4692725ce4b0b5639c2a04c6430489501e0288ec91ca23c4c0a88025016a1f624b6c96d280b3d64a01cf5d0b563c4a9fed3d727f950067a98f5527ff4ffc1da8f12a7ff4ffc14a8f5ea7ff4b1c7ac53fd806e4e1426884cd27f71a749be53f99ebe1ecc7aa53f7a002409414a8feea7af00dc9e7c06127ad4f069e093cea7eb1d9437953f380c24aea9f8c6bb0ae94fbe34b84d0a34b090c122844b089a183c0b091a4917b22f42ba53ed8a7a03029f4cce519ce187a9f2c64904894cee1da83b71e754c862a584bca5134c8425e5151a7d24544944803127ca3d6a8a8c05d26764aec944803700223d6c9ac81fb0396073c24b915122654fae3ea8886a6774cec9f4c05d25124f9e0089308a6773d6c9448011006e00c499d93e5812a25ac9e3cea1026e39429dfd3bf27a14cee02e9013278e4cfc966930903f207ec800933b20494f8e8bc93daa78f4f1c80c8507201d404e288850520254f869ed8683005a23248c584bea7bf19042fa53dd8a8215da9edc6830dbd4f6636284eca7af13b433784d0a5134a2402e93d7015a07e47aa53d785863d529eacf5f1eba1e9c7b353d39ebe14447ae53d1a0024f3e80587a720054f3695c92d0a797152c8ee53c789f613c4809528980ba3d6c94480ad253607cc9df92bb0aea4ee435d93c70dde1d647b453c79d920fac34a83a91eca0dec5b25289858e4a229e2c54b09754b2e965910aa5134a2402e93bf03f602a49e293c6a7931a7426753c780ba0ab40a58ea126123d647a98e5100a6053c0ab910b016a3b2444a80250fb14f1699f93c39ebe1ea47b353c18f561ecc81953bf9eba1ecc7af53bd82ae4c22944d28903f617ca9ddc60d0c2a15ca944d2891eb54ee67ae84f91eb14a2614582c7055a4b9499f92890a223d7a9dbc75d06b14ed606a8018a767125c9d8c64322654ebe318847d04654e96318822ea5cb4b9480b84fb20494e8e3ac86f2a72747643209396a6db15d49b5c31f26c71b1c1425359a6b2405c2789010a6b3141427c900ea6773fbc14a9288a63b190493453119022002a944ceb9204a3fbc81680512512021a984c1cb039e125c979c64922654a2635680511096226c944901709f6136a972c51109f24062966c6cd09d94aee35f84eca53f04243ec5293a3b219049725289a67e1ea481652678d864b3290cc1db261147ce155936c833f015c0cf516f80c64a4a8b4c04b2511450e10c9142a2c31b0c9b151558d624d6247fc059262123d6238926691df1bf48f948ed88e2455237ac6f522dd23a603293a491cb00c49d148e380b64e4a462c203257522f635d933a9177) (q (ReplayFast.packedGroup 6 0x4a4c4bf43c78012000c2918087034f15e40d38f550f62392a0d3c7ab0f4640242ba869523e1053e00480030a463d62001c0870012069c001814f0bea3d4c7ae8f5f0012149c2778f5b2216227442688950d72014c3eb8133026e4f1c7ab8f13120200c4569935d002a3d5446283c68faf002429384ef1eb6442c44a918b1eae165c3eb814b1ca11f5e00484ef1eb6442c44a918b00a6227442685271eae165c35c87d71eaa24c401980a7257a0f1e6518ca51ca23d943d08f671ed212cc1e349319eb624068c594071d9200b48ee85430a9239d246cc54923b91f5e14a92c707fe24022facf5300a613bc885889d109a3d7410288d91ebd053e004814f0a423d620a7c1a71eb904169f585948007069c043800909de3d6c02e810515a64f1c2fa80531262000c7f887d71cd1000e00484b700a63d6c02e8ad3278e13bc35c910b112a225c44e918b10062134739814f0d06043400184be926324c47f785271fd524c602984d500ba2b4c27786b92216225444b889d1006213473989310a4e39b40a79386926325b449893f68beb17d47f685211fdd17d62ae810500ba01442fa852112c640622fac051204a275c738455d8aba14842fa455da02e1474808410589de07ec0fc90251fde4fdc80087af0d5a01443d4902b205a0444814915506161d2480b82770a3a210c0829010834f3acc2ae80090ba612dc2968f5f0f5a1e9c7b381a71ec93ace26a8f5f0f4e1eb4725ce4b0ae915767ab80090a3a40643d387ad0aba4082758d10b2402164a73bc75b23e139d67b0830124e9391634986ec978b01745e243c788660f1c21a414fa316014411b81cb039a493c0a783af04f604243ec8e751cda00b47224e758b2e00947724e6f89661d741af496393ae39ba498c05d03f2239473880b5021a08dc0e5924f029e39d477348519262258c151885110fa10da739c05d15a639cc05a810d046e072c927814f1dd239d601287e09cd720948924e4b9ece04447b243c5878a073a677c05526b933a62598f6893af02d42cb802913ae221a5e2d3e7014d2b4e01893a093af1ffc3ea810d029e4ce246ccf5526ba3c4a043c2c7010d17d6293900e8abb407c0888574834f1b249944105918e4f6a043c009051613bc1618087020a3fc4801940f2032148481293c10f621b249949030820b021c161828b001213bc0d38eb11d660ed496381051d6d069e04382c300123d6c0d38fe90bea1aac7f685210ab917d61618fe90bea3fac341804f051613bc3d987a90f5e3fbc7fc8ff70a421dbc7f6937b1fea211e26d8749255d17d6293855c834f0b0c14584ef0bea069c4238fff11624b1c80583af0f31211e290900127821eb436493292011069e356804f051613bc9ae83b51096210c44d88c722161ecc4238521201e4f6c3d4874920421ebc0d3901c908f211c80845f5809e0b0c14584ef0a3a149c2fa8fff200222c48aa92c72016401c1d786c30f5a46b480445f5809e4d74425889b22161ecc80b40878586002414584ef1eb6021c7588ebb1d661ab40828eb727561ea496383af248a17d43a487af1c952006463866ba3ce442a082c5212825021e161828b001213bc7ad80871e6e3cb479780510d5a2004799910b258e19ac8f383af2676231c08288d91e610416293810490033cdc1618f2f0a4204163d98f34810f0b0c0048093014a028c04e828b09de200408289d7010e33bc67690191fe2400c029910b22aa4d64963889d205e0ebc1db884d039e07348198277002e057c3618ad2810f0a2c7ad80871fda3fa47f580530d56136c8f388c727b61d243d487af1fea3fe40888ff6810f0a2c7ad9359010e3ffc7fe910b0d064b1c44a91e7075e462c46381cf27b6005c0ab874b1dc6401401683011cd5021e028828b1eb62f1413c8277010e0ebc1858ce89cd712f42a180f899d31ebc674910b23ce231c72593db0f324052725cf5b0e961e6481f903b207223bc81e4ce98f3240825e2c84b1086226c463910b201e4f6c3d4874b20421ebc80d9353203d275e08288010586002404980a50146027414584ef0a4e275c6778ced20323fc4801902500a64c04885915526b24b1c819889d205e0ebc361884d039e073413b801702be2b4e18393850c9249a430f80f90dfe0d1c3a049d78586024c05280a3013a0a2c2778f5b13ae3ffc7f486ab22164b1c8f383af118e073c00b92b112ae40124ebc5270aba149c04980a50146027414584ef1eb64d643d9901722164b1c8f383af118e073c00b92b1204e255e33f874b0dbd041640082c30012024c05280a3013a0a2c27785210a3a04147f48051277a400c35690011ffa3b8c9e888850d92221c3d68843201209e43b783af0f3504161458f5b020a3d7c7a980510f6640441ff8846820b0a2c7ad81051ebd2416317855e820b04142aec7b31fdd041602886ad0f6640443418847075e073c0e68017029e055c0af86491dce00b44ab84bd110e222c42187d510e2157408282768abb33ac67489050a72187c2ae85950e96409a4abc5430a9203e41809026908f1ea481686ad04f21ebc421902b118e1dbc9ed937b0e9240a2400c2c30012024c052828b09de3d6c400895713ae2b4c5e288471fda4efc7f54bc59cde39a473680530d56442c8aa92c723ce39d43d483af118e39dc46cd3db0e86499a423c0b500a24d6446c900f0052) (ReplayFast.packedGroup 6 0x514aa2dc869106151663638282a8af18c4118545588fe5152475c88311d551563189428a8a70e0443188f70f85514636c8750a89f10a4047820ea89b05f41d3544b8c7e17a43305449a0261592a23c5e923b151162f484e9036e1732a21c78316c950fe318943ea88323ec43b864ea87f1f1c93b543d8c8644eaa1dc70d22a64994176542f893250baa1cc5d70ca950de0b48224a86b44ac8bb5433a51a4a6aa18c631168150be08e93b0a85b1b04141542b8d4609923dcc8f70fce1ee243ac8f910ea1542a14c0e70465509e34d87870cf21c82a12c03f04c53a763888e9ca8471a6413254218c6245fa79fc631046537be247841f096936f640488329b733cfc6de805900ae36e26decf3f1bde01546de4f3f8092012c0268f3ea83f012c28086b9010647f426e541d83e6493aa0dc699282b00d41335413a7e6148c0dc80aca7e7148c9f952f18d2e4bc2a07c1e3200e20e40425407805e45448be92a8845700e40c582190456187a89ac0632269501635c82768657019419553fd8d0a00843f887ef235e210c8e28257126211a416693f6a7f3191c15e4ea581063a9404253f78d5a012c498827906ca1224406c31110ba20329e3c587278d4f9e01181e9268b4d1495453e3826647fa427c065109d4f4634c8e76a79700e49da818a90ab21b442a82eea53f007c28684be8beb00ec13342738fde204c42187f1076a0544139929f0be94f1e44484bca78b147c3795245807e49124b1c69112c54f0e3239132a78300341344eb98d4a010c75c53bf807e1a8c1d08268a75715649d0c03d09994e2628c84d0a70f1a9402184d2a6eb0b7c22e47018e020b7a9b6c02301054d760ad85a0a6af00740239356a6b316fc28c92cca6970adc1cb8268a6830074354813b26771d24467c8cf01014ce6352804309a14c862dc85b50c3d275e4eb8256a60f0c2c49852f383d20212929d25301e94b560eb8082908f1aa442352bd80863aea957c04122714a2628d84d09d770aa475d52678ad64d02922c2bf0d3247761ca8268a2a30de48a851ad8d2a1baa8aac691097945463478256a07f1a44990503d8d62007409d91fea0771afc377503986ce0f8a4ebc9d702e140ce3598276a05f19ac3f7502d8d2e1494378502b80da47ca814c6b3009604e41858081242609da813c6bf2047147c378502180d23aea80fd01d23e619bc134826707060bcc8d1845d07920a0280ec2f9071e098a80dc6cd05094066179845ca02f011c97b91fd00fd405602f80ac8fef1f543fb80d2a02307ec8f1500f876a2662805c4bd22f21b7a803c02d06ee095a7ffc52b006a0b0494d4ffd80aa4c1a7fcc6a304d13fd664588c89fdb0d9c24a83e29fd7180c2e54f618d32148c79cc6bf0de13cde07585629e6b06b40b04f3380ba07e40564f31858200d402f8eba9e5f1a641334f2d8d2e173a789c60d0cbd3b9e44887e304ad09461288ee58cd620da400c8010dbd3b8e35d93fc9d7b1a4412a917d097d3aee36086991d730a1c14282690652099a75bc6a504d13ad635282669d674ffc2ba4e75806e1332739c2fb04cd39c602e81f9014d39b69ba855c9cd300b40a89311265d392e32292fe99d346bc1f9825699cb017c15680a6991746bc12b4bc58c920af24ebc811107925fe01b8529015525e60be847d0c6608c24b6c02f0d0a1b7c464918b235e12f412a854305c24a5a4b1c02f271a095a498c6ad052e09da480c7f10fde46bc421825704aa09dc13c846906ea0b3424487df10ce0f02462c64b0fa1159e0258297269d158e2b186070acd229601684ba91471b34090828486570cac363828890a3055c9cf924e909f0cac9b147d7803206ec0984601a7c6165a2fac15103b206722aec0572695000e0018ea08a8b00a42a58595114a228c8c591e725110c961b383a280131b2c1424003800600247ad83250aba4e2c7b385450a563d743d18f651ed21a5496a454580a613bc9c58f670d6a136c44a918b0562017c7af85451eba149c1028f570b2e2b4c728455d864a135400180091eaa15742958f5d0f621eac725455d9eaa3d7c3d487af1ece18047b245478c2618742b944afa57e4bda1e3c6750e410c9600180090a8e15742fa84b70da20f1c6728ce70a5a1f5c10282b1271640843d0901f204615d41928393095e10d23ebcfff0f521ebc810901f0c031b2c994457981720b7a2a3c5470af23d622fac5f5203214ac80b45f58a42148c81243c7878e00222a2c5451ebd169e2cb854b020915e600485231ebd151e00186d10a8b4fe43d3938b1ecd0f1e2908f5c834f124c979419f8d761a4c3a986ec829f18cc5a040039d42000c7a940878bae25e2001c009000614ac7ae800909de3d6c0a7910b112a462c0018529010e052c7ab8e5100524f12043c3c7001213bc0a7910b112a462c00185290a4614ac0438bc5034e15147ab8f13280a067c76485471ece1af42bc8f5b0dda19f434984b90a923d822a3c7a31eca3da41cc9388833f1ae4028815103b6067a2a2cbc5001214a4291852b0da213bc03885451ead0f1e00480030a563d7400480a103aa13bc0a7910b112a1ae402880030a52148c29586d1010e01c41e381f903fe3d5c2a28ec91e2650140a8819f805a1f64081819e8a8b0fac2a285d719d221422a2cf5b1d6224bc2a385450546213c2fa85ab0b4e169464586008beb)))) (q (q (ReplayFast.packedGroup 6 0x54c69b586130c3a55042bb550b8082542a682cd052a623052ab3c12100720532ab2d56717f1314662f829d18a1323664c829d1919547e3778bf899f712cc66a4cddaa3e559266cccdd05320a4c66c4cdd99f60a3c66e556799460a746604d1d9a3a0a7466e521d853e4872682d5671a0a0a3c6765567852e0a7466c55659a3a0a5c67d553198020a445fe55258d3a132aa8fc29f05263412a13c29b053e2ff290ecc15053233b28efc1b9041532c63b086c12a6130be10f821b063a04c24f1c1f3014d22ee18080f48e2f1a7c18182668ddf1c5c3778ca70e331b0445d46ef8dde32b4145828d0e311c5e377828b195a330414d87188ddf0a2c37782050e2e278c97191df040a184c0fc861925c6172c30e93f32a45278e37781f9040a0a2c3098619185e278c34985232a3e4fca617d52513c51c5e145805b00be018438b89e38516559438cc71919451c5e309861d033e15ea377c28b0e321bbc10e821b190e01740e581c907a60f3c65195650ec21c5a38cc0352ac51c5e37986130c32148c29585c68ddf0a2cab3801b006e00d4018803313c619c433a921d05c21c5c38c8c2f194632c43488cb90a96509c12c883f111e45542cb84ef0dde3302a13cc6906e60df4a138ccaa61f05242bb521da43a559a4f1d56713c64876a9f861d006e182c01885610e4d32d63b086930e49313e3b086932075278eab3800d006600d414586130c1655a4ab58c4f069612cc1988663050a0a2c0578ca313c614acab24c4f815e13bc0068031006600d401b953f06be0c1c617921d13c614842958cb51982554c65c80570d56313c09b930e93c731a465e81db1972241c4f2858f13c54876a9f861d088e11548c6921caad754fc3379567006200dc8f28720aad3559c01880370c3a182c1a4834d0ac2559c01980350516111c22a921d8e421a6c90e5567aa0601844718546aacb329c1488cc0aac70bf4a475561a40a4d3a9a5c6a32695557e44383072abd275e347837d13ad557e4218276aabb20e48ea555b926e033c4a65559a26e095226dc4f709b5555e01880aaaaab146c77152078d2200bc9038254aaa71874309821f043604c41908570aaa3187410c860b043e03ec07a803d0abd553e0808572aa9b0a7c0ee8084aa830c74032936b2a81552e1478080aa8f551ca9455498d661d2428382910c01551e54f80c91401551665382971981550e33f82970dbd550630e8613203615c2a9fc76319a954f62908570aa7704ec61755398c5a11cc3e25537a2521282a9ac50f0a2e34ca80dc06d203554ce28a8685053a4d0281ec4fd207905c69888170aa631a4c37748ff8a0223faa97c1df0b56507aa96c6b9250130b60c980c9185954ae10e821f006e0062a94c911125a033c49455278ff2034aa92c28b0c3a184ca91c19f0ae1548636086ec8977462c25d551f9786172aa8ec6c105661bb2a8dc6930e4a19d4375426b807e09aaa8cc28b0dd94c3e05a930eaa2f19e439455158c3a184c2b8551380a64c3aa88c04d09b9543e10e8219007e0612a86c3a10315485637e9214aa17087410c8184aa13087410d85bf0395541602682992a09541e149950583d2020aa81c21d043e0062a80c6750e5153fe968884b1136137aa7ec21d089e115410d81cb03a607f41f04ce18a9e143c25e4c099812010c01b8bfc9813302401a8ce0a9f718eca6454f98b460ebc02492fb83ae4beaa7bc6c1050934be2de83e2987b121c2504c37987a15342a48c36987b30f42a78d2ea9eb1aac8ff54f3832a08ea75cc6cd00da3ae2a78c39704c953be06782268e2b1c5438d867aa9db1894a3046ff8f7a1bfc30f54eb8c4e50daa74c4c50a69539e0de81c3003109ae1d0826aa9cb01d40a154e3892e191c0e282bca9c318e45d954df8cee19bc3c554dd892e06c412154db8c8e06cc12254d98c8e06cc15e54d7892e070412154d58c4e5312a66c539299a157aa69c627298a461432854d18c4e53148c28652a99f195409f880b901622faa66c6a1255e1344a65c0ef0469532611f94c7905a19429b9c64526e615eaa62c46f0192089aa61c63b14f5530627885091bf952fe28485071c7152f68598e150a2a42faa5dc11b09d215d2a5cd3210ae552de8f783a2a96b05f41d454778c06181ca3b54b380ce1742135c6a304d5524623e9490a963019c27648f7880a0fe45ab48638c624512176c78308e21c343e088f711f2218c42c82eca95f03a411754ad8e22452aa55c7c70cc9217e432885ea95318948bb54a7859a23d2a52c59d02c1528e248835aa94313a4934549f806602aaa4ec475084a12d2a4dc06505015266166870f292f033c1775495a67e4b341f054938a820302a48c17d0459523e34f8266a56719dc959548d8c521f12a45c63123b152263ba85a0a90f11d425a548580d20a02a41c69f04c95206318927685db093c176843d06fd51fe23c84b4a8fb03a48c0547b859a0bba8e8c62923a151e629c855ea8ef1cec0908576a8eb18fc331546b8a8251aa13fc27f24a11c7638e87170cf550a623f80e7045a05d40bd94290c0e022400c922b28e7052406054718c5e197aa36c0e328d951be12d83a2a8db035c00c546b822e0302a34c367074d519e3e58664a8cb1a74268489f90ca1e4c44f5463a2ba1f0aa30c49f28bf451c3e2545d8c6220a4118803901b605d400c545388da) (ReplayFast.packedGroup 6 0x1a414255bd843e18742b8857709ca04c2addc785074d56e68c38712ab6f05e40c08018ab6b457c25155b383624b8aad8d129094556be24384112a6e45f2ad6c6a30f0956ae894823eab5318cc9be55a788a611141d2412382460062ad2c17700311dee1b5877aab470e941d3803f04cd208641088808e0b14fc38255a186d20062acfc1790031567630a85708a7b14ec29e82deab37182c30e95510ac956667db8f5b05223dc2acbc03d0a695656118958d046529be243848314dd564e01d8f2eab2300ec92d558f80ca0a1aac6c03901f1562e119823100721e72ac4d15f086d561e1b5845cab0b19cc337879aab070dac1d55581aa860eaa41dc8d110751cc646a8730a03311ec1c19018aaff005c0e747758eea19eaabec05f050110f621e830caaf702f416f557987061172abbc383060955d631e823eaae7121c11f5571832608e247ac46723a223d447e843b1106128aab7c49708b939ce01d8e72aadb066c31e823caad71c2c2c39569a25a5232ab2c88324395236385948caaab18b4a625545a2a618b48b694c4aa87114c18255418e6e1ce433d553f88fa08c2a9ac6450aed09ce02a8272a78f16349e3543b88e650eaa98c4f1233d4d0628a93408a8b13c42a2501f854e407a929c04324a5327e27d8c9eaa471d8c5fa55078d5a550aa76c46729d954160259506a64f1404a82502b8d9a40aa810c053264d211e27d884685530aa481046018a0e1802395c00f0e554b7e29c92de99471a3c651551f8d2e555226dc04d09b553ce31e94f285db1024176544d88fa5132a1bc46b286d3a9600e8ea48acf145c2b348a380da228a983c04b260d40fe013903e9d7b00bc75e52b1805a12fa1e2c15d0789085e01e92b082ab085c0aa551988de4cf2a84c64125fd53f632091aa9aff11cc6bf54f18c5e4df28aac02f22a932c61578cb0a80b0164a0254ef80d65422a2ec6a329e14bc635f92f0a5b3143496c5427805a4aa2a0ec05d28394e260209388a03b0adc80e535980d64d62a0dc4932761452e233914aa11342243d087a90f4e421a450c21911414b8e32492e2a82f1a846794eb580863ad2a08c2c12835503e2949416a59b01b4966525f8086497a9fdc49329b14d1e31185830ca54cf631594eea65f18ac250915f29dd4cb6313846b0bc619448c294eaa5eb09f492852eb88c6127269bc62b1a6d4b8e24c812f04954b7e9fd8560a59711fca2e529d81ce5242914c6390c4e194290ec411086d480e0e29410a35718bc32e418d831a08f28cbc3f5086d464605a8171804a05c28bec63d032a08f2803c11f02993b9e32187c70cc539a63248d8f823e44ca6c5c1b1092e0f7a6bfc62d044d35ce2c3813e9ae31a641824d339a6615da6b5c04128c9357631982329a974ce42b14d3f8fda08fa69bc0cb044d34ce91f80670ae1348e31186529a3b00d415c95628aaf154c2ab861e9a17495415e4931809624c24b1d1af12c533ce02084d299db00bc34884be99bb01740ab81f3039d336634d92de991b01ac99f8c8c99470df412b4c9f80b2211a64bc06b191b16fca7e4c81a40609da63cc2c5261531363488c4c98bf1a440178c5e98cb064c6434c4980b23122626c02f1899317e954837d1dcd317601791550a864b7a62bc02f0d220952628c2a90e2d313625e917d04a930be61781e3253a20fa624c6b9259531063af92ac987f1a44a074c2f8d22401a60ec69d007a3072610c1d5235530762ad84d298231a0c25e48bba32e1f1238bc03b0e2d1bbe66286ef11752fd625987ca8ddf2fd43098c110d7e1bbc396861d0ae130463b086932a313026651828f194d2fd63b0869305164c2a377c28b033e2fd43778693265a0a2c6858cf31ae2363c14982fd1a4653c43d18d8a97eb0a2c34987612a412fce01f956297df010cab146ef8ec21bbc349828b0dda2fae33b87848ddf1bbc99687610d260a2c9859229184122ee662932d0dde0a2c66c88bb0d3e0bf4a788beb2a8a305460887ad18392fae66288bb0d3e0a2c17e826506e63364a78932d2ac6010c01f801b001a00ec12686ef1a3a55049718beb17ea2fbc62f8c5d189a319462b953517e64b625facc99192e1e9c64f4bef808e2fbc6b58d33187e31e46b99535026a075c97592d897e746449974bef97e632045f78c4897e72fcc3d38c7a97e72fbc3d38c4097df011c05a8e691a6e1eb469f4beb803630246088bf317d62fd45f7932f02a202d402793109177547c3778d0519ba30bc006806518a23234099813511763102646c28b265a33643778d051a3a323466e8d6b185e01b46a585ab0a0233b401081df00924c92617c28b265a33643778d051a3a323466e8ced004235ac0ef80490c2618649718d7f0b9630bc6ae87ef00fe13bc28092cd1a9535762d681df00920a2c8f387ff10264bd46a5901b23120c1c18e83af18a24cf40d14c2f8dde341466e8133185e314409c8d5c9a3b08743098619043601a41ee83cf268e171c0e94cdd853a328a66cc6ef19b23016602921d1a393016602942718293366377828b2ac63004145800d2a61300666e8c1518020a546024bfd99b22ff4600828d18094cb6377828b0c3a184c99695650d26548a996c28b0c3a182cab182fd0076010c2b0932c9177086410f88ba99e7342c1478cf2996b1a4c65a532daa7e1c9a65ac761265a32d2a91d0272a45)) (q (ReplayFast.packedGroup 6 0x492ab95c1952d2e45f26c7c6490926363ab94d26f284a08b2b93c24f20115c961eb91a2acb30654b2c572387fe07bab90c6a30f0d5c7e3c18b70985f008c617562f80b658bc054571d81da5c6e0bd822cae3300d40535717802e005409847758eea187ab8ac13b1ccd5c4e2b7852ca8b7122ca2d57098c6605ecb84470183561c02b88d14711e5521e2119486ae1f06dc02d820e906320c411c4bc589262f1251bc169146d528ea5184b48f831c343e0570d88c20e02b85c1012a695c26077822ea5c70714971570786020d72b82c4670f895c0e01e879cae035b3cb1b566ba4b259ac00c51f58d9247d2b7fc7832dfb1e247f256fb859a11a43ef47c18f061f02b7cc00f002e0622b7bc48f083a12d2b7ac5fd0f895bce8ba86fd2dd145ae235916a8f171a843c556f18d3e1c822fcc5f904490f061f883c0acb711ccb2d47798ef216741b8539787da5ada1bfc36506fd069630193968343005c07b4007834a001c0d056ef89c214cab76c40326ce50dab75c03101ed5ba63378740adcf0db41f144a78c5a129a172c2e510d945a628086b922d15b9629c831f0aed5b8e3b78796a67b1afc33d4827a8f6209c99e43758ede537c3cb42eb86ea0baa8b5d16b10f64bd620284a08e030db497a4327864e1c023f0c16702d61f82189c69904d10c3e189843b061d129e2539162acb7596c8b6948caadb122cab656e1904a089275bc0431d6d516e0cd863d0782516c11e56df8d2a1e1a253c8fb094e50dab6ec011002a029ab6dc03b1ff159a6b348f88adb300ec01c83a29d533ed46e881391d515b5e07d8e6697c31e4c5f05613ad9e584c07c42ef88c60bbab6ac00d03095b4e07f96acada30e9c01f83a4ad9f004c00680f8ad9b00c4a0056cb8dc2138c29856c788fa5b1ab64d6ad006a0e8ab63c17d0bea5242b62c7cd1f255b0e24884b52d830cfc3e456bf8e764bfa6fcc2951bf15af632384e1025e49a2b5dc2bb07515ae616d80dd27d95ade241849cad6b0b8c3e056b38d321a541d456b189c24eee32293ba90632074418549385b6524ab57c4710e1a23b493287c0ad5b0e8cb4a82668e7f1a7c391473d8e7a1cfc33d56abad4e496ab54c6750e4507060e081bb0031561e3dd9586ad4f00e401d83a89ca7374c6e382911b8939467298e5f1b360a5c72856a58c0e1504aca4e519ca6397c6cd8e511cb63984010868504ae14548d788c92a0d5a8e09d8fc08e0302f438053eba7d61642b50c77f1181532e319847d29955a7e3b791710f092ec62138356939f273c2ee8bb0ad3b167430f55e588fa0604af2569b88c6128ab4cc87924395a5e418881d03d9567e23e82190c6625e4450872b2b3d47861d3969523c1567eacf953e8beb5a542fa83a2ad2b0e8c35183a6abeb1924afa569388fa06041d4803b04595a469349594ad1f01ac0e7568d8a8203e2ab7c3672add5a2e33f8c9ead130e9434f95a2ad0f5134225949c9b7b36f409e568580660612b41c82705dd5a0603181c8acff016c053567d807a496ab3dd147094559e691f800d24b559de2a49154aceb124c8995673a03615d2b38c64925fd571636487969be7192489d47db8fb6020a6f6d5c52aa9377e6f68ddf053637cab37d64900120f8ab14d6291b923dac14b8f88831b18f40c6566da47e0034916566b835e4f92afed5fd2cca2b22b34c2911ed509fe0da827eaccf124c25a566587fa104c4e356638d8e1d02b30c0130501589e35e96270f2d597e307965d81b60302b2dc4731a6d5966b238830acaf1f347bf5655a4b24f928a6c4732299594e2718574aca31c74382867aac9f14e4b1d564d84de3dfab25c6092a7d59261b383deac8f20740f756458c92590e15e80632265590623d818101da08b2b1fc0a72c7a00cc116563d8062029ab1dc4e12c7319142b85637806202a2b00d6011bf15676322959ca50b1b2c942563580b658bc05356338d7a1e5ab18c05b015658be0078130ac5b168430f44a59afe129409e562bac560a641498f52ac57371c1468dc4ac5358a414a82931ba558a67ba829f1b8d589e33986ecac4b0e2422e562386d21172b10c7c90969583e137960eac370d9c6c5c1b12c36362ab0fd0491bf20a647fd55eb8c920af4af59132ac3b0a6c7a9561b87c61b2c14280650485586603280691d3d585eafd9258ac2b01740e756138022073ab08c05f050d583e1fe8f6aac1b00cc1d4560b831e0af2b01d4592c055826314854d0f89581e0349372ac0b003414053bba7761722b01d193293615d2b00cdeb052238e2affc1c3048957f6afe840d07ee2afaafec9c707ea268aafdc36902ae0e8aafcc4670f8557de3e68cd6abeb112c1b49259226557ce3e88f92abe306cc10555ef8c8a4b32aa1c47b2a860e8aaf6c70f1f7157ae0d49258ab3b56742e455e989c214baaf3c465090a56d469b55e584ba0e8aaf1c4651a6d578602d80630411577e0fe82bc82e713842ba416f8bde0842002c173000a05baaedc6490e76576aaeec40f086d576e09792feabb306cc97155d78a9e417aaead16d1afd4e9e0d793a6aba7016c055525982564962ae8c48d047d573e89587c4a69b04b49a655cd8c5a11ccae28224825317ac10741238252048aa65c1812995572e12683a2ab93041c2469574ab8f09bc7b555c5a2da44f2413c859104d570e8c783a4ab8348fc006879cab7f) (q (ReplayFast.packedGroup 6 0x534c4fa46358d3e1ca21c6cfb51ba23f0c28a8f7286d75a9c3ce416f8b3a3cd2043c64b0f9a0d44325836b1f8e0e343e6842508ea05bc7f486250a7204043a183730ec61d9419f92872cf2158c99c96291ca218d40438aa1019227fa0b7c42527f63fbc0b74087aea258e404349ff8bbe27fa1c6cfc706d6192c3e68475084a5e4c3b18765067e12ac9438fe91bc2174c107821100c63fbc098821f017a03eca74962908ba37c41c4838d1f0a3edc7cb8dcf1f7a3d6c28b94069bc3192c7f484252f2604046f05041837259226f0d6291be23784bbf8fb69fd310948a2817d2eaa48d27e3c64b2b1e3fa43b287632d560dac3a1864b0f9a11d419f84ab250e3f1cb1497689f8f0dcc7e39040a50f4a1cbc850418c9617dcbbb925b0076378c4978fb50b163dca7e3d59b0a72192c2fb94cb0e5618cca6697452f165e34bc8933900ce378c7e34fe98eca1d8cb55836b0e86192c3e68475067e12ac7f497692e9e2ee47c28fb7053e373a7f4c64b0bee3fa491a958b01f64104bc09717030a5ab433997912eed41067f492352b1603ec32585f702565e5cbbb4fe9af26192c2fb901b1fd203ecbbb4fe9a036019c10c9739247e04c48208233045a4d0405e8fe90c125892b9cc0670ada049415e95b7267e08b43ce803b1bc643b46f8cdf12e7224aabccc59f2b755e5e14286772f215e4e8d884cb23961a841d4579180ca0a14a4d866f06ce1e14ad152ab8d364aac3944beb97d6568abc4c6950d320e925dcc5850b162ee2b55c64b09661f32b0bd791099956f612e959980820ea2ac7c3510f9956065148ba90196259a7fac9cb0bb22eaa1b5c36b06a25e527b9cfc31ba23f147b98f5d0cfe541c0108ff4aa8f010cac0436b86d6533e1a59794a3c3175c5474635955a5cfc527436b8ec6192c1b592350c6a478492d87650a621f3423a85330ba63ad4080937d0966134c33786a1074a0d9cac78ddf126a5664a67532f88de4cba8f0c63506d648d4325847d0eca14cc11991450f3a593c2f847058bae2f6a31ac36b0eca14c4263804100865e5423a84b32f110daebc987650ec61384033856d0ad6192cbca84b3067e0d2c23a84ab2036478492d87050a6a158c95286352bd604c4b8b95bd017a0dac22e94e9ac5232cc6188cc70a9e551a382c4e109c6019c2b6856b1d6a53a409895bd017a1c14ac3867b09861a8431a8369074953a62b696170579478680d847509c215b42b5864b2f02086c15e94e9254a14640fb91e10c6a158cb55803b0efa377c49a8a071bda2a928f0c36923c153a6a748534af2b192c3e657938eca1d8c080864b0f9a12cc19f834b20365e4c0be897929220844061879d0ba600ec6ef89351bbe533ea678ae2af27406c27080670c964a9482185351bca378cbc893412b3e1e72bc8c47d030200f411656ad84ce5ab2bc7d5870f0958b6313891886d30da41b555178ce6545aa74c01129d20104021863507460dae22b836b2c595e3623e95a12b6e0e9abc5c6330abd5ab6b5691ef07515e26a5b83a8ad17119c61e5355831e5d727e3cfb51f8e3dcc7e28fc32d163e9a685c6cb26aa342a4f9c0cb13e508ee31d87ed04755e1eb6c80fc81cb039400c57858d3e505279ac3691e6954063379500a98f18eca63823aaf070a5cbb4577f9b9e143c7cb5669acd23d52accd77f2b3204ec7295781801e0034098577faa8e032c06689fc9bc337844ff8acf019624aaaebc211041e05dc0e95085abae41e2820d0811c02410414b9084aefb177c51655a580725692bbdc8252a315de686490e70a06388abbbcfc31ba24d0414b8f72aeeb30dc6625773a82e0e92bb8cf5505d23e2a982d3050ae15dbe99085eeaedb0a5c300576b889611041d5572f86d20eaa535c03307552906535840f07f22902753c4852e5d36a66d48ea72ed6396a821c5e320855dae09a8dce9d4f04dc09c8d9a9c87018401a80aa905b20b411e4da99d4e390c09d8da8aebb18eca63823caaf3033406489f6a0a3121cad550438bae2782812c38f2af1400e581895529a628727f8c99907f2266a6f2ceb52e3214d26f0d75d1255377e6f28fe91bc20a4414e8dde9fd3379414f82951bbd37866f082971fd137966f28ff1051a0a646ef4ff1a0860a3c7014de5a0063fc41498de49fdf05fc0bb92589be3162c2be892c9bc740946f18291053a37c26f1cde3052e3fba812d0251c5e0a3c82857698bc6177c4ce57678d421e12ac0c47b007a0104ac052a7a54e0e929a0ce5d1f863ed47e38f731f8a374433f804b26815d967db8f850f5e3ef2bb1c5d717555d8627686770b415d7e0bb817f26995d6e1b4975aaebb533c567575b82ee0582bacc1b30bd61722babc6252bf15d5610882070b7e17baba9d147086d5d4604384e12e9f177c4b5574d8cee19bc3c2574b8bc62642b3dc4672cf657e2a67c585299d35760748d5cae93161452957478c76121c69f574588fa086433c957b2b0d421682090851d0641d484090610d661802ba1c5e313955d06a9b823eae7f1234a7d4a6b94860ff4535573d8d664a02b9dc5df17395ce62c28aceae6f18140b054c98c76121ca6456958c2a15ea3b7c3a70ede56eeb4a95baae6b0ffc4aa557f802655fab99c11f29b55cc600a800d03155cbea8c915f2d35217e24b8e68904f033c38788268703217c1c0572d9faa3f84925d1f10d76) (ReplayFast.packedGroup 6 0x5fb46984c8385760ae43d48c1698df1ef43a18745183222be17e873e8d9f0aec22b845107be0ae414587bb0d9e22bcae28c22915f1ef430d87bb08b6184430488af1a0e323c688804903ba1b248fa97ed0f3e1a8c67f85bd1a1e324c6818c6f0fe122be02588af0d9236046508cef03ba212c3f98c931a86320c64ec4ef2671324e287936c915f012c3de87bb2fda19ec35188af30021e7c2de87bb0c22185c3cb85ca915f22bc3dd8c9b1b0234e46be81dd0f3e008c04185bd0fe235b4637d18b25b122be3dd88af1b0234e43cf850d0b7a35b2457c7bb0a2e143c6a188411a691b3e15d845708a20f7c15c828b0d9e5fb445797e318de140c2878d2c98df0ae4c028c0c915f36e43dd88af0f2e308a457cc93115e31ba649c7bb0f2e3282457c3b503ba324c4578cef1a99324e3dd8849109649fc3f992a10106168c011879f1a8531be3dd97f28d9f0ae46dc82bb08ae11441ef828b0d4e1b3c6838c03191e3404688850318de1fbc8f392fd09b931be0ee85031d4a020c619801f05f631bc13597ea8d9f0ae46dc82bb05161b3c3618d81184632846aa850319de077442587f319073a9404187af1896007c6ca82fb04d6320a367c2b91b720aec22b845107be1b3c64983b5193619bc3dd87af0f0a3272649c6a705760ae414582791092212c93f87f311361e642d198071a9a324c60681dd254213bc28793391a59601e15c84dd09de601428193392fc5601627782b9182e13d499c8c0a916333f46488d17116234a2c01d80318161404696580389e6143460656338f7658cabffd7ff1a6a141c6ad57e5afca34a4c00c7af1b295f963d497e4afff142c2888d30affb1a942e757fb9aca5fe63d48d18afef350c6ccc7a91a2934ae69587a91b315fd6bfa84fb0a0e34b2bfacd4709ea34c2bf9c7971a215fc63d48d54afdf197c3e6516f8a4216fc0fd916eafdb1ef43dd86a50cf51a1e343854909715fae3d78d0eafd31ebc6c457e78f661e9c69457e58f42349abf1cd4d1a7213dc60b57e18d061a046a053ebacee15249f548bb8b061c2c45d49758e1a1c444ba57df88f208b2beec69905760bf413257db8e8e1be41748712a76f12cc9db4c818d5a32027a9ce53053a0a5c7a957d98c5e49da21cc485094610e418857d38b1e041cbe957d7890e18ec8e757d588e21c3445d57d38c76189469f57d187f25adabe7c64309260af2be6c02b0d1e0962b6dc3972db54c5e02e8033262d5f2e41c9150ac3f115422783de9bd7587c149828d1bd55f2602d80a8af8b0aecbe2554b8042552abe3c2fb1d695f1617d9592a4471ae491157c385821c5abe0c6b111815efe8f384deaf7b3d547b5828f1b915eeeada9124aaaf1104221933f259a0f7a822cb27200b1c445e6496fa00a25bc2be8974a00b162c2c28bba9fe75cc4a4f4df5ad4a555a6f3cff31bce38141468df49fe7401414c82931fe54016802828f20895ee62c4858f12d15b5600a96d4af6f178c32a57b58326122cbae57b38c6208d2abbc47b08a655dabd8d2db04791ed63da95f8af5f119c386945f2d354bd623092f4af5b18e42eb8650af5711ac11257a980ca53dabb4d7690ae95a1e2129686a64f0084993472b84321caa380c4210e015b360a596ccaf4f11e4b334ca38056328abd2c6952a3953ae23594eaa927049ca494901805624029fbc29727ed52b623894aca7fb0a5c9fe4c5d8d363172a5cc645297139b602b8e6c90a3018c42847d780c61f5a45dc625117552560359494ac9708641ca964b20495e8e5ce85e113954d9e2329366af4316fcba853058c8a4c12bcfc5412f0d5e7624284831665383670685071c5d5e6e1d292af07455e5e23887c2af23005c0c2578d8aee150407e578b8c76293abbfc17f04be0e8aae7c4672b9d5dde009800d01f9021e32580870f995dbea8c8b02a6cf4d9c113416f82ee05ba043c355010d0b7631d86391529021ebca80870eba53340d285750eca1d8c16e864b069612cc19f8351254a192c8a297770a7251e4acd85192edd5dde07d901b2c5236a449a573f820e5cfab55d16d23a1575e243917caba301a492748e7890e239aad3d1d11271533e08395d085bb533c16e54cd8c22186c2bb52a78c8a17221c6d4172b4d0b763ae8765071a5aac108817702fe083ca6680870aea01acbca84750032087c2a085772a6a1844aeb8367091e0cfc1a8845d292a406c16e96530a6a4ea475a92a6ad2b1834b4a575180d613b2b52c013001a03d2416c82d0ca53aa601e84ce871b1d741c64de5ad9e08ca1c6cde5071927662f185df13b1379604390430c8a4bfc2ba975109ce13846d480fb08fa5a921c6d6ab010e0dcc2ba87652f2a0e342ba833f06a2406c7548de4ad4b069411985752d4a5b3cbb4d53509d937967e18dd11f6a58a428a892a871b1d8c3a1833f06a2406c1c643dd87ba171a1c6c4e109ca3794821838caa8f551c26656518cf60b64b2857558cde13b2ba2c46f04495ce62259132ad5b112c22083a4ad4f5164a6b8284ab1f464c90192cca99b1924043864b299955be32a94e98b6610daa66d13309261f329a0c017002203e2943c54f1cb53fa60ad81849f8f14c4261867a810f1d740434f738c22186c2b84f35adb2496a728c50f2151378e10d956e871b378c1c64df1a6720bec2b14087a99e021a6f0d5b704612a86232822693ff))))) (q (q (q (ReplayFast.packedGroup 6 0x2146c48717188d31de63b8cba990700a46414d698ebe35a263bcc772d4215242a597e126795f8e34c80851ce63112bf0c03f010a1a6473980852ac6311299ec54b0a9202149df933d2fc202149df87171a425fa46bd57e1986a311c3d78c42a67b021426a84eb23ba0e5434f9425188a2b44296853104064cf40738186ae4313547b956a1810a47ec5714c77a3f6021463b8adb010a15242a58c7d0e2e30aaae2c54915b556b635e8b5caa1b1eb43d98d26a8e7479ca36c6ab09b54f36026801f03c6020a1e8c7bb0d960f443cb4c85912a462c6424c27984e1b7a99ec035072a07fc913d6dd031134963de831f2cc5309e61382971a2532166cb8d451a4a32128eec03f23b9316e3d08c5b1ae934d6b5088869a630a4c9134c6f910e479c26d44eb89de34d499e91b109d631bc27e84f71a6131be60784f1181513ae69a84ef267a46c42758c0d18de34b299ec4ef267247ee042861b0c12158438b855e9a9b47ec60785031a8d34d669a805b0c2213ac30d85729a93184430d857a9a83353469c84f11abd34d62778085006a02b422484571a6a350499e8eb69a6b021427780350156352400b80ad09d6112422b8d35266e08149e6946d0bea098a9e6c085006a13bc30d8459015651cc6a4c085006a13bc22b8617003234646a0c4ef010a00d405584eb1a6a3ad41a686f31a8235246a384ff1abd352628884f91a9935066a48d6d09f6356a69acd351a8235242788d5a9a8314142798d469a6b34b469884f91a69346694d933702c113ae27784eb1a8234649e68085006a0184056950d2ffe08149c797f6aa1b3504bfe8d18a67b4a8c99e53cda5fa5ff469c5313810a186c3048bef2f8e15926a0cd4125fa13ac64e8d389a8313ac2778517267233863dd8d351a2a33846a14d158f521e8468a8c8f1a811c4e37c87450e2534662758c9d181513ae3de87bb1a3219ec2758d192626141c285850f09de303c042845908ae185c01a8e4304ce356c94d933702c200649b6d46d28d54cf699b8205074d346698985070a1e12dc27780850d46303cbff8d63006a018405682050f5e3462989ccc325fb1a6408848418f761b244204d2fa31234bc9664c938092077464952e1999a1ebc65752d580462362950d31f010502161528084a4a717046c8519f8f7656b26c8c7bb0d961e526accd591a06323c6878d8d0f4234426c6c7bb19c135663de861b08b6184430487a71a2247d435187ad1a1d35563dd95c49a4b13d4a134085856e021268bcc8f183d338636485bd0f291cfe3de8fd918960c0c39f4ca19a821eb469a4c9b8d06143c9704c918a1e34c20c8c1910fb1323e3dd83972e412d763dd87950f2e168c1d788b0810b021415d8cc291ef23dc5bd83f316b931be2848d4691634f3491144dd8b821e52088c7bd0f764cf2042ccaf09ba0ae404288b11806044460546cf80760bec353c1470f39044615c8111181a1ecc60985bf0d4e1eec36741118d5a0ae414584f50f52308c64787b327b61ebc6098c6f183e17040888c1a991f13d402c919e98e7055c0fb81ce9163021465784dd05161eec3d987a90f5e56b445849578f7a186c22d86110c12350c8fa8d2c91631eecbf08d751b2a343c2e0937b00961e546c686c91aa6211c6b140858d4a32bc3dd80850f5e1e14687408591620214bf686a5195e1eec4ab86c30f0a0a2c352804309a631cc3d78d6298e7140c33588c70f5e36343a4903d2a0e311c2ad8d8892af02144588caf12ae60043528c5b8f761e124abc50305164c4a458c6a5195e1eec3c282b90f5e307a457c0432a19021635282b9195e1ef430d845b0c2218240428c0d23ea1a9e3d48c22810b02143538d4f115e1d8c6ac46a7810a32bc35287bd0c36116c308860923ea1a9c45787631a551a9e3d48fd8810b32bc04288b10c221a9430487bd0c36116c8fa87a92fce35da042c28b195e255cbf686a709ba340402587a91aaa1b0c6a88c8f118e233442187f304f24c1c1d78c5b00c632446a4851703d2159c752808518e630ec09982fb016e494a648c5c10f31323e64e950692af5fb43a188af12ae353c3a28d510d865fc24abd7ed0d4a1ef430d845b0c2218248fa86c50f5236443a28fd89163146499c479f803a04ec04046cf8d921e5226ec2b905161eec228845707be0aec3678c0719fa347c648804b0d5a22c46948957191e345464d88cd09ba1fcc68b8c930d92077c3cf85bd1a35326e3dd93db0e8622bc4708ca11a411376356804b118e233442191e70fe64b4426e81991925323ebf686c31a4a184430487bd0c36116c35291f51a2e0aec68f828b0f76326c6938c8f04b65c8264dc681193e3462647d25f0892115c135876e92af143c2818d151a2e1b24bf648b185721b3c6038cfd0096324415d8d1f05164a0c42587f31162255c277850f267234524abc7a11a4e09ac638801f25a922c615d86cf1a3e33f41458c912506210c46386ad0572301c17e88b11a4214544ab48b185761b3c68f8cfd05163244941884523160ae460382fd05f6348461a8c9b1a2a327433f8cfd19224a0c42188c70f1e1ab445886df191e32863a28d249937007433f8ce09907153c25e46cf85760a2c3678c831942341c64d804b244e077442587f3254234e401180830a12357a950c2bb0f761a943d287851af932863d486ce915f1ef44574c8f8d8a) (ReplayFast.packedGroup 6 0x4574a9c408d8c221824bf74085810a4c4c9c34085810a30d4046901b00da312a046c3d1186a4bf40468c2709d6116c69c8d0700461a242a4804b097a222c44888710fea18d404082931a3e164c2ca864b0e86361425987ce8c6b30d497e808d184e47ec09c813b18c21b3c621445b87a2023461391fb09d602143de874b0cfe116c67f82972a0e311c4638307108618d42a68c391ce61b3c3378c59260e34f43a0875d1a8918d661a92fd011a01c48fd84eb010a2b3c29a85d319c1116e61383d10e9630d404684eb25aa462c464950708b60a7c6ac8cfc88b713ac04683d1184e1d2c96a918b1192541c2a491fb010a2b849ed86a91a261d7468643d1986a4bf40468c2723f613ac04287bd0f760f44ae28d3b1af6008c2a58c450076116c6c386c50cf61a8c6c486351a120a5c02586cf05f6318c131813901021fc48c594270f5e31f41ca8d208c6b571461a845b1b0e0214036936a88b7571461a845b1a12021480d872d1855116eae28c2707a234ec2a58c45186a4bf46bd808d004647ec275829720521b3c63143d1986a4bf48fd8687011a01c461a92fd07a214d48fd808515c630d404691fb053e31dc6908c8f18650f4661a92fd011a47ec27580850c362b3c63b8d7b052e342480d86cd00da4dac18e9768811b0f4404692fd181a50441708d2d0d32309c8fd84eb010a1ef430d861118ee39cc6a78c3b0d121524641888b11a2116c3a1874722f2354222dc7bd0f760f346a886bb0cf50f460468cb723f60f444ab845b18ee306222dc08d18522e148fd87bb233e116c3d687a71b12365492486350d921c7222dc7bd0c36116c30886091ade35d434f87a123ea35da5c2c035184e47ec275808508a2115c290938f182e30c494d91890a9632245c28ca9077a334a618c085198e1c5c618495787a247ec343cc771af50f461e88687198632cc030808512ae406c625d36b18570c74a664c1780c214849c780ad253608141f14bcd840a02b24abccc9184e15243a58ca923f602144ab829515b5255e3dd87bd0d8a19ec3518061006a02144ab8521015a08146574957a3f62f344ab8d78979b1eb46cb89578eba2f32343c3d10f7a1eec60b8c1b0d8a19ec3518459983e1e843d68c231b1a304a1e8cc2709d6021437c874707a2305c605867f0d5211645f686010b2e221c44588710d0e2fc44ab8c03063a406a4abc2951182301c3bf8d168d0f1d1c6b044598e5a47ec36794cc87a30f4439684590cde1a8c4ab85210d0e32824abc061010a186c72184ed029254d2343c4590d460f4439687070c22182429086870ece255ca8684b32fdd255e61385490d5219fc37c84eb1aea34d425c4687984e15248fd8747179911661e88035010a099c17d808d12ae00d4042826705c2184430487bd0c36116c8fa867f00c2309c2a4871311a6223c2cb88d9189600b43d38c5b1856148499b43d1806a309c3a386f909d6021469c86890a9211641338e7305c20f44621445980c200d4042845908ae185c35186870a4234647218019029651aa343cd7d184e34e434486f909d635b434388870efe230435986af0f62341c6c0938b1a3d278e02e89e2988f0a5c0258c80986b023465b4c339b121e846c68fd8985334ec34f89579a2a255a613c08d1a8e4bf46af8bbb011a351c97e8d5f0f7a186c22d86110c121a8c8fa8c8f2ff518d63de86349777358c3d087ad1aca36346ad43d1ab72320a046ccbb010a5c849e8972119662eec2a4854b184e02348fd84d509d6021430d861118ee1d741e88d7b188a342417d8e730d9e0a5493786a318c634841ca8c850dc1309e8fd84d50c3618449248d2b18892eeeb908cb323f6309c5dd92491af61a242758d251a0e35a43678c6718852eee613972123f6135427580850f7a1eec224845718522eec2968531006a35a41908c4700b605243a080a70cde0804add826898535c846138d2523f6492404684d5010a186c308874b1a120a5c14a8c191a42311c2b94c27984e5c8404691fb09aa021430d861107a24decaa78c290d9e30cc14b829517da311c61a4c29810a11642288c5318520a5c14a82fb17e23154937814b2c9603eaaa7c4d50c361844aa7537b89aa186c3088c431a5700ec17d86a70ae5309e3a197211966135427580850c361844ae2875d07a2309c6bd8d070d12319e4448c82984f184430d808509aa5c841e88cb3267a165c443918b23ce232427587bb1a26488c2d18c2726f634aa613ccb30d061aac26a84eb010a319c6238c26ab8b47ec63b533d80a604dc2a252498f7a5bc28bcc6bb0e820c842b94d6989aa186c9244d618a9a04dc2ca4c778f7a1a7c17e8728988f00d402d814911c602ac102852c811b023465946e180a64d421e8c84f0ae502361e88699011a47ec27580850f7a1eec5688adb0e1619ec3708ae687a3023463b91fb09d602141e886ab15b61c2c9f0473f91b245e499e43d1ab8a357a046cc7723f613ac3de808d1ac21a7c39087431ad2357c35593e0811b47ec2758085011a0f44568873f2fc635ea39fc0850f7a1eec38b869f188619ec370872087a302141e8408da3f6021404683d18a962b6a046cc7723f6467c35586d102c6135427580850892115c62394270f42221c5688adb27c2479c29887830e86161c559873f125e442c1d383d1014202344728c32a67b1aac3a593da988f)) (q (ReplayFast.packedGroup 6 0x215468d8d0306f20edc5ab48558f5632ba41ccd271aea343c6ca9505242634c23ebc45108ae4cfc1ef96328e6732fc65780210e66354c6808791a2a220e4a8247338042013499387f10fde46bc8f39151258a343cad68d948e5f533466147238e4632fc2808cb68e47330c66b876511b632fc2868cb28e1307a48b446fb810a1bec66f8cf706f631b237dcc7f06f20df4638445980be0ad499b43bba07e48143cf43b980ba02b4054832f86a60d3c3e542d3855a4052167c04b2a9509d63618cc884e3479c26b40e5a9d2328a046c4230f11015618e91c88003335c042845900021a1433f952319e100060008cd71856023422c827101ca32a402583af010a09d402a88c9118e23348d791e70fe612cc16982cf19f10b4e02580851aaa1e642d1922319ce0b3e01082571842020a02ac6ad00a909d622c8cd718560234000827119521ab413a88c900ab015436f4275859e11646158ca90d5a09d446142cf9856116400082710f22039213accd7185655bc0468459000209c40728ca907720eec1f58ad909662e8c233849f10f221ec895827516360cbc1a38b4317920b4c3978be910d909d616787092dea21b2138c085052e0a7466d40e5800211640468cd7185655bc04280e519ea343425986ad009609e442187cb118e1d0c60b40e5800211640468cd7010a1aa4138804b04f203944218f5b118e12cc3a495070f961d8c6784271985632a2072c6a904f2210c4638c1700ab1d0c5fa4001992211640468cd7185655bc0428c0f1806306c5ff8be709661ab43a486850522305c64f88c9118e30348c591af108623546408bf101ca030c05b81470e46000402a8257238a2fdc170933f184609c413a8b89060e0d743b18c192cee1f5c01e8c0a84e311a413883bb06ca1ccc37d86f910a91c8e0428bff05221ab460b88c9235e03940a380b7119621c44638843181e09e41d78d5518464a0c5fb84b30c2218243e587cd0c96197c2c881fd0b7e150c21983472c2503960428bff0f7a186c3048bed004e490c8e28c1905c21d8c0728722992311640468cd7185655bc30d8611192215da640c30b00a23202648c08508921844228805b1922052425982c319120af46548cbb1992329402a93810e921a141488307190132460a4939c88b35434661408daa1a330c66b84590966023222cd56f2b721164acb8bbb977614542838c0a9777324460744599a9a116428a8bbaab73186c30893910aed56d60a592c0ab2f1eecbb3556f89661d743e54c2b99ae30ac3ae8d24979b0ac45e64d41afea3502615c2ab1ee630ac80d45658aca1332aa7c6ab182d543666b82c527e953fe35c805929fd53a6bdf883689bb1eec228845707c20f7c35e84dca99b1eec34a8784a97f00cc02e81f3015152be3378794a2b7056c8ad8441046116de10d8631275a16dc15e546f890e11943139463ab6a089a6b5c5651ad620d28e7c58f239d516e22984450745408605a902081cb1c9c34e856081b3036407253b581c24ed2a20cf171b92075c7664ff59fea266c20289969feb102c2088ab0986730cc55949cf9fea273a945c01125153a6e74d94411d2a152474754418a9a153c8544e9ba1d23a6c2a590b6a877100421b543588363fb29e8c4051ad14f0e23297d0a717163cab74d858c4a36129c1c41129d25eda9bdc58f0ca939ae73588b4a627118420184a0a60f191c64152fd8f9649da943c3530de130be14c8c2ea49318243088662a33f123c8cf51fb882e46ea8facf7d1fbe0c2c75651ebae4a49428cfc417207145e6b00828f053a4162684cd091ed145b6a208956a2bf178c3284ce199c21c8208ec11d2405410670a90411c41320e08e8c82a2bb152c2a48e60a253121cb4d511fa23e44a488c87a5212544a63d087af213d447e84e911f0f52445a820c4f51c71365e24284a29b1b3e5c9438fb89b1352fca5e482788de209a6c3c4672919361623388ac9b03575c8948c3c9afb06547954d798c4e1194beb4d6f8c4a119cbeb4d6d8c4a119c936496f92de160cbdc4d698b6612826b1d77b116935862f88fcc9abf50d445a4d5b882e12d26acc7c91fb53546166943a9a9f1e4c8234d47a28e30f211ac63301d208d268bc4751a2d351631994ae9a7b3e0c6e485031f1134e627b8dd29a6b0d941f9879328b534b620497269a57119ca314d218c8e5d6268fc0a1042134668af82249a2f0d9c20b83a69a2b0d9c20b848f07bd344e1d58203074934266ee828f1efd341eb1597bc99ff0b041344ce181e61c8a650c63f0b91323e24993c2990b180c118482d8c76122c4164c83893244ca63ec6410c3d314e629914c98ef0d9c23d946e98cf5aaca8c4c6388364102630c48d2fa5316e2a68f9c98b311cc412912b2c1235fa62ac1b911c1314e8b6953898971df40b195cc98875754a9c4c3b8062565a61cc3c9270530d633786750e4930ce0b48a029863017c99a4c29808e04e428a8080970f01245c3410f9086479c0878278984f1d2c56b4c178d0a1b7a5c3c02103ba0a640414b85816a04d48104acf83f258524abc4710e1a18943e24889806e44e238ec68919051b3e36e86d7149916b63678f1b0b5a3ec2367c5ab0b523ca2351c15123d51a1e8d880eb1d6918d627888892ced164e37e96e90e4113ae30886170b8e300c6118c0d18260edc2d48b8688b7149499c43d188e6) (q (ReplayFast.packedGroup 6 0x8922b0c6330ac113ae04284ea8c23021430844c1805a1302649c29f19251c4e33f8712a64f213c99352bd810a4af2154c0850551278e01989e298ff191c63f51fb891e47ea22cc52b08b130c61588c308dc313ec37053e786fa5f32798c0851e610ee634c83b8a78f012c9fe44bb805a12ea9ced57f2c254e06a9295469bc311f46f053278d8e5a9a984d5412ca10da622a83689be30bf46f847c188d21f02980c31d2dc940660429018987f0a6461f501f810a407a812c08520494bce2c5858f15ad4b8632296be9ad335a432852c586da06ac92852838196310a929d5cf10f5484e2f6922ea40b18ac9b352018bda19928f4c3ed06ca5c328e4c465090e18ec6bc84a3026e56aa8c8c63b18d6163c3f6516f87da4cba8b4c4652f75450623091cea107118c674505188d634da7a9c5e723b13d0e908861e9e7717a4af84ec5820e343a75dc1fd08653ae62598f7e9d3b033c74e4e53823e4e4a625c3a518960e8a6dfc11f2611351e3128467080a351c8bb4d998c4a5d5c6cad1832f5935de2f386649aeb18ec2f18d658c4a1942609c5dd18253556312967a9aa71284475c8eb0f6d353623888ba9a930b348f44d438a0e402a6a0c7c72fb110ee0fe8cde85df23e447e885911060bbc21d849e9a6318bca244d299ea6394c7ba828f1ebd349e33391d8937f209489589be982718f40ca8c129a4711acb764d1b8f4a3e4a2d9c5b3086d34463c18f649a1f414421b43c186ca0f02686c0cd019628424bac97521061e8c84a49758f4a1eac884493f80c601ac9c2493b92ea24ec385893e9a07340c6df8f4303c63b12681cd031b6207747784d0383b2075c6ff4d018282202c32940f78026003407b4cff8c8a13849344cfd83360fcc3c9848b228133e6a9b823c996f004c0068cb699ef0d9c20d83a699eb18ac065936699e33e447c387a71f1133ae321885499d3121cad894ce99cf12649d84ce3832a1764bae4cdf823e4f9266dc623090e33263888c2a998f16146914cc38b165eda65fc5850c465f5a65dc499183508e60c78238996f190c9d38119048932ce34a918e9953202c0a04ca58bb21942648c4790c623cfc636823098ff16740de85ca98e3176491445b38b661942636d7cf17da506a635c63b299d30ae233945f0945308e27092a6904307c441084a098431f2c3314c1fa24e448a60dc643276244d415e4c13890e3036b4b823c98171044603c4671b011ed63c184050f69300e28483ba97ff0f3cabe4bf780420a3c025955904f1151eaa9854697eb026c048801897e313ec2c8920126a12fb605b803922692fa628692f297cf44cc5e4c44104652eee75a97850ac52db6ac494c48e67075c3994b5d8dfa1b1433d4b579f7e3ab409c8dda968745348c88d7e95ff208c47889be919718b49b388cb07a1158626280ef0ac126fe6bf95391197030c38394f090ab18bc331484b8d8e0c7c61c828290831a0c35487450a9e402a3ebc5092ced1cfe356804b0532008439f82790fae0ffc04147d78d0a33a43f8473f80961a1414c8021108a212c8d787f304ae102c04146a786021a9a391c04b27fa0b3a37dc13923fd184601f8eba89d70a9475c43b9806a33fa1dbd561253d09d635c8059278e54c460b400199ae00041db87230e7e09d427586d1010a186c224861108a2115c1dc87d7267e5e841f0866f0d8a15dc8b782cb17764e241d195970df62ada3ebc3b908a2115c1ef884110aa565c3eb88cb0a0e5fe2465d5971b3121561dc845108ae0f7c42097e48acb51942b243b988ae35343688d41254600dc22883b907be5f943dd8854877307ec1dc48559e761e5a13ac73f0e460edc3688001010a215416584eb010a32ec6548ca5195e1a143d48cd3271e32dc64f827516b9215600083b70e7e13ac56c483980ae211a39fc85519ae0004391883908a2115c39f805f055a4ffc3c88d4903f6473239fc00115fe232c66b83b70e461cfc37d89bf24a65f924dfc08508ae11241d18207191226fc5fd81d718d51cfe042845708920e8c41c86d10f761e1cacb873e95ff232c66b8001076e1c8c41c86d1010a1eec224845716362bfc1d292af0f0a1cfe34d9273010a32dc6528bfb196632ec66380210e7d2c6e02f82ad266d2bfe00083b70f124b82465ccd700020edc465872290ab335c00088550e45232e41c8cb709f632ea42ac839063e0c746a4483988ae4b342de84510d9a5e841f191931a5e0cdc19d87ca8faf350c2838d648f2300241f182808e67008402480828e5f055c0f9803312c513ae042872f09d6337a397c08505360a5466d4723876e000465f87b3195d13ae14d829119f90ede66b8cc30eca0edc16386f289bb137457d870b15fd1376388870d16d90ede6618cd70eca00041db86f309ba304c6038765010a1eec224845108ae0abc3918c1f2dbe46b41d186bd0d7e4abc1f0980309d51c8e60987b1180d137660393f5299a0abc60f84dd2c661e9461143b79986335c00093f5055e0edc26e94cd2c66333466987a5195d0ede6618cd700024fd4157828b010a0edc67587330e5e1c8c67b4733810a144c7ad4723810a336c0258cdf0c361844304861727ce338c34b811127d24c04ad68cf8876f330c66b800127ea0abc14580210e461cbc39987d710720edc6bb8d290f2234421dbc0210e661f5c41c845708a20f840428449074a) (ReplayFast.packedGroup 6 0x3f7c18e8fbf16ae4cea623c6ad0d523df47ef806d117b0aac9b5489380de55647e947c19dbe3f2c3358ddb00de3f4c28b804d0f823e4414f888991264f323e0c06f1fa63b7c7e5866b1bb61f04334cf6700864d2c33447c187d6013435584d503ca145c00f8ccf0d0a0a7404187f10fde3f9c8d791e70966095ca88855d06e616b44808f7d05560f3c216466b9f9601bc7e98edf006e1f047b38685117a19ac7d886ab0f663e447f382c3188e12cc44a8899113a203c8d7927f109a22246278f2903f24d6c2198f7d075e0a449684c4f8056054402b81db0b564d0c73683af016610cc21680a106e609640b682e1018a088407a8e6491133f2c0378fd30f5a22247f14c4780de3f4c35580370aba3ca47388149173f3efc3708eac8cd73f2c037866b1fa522f60378fd30a223efa3e0c06f1fa63f2caa380b10cd119ae9ca86698f5a3f8a22dc5151f7d09ce281954e80fb19ac732406f88b61a5c037852500fa376c79688bc80fb3b7c22d806f1f7e3ab403e827327e240b21bbd0171fbd09ce34b902680fb04e400f804705160b1415d82af1f223d9c7be87c106ee01f43f88273235e3ca412b928f0cd23ec437dc4fd0df501be22d806f1bb6240e79686970a5222f2037cfcb08b63ab476f8071008e007c0f2806f173e0a2c16282bb1f2208447b383771f7e2d5c289807f12121fc47d891af0a36095c481868b2ac205325cfcead00e23efc5ab851312123ec497887651fcd2426023807f0fde479c88590171efa4b0c7ef406f9dbe3f2c0f2801f08b63ab4023807100de3ca403580691f623df42808b57259101be76f8fcb03ca007c22d8ead008e01c40c7820900de0a2c16282af1f223df41398b5700f901be0388fcb0e463d9c4348f7d00de0a3c28d945d133921a6756804700e201b47d885ad16ae1404992472380e23f2c75697c51cca04d443785cd0b5a0534484445b9dbe116c031805b00ce01947948ddb1f623df40eb801f0e463d9c4348fcb29d214045cf91fd244521a615d85250adb4fd47f3445b8ada3d9c434845b1f9521a6668856d1ece21bc7d892bd1efa3b7c4348ddb003e0794280902f173f5f14732804b12ff01fc09d8fbe90df146c99c48698a524ce22b6cedf0ada4be47be466b983a3f622b6c5591bb60a3c4348fb10a364aec2b785a31fbe3efc359866b028e399441d8fd9189e0b147c8856d2502144c6a18f2890d300ac7df87df8d7215646ed828f0cd613f49f147238ab2376c14780210d2e003403180671e523ec4a9792cf1f9519ae1718fd30ab2376c1478723058a3e4433584ef09fa144c7d88fcb257615bc96b85bf0b463f7c76f973d1e5119ae1718fd30ab2376c39182c51f221f0414780210096020c3f887ef235e45447f1866b1dbe4abc28d85c28cd70b8c7e98723058a3e442ac8ddb0042012c14787c101061fbc3f891af06ee095c3458fd90ec2236c2e1c66b1f6115b62ac8ddb00420a3c02587c101061fc48d791511fc61fbc8f388430d2e334466985a324463ec428d92af0ade15b476f8fdf06ee1acc26582571ffa1a2c7948fd90b86155a3e0c1e903c63f2c96b8ede8e470b8c7e985591bb60a3c01087df0a4a3f2c391804b10d21fbc3cf80830f823992434c2e31fa615646ed87df0a363ec4391866a8fbf0b8c7e985591bb60a3c3918697125604ec9998e648e471a5c27e85131f62409c7e5455980b60524163897e85c71c8c732803d016e051c10b8fd90e960b8c6ed805b0ab213bc28880ab1f960b0c95195ab1f21156602d8147007a0a4435686850dbe232446391af108619ac7d8851d015602a41618f9123aa3ff4ac442e38e4639940a380b7042e3f643a5803d05221ab43428101199e3344669804b0042145439f9507188e3e4446488c7119a0c1c8d788430fe6471412b827901060b8417382e306ca12243ce886f0fbe4fdc2aa855910d221ec64f83c1093a3ec40c781df0332019c1238fcb095214649908b9e8e47040466795971bb6012c28a813b2a661c8aacbc2910d0a016c0a480372b2e3ec402c88471fbe0c84ae285271f96573c4719546ab9f3f2c1488fb100b21a144238fdf014a1ecc7c88e6f1fcd571601b80ab2b730b0c7c887b31f9656b695195ab8f5e3f8aacbc0370292016c148856f0a3a3f7c055883b05863f647c8869d23f25562ac4cedf03e63ca2ab7c56f1d5955869068fd8a8bb144c7df542b8a123efa8c3cfa11ff313c47df4d438b7e3f2a336c6a90e920a2c28393db1192462c3418d4322aa008c7b382b91bb50e761458ff90cda3f8ca2e942b073a0e2c7c896c90eff0a7c6ed466d8d521a0c3bf866c9ff34efca128fe3072a1ebc7c847318a921d2435485070d0612e437c8731110d1c4e9ff8fdf1f220ab414d8f67006a34747ec95590a4e3e847df85490f5e3f8c9df8ff9073a0e2c76f96c9005a0b8446c91870e2555663d98fcaa6c33f2c6688cd30f661eb47c88fe301623d9c1488f7d26c21b44296554b8586551e3d98f90aa630eec617950d9cca2fb476f54e980c6019c2d647c183ca077c76f8bed1e511ee620587830f721f02a66c41f0f312f2612282430c062f229a2c0230a1a4d12a2fc011001a073a41dc54d0d16490c41d97da8f8b11c4ba987c498e353ac8c28c70a8931194456541b880a35a29fec4672b614fa6232887910f6449c412912303b6)))) (q (q (ReplayFast.packedGroup 6 0x1bea153c02b00de3f4c96b8fcb00fa3d9c9228f9103d201c4668818f041e0a9c7d888ff1efa18440328722854f00ac0378fd325ae01f47b392451f963e4428d92af03231ec47f1407d805601bc7e98697008201f49448fb080fb0084015806f1fa64b5c7e580710a0201f414782991efa3e4497c91c31d5a3ca45ab81df10d2242203ec02b00de3f4c96b8fcb0a02013426a802100fa3ca42d681df254101f603e8f7d005601bc7e992d71f9614040108071238601a47c881e925f23ab45ab890880fb3efc010802b00de3f4c96b8fcb2a5e1ae479486fb1d5a018c3ef406f80de3efc15b93871ecd01be1538f7d00de3ec402a84ef00e200ac2618fbf056e3d9c03e819100ca01a47c88ead16ae3ca437091fd2a990ade1538f7d00de3ec4355829d00421bec756806500f90a9e02a837709860a9c01582cf056e3d9a167cfbf06ee0b3c3f7884312620c1c3f988cd0fe246bc15382970d5a015427780710042471460b82e305c21d0c3a58fe71fb212cc2ad814d06b90dde14b80550056505c7f187ad1f9614649c38fb11f7e0ddc7b342cf80aa13bc038845b1ece0b3c7df82e316ad116e153802b0d4a0ade15b91dc854f0a5c02a84ef00563e4439f8f6708b60a9c73282fb04d656aa22dc02b0fde210c67787af1e523f8c0ab941704d603cc45742a7809613bc6a1406f80da01ba0c8c2a723b901f6015804119a201f414f829d1f22407c7b3407d80de3ec4355805509de00ac668807d1fbe1b1c18f936b054a3d9c0108fbf0df63ab40c88133027639945f6824724aa48fa0c8c02129e901f60378fb1009a3efc423903d0cfe01f2037c05509de00ac66885191f963efc0378fdf0d521d242758f67053a008460b88cd0fe630a4756831d20360aac7c881e9170e3a947948bed1cc901be03788bd1f2101be02a85192ab1015601592af1fc61ebc3998f9100de01541558f7c80ab3e4403782c300aa00ac02094650ace3f6202ac06f05860152037c1911bb6116c0378ad08d031eb47e545679bb6012c356802100de00ac9578fe30d023efc171874b16ae233a1bbc6ad0042313a0c8c06f005601046188f33266a07fc7be8f29008a016c03080af1d5a3ec40a58fbf1cca13ec37080b5004e267444a8191258d01be015828b0ace3e440378f67053a0a446ed8c311ef901be35291dc805701bc7e9802b1f221e2c1bb856785361cca1bbc02b1f2201bc7e995ab0f160ddc7d8802b1f22159c0378fd31dbe4a8c6ed93390a064f34aae8f668f170ddc7d8802b1f22159c0378fd31dbe13bc2938ddb053e013444443778ace14641bb8733a6723d9a1bbc56700563e440378fd306ee56b46ed46a3af421b14334cfbf0e923f7a1bbc02b1f2201bc7e983771efa240439f437780563e4476f806f1fa6475441f87f30ace4d64794845b170d00ae0378fd30056010e3558c471f6100ae2b3806f1fa63b7c6688cd30cd23df415586a31bb600ac00f8f6700861a9480e84eb203e39cc1338fb100ca01a473282f30a063ab4794884b026a075c1bb402b8ace19a47be82ab0d46376c0378fd30d0a0a74399936b1fbe1e2c01585191f623efc02688468f1701bc7e9856705561a8c02ac45b1bb500ae3348f7d0556159c3518ddb0e664dac7ef806f1fa60a7402a8e65241a3f6437c87450d0a3b7c0158c17119246bc4618ca304ae1da47f183730f151cce0378fd3053a3b7c015806500da3ab47d886fb1f7d1a8e01b8527040a405202ac6691efa0aac2b38edf0d463f8c9518ddb120239c439993571e523ab4b0c80548d4719a47be82ab0ace01bc7e98edf194620dc40986a3184e376c01b87c0984f13bc15585031f624da48c492cd29f23ca2351cedf194620fc3f986691efa1a8c6ed87331d4a3f9c79481d509664d6a334c06f1fa63b7c3348f670522309c3518ddb0096327401e8e65202e39b47f15017993a00f473286691ece01bc7e98291184e1a8c6ed804b1a8639c60378fd30d0a3b7c01587f10fe646bc46691c524861b7c1708fd90e864ab264ec6691ece01bc7e98291184e1a8c6ed804b1dbe00ac2b38ccf193a39947388fe30d42134428c8fb11f7e40f437d93c70f3d39c6025806f1fa60a4476f8e6d994620fc3f98d438f3e3efa64ec6691ece01bc7e98291184e1a8c6ed804b0d0a3b7c64e8fe3194620dc41f91af10861fcc4648277059e1b7c18381330e863f9c2599707193f19ac7ec4c9d80de3f4c1488edf0056159c35084d10a323efc7d88c4f85c61bec75646a39dbe00ac2b380370a4e4a8c1619391040a4de405695b51fc63ab479480451cca328c05a86a2984f159c0378fd31202376c01b82c30f812406037845b1fa5224e33784ce8cd3327433447c189de081405680611f7e13ec7d846698d4a159c0378fd30cd20a5c8fc8dda8cd3010c35282b704ce334413490190952558c7ec8e731cca4d2c7f1856700de3f4c76f86691bb6149c960834d184e3efa334c6810cd23a943f988cd0dbe19ae3a58fbe8cd307540eb843307963ca22b3c06f1fa63f2c4498f910cd201bc7e987c11f62224c7c88c471f9619ac6ed8edf003e333c342829d189e3df4025856712021fc43f7818f235e210c104825704f20dcc1d7842f09663f9a627c06f1fa619ac6ed829d0d0a1f047d888931f22311c76f8fcb0a2e007c9b4806d05563ca49b5901b0092) (q (ReplayFast.packedGroup 6 0x170c44340d180fa3e447e58699057e409c7d8807d1f22491476f82bf0d3201bc7be804b00563e84be28e651f7e04ec73b8fdf2216151444a87430e8e462c3768fd9284e19dc8ed8fe280fb01f40378f7d0526012c0158fa10046034444388910fea54140418fcb03ba3ca494785c281a303447b3802b1f423efc15d97c51cca152c38e88a51fb22fcc76f40d180de3df4149804b00563e8403e8c2f1dbe03443f8918b235e315c17080d31f7d04368858fb0820b3df47ef91f52065034e0158fa122aa150c0378f7d0096008c1dd87d71cca3f6401c93230d4e3f7c8148eac81a301bc7be804b00563e8403e8293004601c45c380811e523efca988b5680fb00aca158fa080df0abc0378edf00563e840688ddb1f7e1424082807d1f2230fc7b380d3005a4be4be28ead1cca011c2a5807f09761fc2082d2f916ad01f60688ddb23863ca4024802b1f421424069806f1dbe00b403f87f12316509c7f181051cca5b6c7b387d700f904160158fa1207e3d9c1cb878881a703446ed806f1dbe078c0eb8f9123863ca2068c02b1f4201bc76f802d19a23cc402f8f6729ee0c1c0688e6525f23ab405a8fbf0a9604dc9ff8fdf020a034c1748fd9196213bc29190211f6104162a586910ffa1fec469888b2fb640fc7ec84ef1961034697c8ead00623efc06881051f62148cb6641059e52013c0158fa119a23cc47b386910d8258441d7805f00de3b7c26a84f1021a3f2c2958bcd020a02b2086c5ad243104160378edf0d82082c082852b252a3f8a068c03100563e846688f311ece1a44360961100be01bc76f94131f6213c406892b0820b00ac7d084f1284e034644391e725ee02ce9ff8fde80df1b046688cd300de168c0598ddb08b2017cb08803327e63f2ca7b84950b5a055c0f989e3283a0f5400c885122660b6c307845d018208a407f40b39f7e00ac7d08cd100e2008c28480b31e5201240688f67248a18449df8f9100ca3f8c0ee8b570d1a01fc3f8918b097a15242a58fd918a23992068c0b31e5200ac7d08fbf0a1201c43608cd119a603447c892f91d5a2d5c0aa828307920f0c38c8fd9020a3f7c7f393b7265639ba068c02b1f421a442848023053209ac5c38fe30fe2462c8d787d704aa3f64170811481673efc3608cd102ae470c03495bf1f22184418380d11ece02cc7d8928f1f9607a4086802b1f42142401180470272300c0418e650fde00e43ff9331003102ce66880690c223d9c8e18f910d8256fc068815700563e847df8509004601c426a804d180654c47328ead16ae00e405980810a5e1fc40fb896284d72e1c14c97ca80df00ac7d0806f248a3d9c7df826b29ee406c022805f1f62376c27b84d9112a462c3eb8fd90d261d84a8e426b80563e8403792451ece00bc8e18f2904d6376c61881ff09de148c7d8805709b222548c592a91fc65e941cc833f086909ae03792451ece04347df8155827200ac7d08509063e3f7c03e81058a9259dc3a3810481673efc09c802b1f421424135406f8d8200ac7d08f9100de376c05992f91d5a3efc5ab850902aa0344135c92b068232c418f8ad71fb21d1c7ef415580563e8428480470046406cadf8fb11e52077499240b380de376c7c88cd109de02cc7d8851f00da406c7e5861101a23d9c97c802b1f42501c7f18ddb1f7e3ab45ab804717d2481c3f882e123161f5c7ec811598823f9a059c4ef00563e840378ddb00463e44360804d01665ea4adf8f2903ba2d5c99240b3a5f23e440378ddb01a213bc05940d199a2334c14c8f67007e3cbc189831b0712453a059cddb009a00ac7d0802316ae4c7c040406f80be00cca7b830700de4c5c0ab89e309de148c00c8133022a3ec40598ead00a64c3426c406f80be53dc3609611092a33447988f671e523fb41f1806f09de148c7df8fb100ae0342086d2f91d5903460158fa109b222548c5967700fb1c647ec406f8066017c360961106da006422992e5279651aa015c02b1fa601bc6ed80558ab2240a015c07d1f6201bc6ed802b00aa13bc0688f6702aa09ac44b8803054e3ab402982b700ba07cc4f18ad30266399405a810d046e50748ce85a3075e0aa47be829111610aa603e8fb10d56015427782a71d5a01bc6ed815500560adc4f181331f7e01740688f6703e62b4c73280b52a260c1c029868527fe2ffc15442b780de376c03e82a7056e3acc7be42b780fa01bc6ed80550a4e3f2c2d68f2904d62274426815501a23d9c2778fb100560a4467788b10f5a3e441d78fe303fe0e6421842a99fbe1c4c42342a781a23d9c03e8fb100de376c02a8fbf02aa1a14015804100b60b8c0a48f7d014e278c9ff81ff1e523f7c389883884d705540378ddb00aa3efc2938fcb09de01f47d886ab005615743708f291d5a05244f1415580de56e46ed40d180aa01bc6ed802b01a23f8ca0b826b07424efc07980a5030d034602a806f1bb6149c340407d80de376c796851d00aa3f4a037c06f1fa601f47b380d110de3ec2068c02b00de3f4c03e8f67248a3e446688041054e3ca41548f7d0526012c96b8fcb03d2058c6678501056e3ab45f691351cca02cc00e8ea50fb61c24a0f87f10fde16943fc884325a20ecc1d88155270e150c7df813b01a2034c23782cd087d0ade03e8f6700de3f4c668802b00820a9c79482a91efa1ae49228f9105265f147328fbf003a) (ReplayFast.packedGroup 6 0x2c47d881051ece0ab402f93371dbe317c7f181151f2205543b18fe6822b01bc7be93ff01624e442ba40d181623ec40378f7d000a3f4c0158fa1022a3d9c14d8f9127fe5b347ef8e6503d23f2c9c880d083d301bc7be80051fa604547b3829b1f2230c476f93ff1fbe02c47d886ab00563e84442888723ce157497b8f291d5a07e48e6411581623ec40378f7d020b00d40028fd300563e849ff96cd11d23f7c73280d19d5a3efc3a4933c816301bc7be92cd0b461b34af7805f00563e840028fd30d060ab4b6693992312406c75683af292602c47e580d11dbe221444887e3020a00d47b391d51f224e6c794804f2431041602f82d3003206e41b694a481a300cc98b801902b6172a058d6cd055a406ca49831b060e46241d786cd27323ab496685a300be00147e98b1b0b7e3b7c7948151009e02c47c88d2f03b20db40d18019102a00d48d791d51ecd02c6b668e65016a00ac7d08029258204cc3ee406f800a3f4c0378f67006a034414582951f2202c47f181051f62018405682050d0104160158fa100de3d9c0028fd301a234747ec81051cca1c7444391e7051600d414a8f911e663ca4356855d1f964e445cf410580de3d9c0028fd301a20a547c880b11fc656d434040d181a23f6403780d39a3a3d9a068c06f1ece00147e986ad00563e8434180d10dbe23248c5871d1cca034c7d882b90296390a069c02b1f4200147e986ad0d062004068c0050cd63f4a037c0051fa61ab40158fa10522034446493db193e00147e9829100de3ec403080d30e0e04540828fcb0f663e447f384b3158610dc2339148820b04540028fd30d5a0a440378fb100c2034446480d31fc600ac7d093db0e86211413693371dbe05547c893911d5a014408288ef1fcd05560028fd300563e848ea883f111e317208ac0051fa61ab4148806f1f620344464802b1f424f6c42282c32a963e447e58cef0d463ca2069c02b1f4200147e987ad18be1ebc7e58edf1f220b0c99b40d180563e8401780051fa60a448c591af182247142a182e101a603443938fd881a300147e9802b1f4200bc8c580d081a700147e9802b1f4200bc8c580d30e8600147e982910d5a00ac7d086830eae3f7c7df9549190239944b68eac81a73f64068c8d91f7d01f60158fa1112a462c676406f80563e8401780051fa60a44341806f05863e4403e8895113a46bc426825707e64b4203ec0051fa601649a8406f9f7e00ac7d0802f000a3f4c148868304ea24ac0a581491cca3ab42cb92bf0dc100160378f7d01a63d9c03e80051bb600ac7d08ced110e479c068852302190346068856c81a701f406880051bb600ac7d08699006a3d847d880d31f9614ac08a8edf02aa081405880ad0de23f8c02d86bb284e3ab40c8c4af1fbd05560028ddb01a63f2c7ff8f290a56504403e80d100de3df47c883e5076a2aec379834b081e2dea08ac0051bb6034c7e58fff1e5214aca08807d01a201bc7be924504023e441f280af076a271455d840d06922dea069c1151dbe491406941159f7e00146ed80d11ec23ec403e806f1efa00ac7d0910b112a462c45285490a963f64be18e6481a73e4406893bf032101f6068802b1f4201f47e585051f7d034600282c71bb501f6277807d1ece1a640688f391f610346015918680fb03447c884ef00563e8403e802b1f4200bc0378f7d051a00146ed80610d7e4a3c99b92951e523b7c7f181d902a2275a068c4ef000a376c037802b1f420b2493e86f301a23d9c3ad95b527220d043b0834d1f7e158c8fa8e651fb2152c1748af281a300146ed82c900563e8434c902700fb3fe47d8400580563e84a15807d1f2201bc7be802b1f42034400280d31dbe04547b38699057e39da08ac04b0d220a3c1db40d3800a034403e8f9100de3df49228f67058a0454069819f1fb1045616286951ced034e147802b1f421a4402580231fc64b649a28ebd112207540ef82e90fc63ca4732825702ae00e49c6400581a201f47c8806f1efa012c0158fa1000a3f640698115248a1a547b38fe3051e4b649a28ebd110e077c17488431e5239945f68104822b3f7c0028fd90df200ac7d0868900de3df435980d100fa3e440258023199e034c9228f67051e04547f192d9268a3af4443889103be210c46087e304ee09e43b6825706125bec43383c0822b01bc7be807d1f22034c9228f671fbe00147ec86f900563e8434486b325d21da446088870fae3efa069c06f1efa03440158fa1000a3f643448edf253e012c1db828f1ece5f14732802303ca22443fa897e800b034403e8f9100de3df4025802b1f42008c069828b051e3d9c92287170ec25f7417e8edf1cca0dcc1cb81e51fc6509c446889110221fd4002807f019204cc4d6842506c1034e068807d1f2201bc7be804b00563e840698f67248a3b7c1db868d1fc60e5cbee40d39fbe3efc068806f1efa012c0158fa10d220edc76f876100fa3e4416286b300460eec8148e651d5a0c040a380d32abe0d6a068c07d1f2201bc7be804b00563e840118fcb01a23d9c14782c51f7e0eec73281151fbe40a4756814702aa409c7d88c490c6a0c1c7ec876106020d6a0aac06f1efa1acc147802b1f421a4401186930d2a3f647f187d70df2221c44888c10fc61e0412b41159f9601f47c8806f1efa03447b38fbf058a00ac7d0819f0eb63f6437987d70a3e))) (q (ReplayFast.packedGroup 6 0x45648f446f79bbe0d3475a46e181ba03bc00c46df8e1a1f1236ac0b70412578401880188da705f40b79491276a06dc0448208876704941d946ad97da0af2354d64124b11a9e0808cfe8d4b5c448e846a38b3a06f40bc93d48d3f06ac0da93b48d2b2f24344c119273d1a0e24995ea8487126409182428d030464a6b467f8c4a36548bb467180c24f62336c7cb2fb119ae01e91388cd3539ca044635a3964e84bd9461188fe20a406d823101da32ea307c783080a18a469546018f3200122e1c4cd09960034baa45ad806e018405445a582ea59aa2cbc5e728cd15b68b184052ea5159e318847f10522fb4118455d858a0b0c29a42b78f320ada263c4e1254e56749dd859b0b3a1d64b899541098e49622acc6051845151632186310cc513ae31484db8e1630aa260c0a1029912f63859538897711d490f44b9877a2fda257d0931c720a4c82c445b88b642fc27b90e088b7143c28190a688b34614828443f89aa4c721eec3f907fe0fcc4de43d99f023e2427a8f82854f019c95d422984520a9a1e6c1752769068601c81a103090f2632181c183820af21e1c3730f061e247c743c18fd2214c40486d900ea5394209945105470ba415143bb8ca60ede31d8a928767192429c863324b20ec42288449057a44d411843b18432456c30f43a1a8be3cca1cec2db01810e261d4941104210e0e320936e86ef3b34184cb6513aa05a451642f9828a58f2171c22d045e1104169c60305790b3e2909384857f18c4a2342b78f260012154c47d1ab90a9e8ae8e5685073a2c83f854d212d09e6a5e8d8921ee143c716427781d218cc324811f17cd098e07495a8845336348ae8c5a83d337ac824900d051e38220c8cf6902ab3f541488f7e822b0a3482c410d881249aa082d09320920a4480640d3a2f258047fd8297206903463b28d288163163cbea40818bda476203ec4051a5501be3128c2a80db46241ee404b84be5682023c3d907aa1172021c7a3000900ae02780b50fb900160158fa1000a3f4c02185071f7d010e0158fa1000a3f4c03e8ddb00463efc02187f12316304496a85970a863f647328fe706021d8c393404380863e44002802b00fa01bc2988fbf1f42376c011806d1fa61a0c6148c931d5a3ca4040804b1efa1b3418e95bf008e0a947ef8f670d5219b43a4854b0dbe39944648bed235e475476f4081800a00ac03e8ddb00863e447d08fd319263ca4011806d1f7e30a475680830f3e078ca864043800a01bc015807d0a623efc7d08ddb004601b47e98043022a034446488cd23161fcc60892d50b2e02042a18fd91cca161c0588b5681a301f46ed800500de00ac298811500863efc7d0806d1fa64f6c3a48fdf01a603443f840d3800a01bc015807d0a623e846ed802300da02042b78b568167321415e4047808e55ba03ec06d00563e840028fd30d0601f47ec8fbf0e96152405986df1192462c25c40b3800a3f4c35686a901663df203ecd1d1ece034c7ef93ff1efa01f40028fd300de04147f187ad1f96148408641058eae1bf40158fa100da1a6c8ba872105c2150c62640d380563e8468e8f67005e01b403780051fa61a0c35480d320161b7c2a188c9118e462c8d791e711aa315c1708fbf0c023994018814b12da5b3c75692f719023ec47be85210d9a0ab4b088ce51f960a1424a87ad25620c1c7f18edf0e6a1a6c0ff872f0dee19ec3b983e281a700140828fd280db01bc0028fd300da3f640c88fdf01a6376c08281e881a7034c7be828b000a3f4c6688cd3053e0a747c881551ecd07a60368fd901a63df4037828b000a3f4c0158fa100be07a47b3829b1f224d8429082051f623efc4728e65207e4cf44438ead23ce0c749a88bff00ae3ca20f4c06d1a3a3f62069c00501a63f4a0c8c0051fa606447be80d3852e0a440698dda83230a2c0028fd319a2334c0c8815527fe3d9c14e8dda80db0a2c037802b1f4200147e9868300da3df414b8291052a376c7b38f9126c200d4102852111c63ec47df8ead0e961524370933d112a39948c582fb24de13041ca8ede80db00ac7d080051fa601b47b3829d1bb64ffc7ef87311f7d01b60378191051600ac7d080051fa61a0c668806d26d63f7c3a286f9203e00ec732871d0a9e222c44788d1079a0b841ce4191800a3f4c7c887130efd01b614580051fa600ac7d08cd119a6004c006806500be01b47568ddb1f620a7c7c8901d03d20bec1798e651096064438e41e9a03a098c13383830cde19c48d1828305be30e20aac69f05fa558c132800f001a0e3c1c191f3234619d416f8c39050102c60158fa1000a3f4c353803927c23b7a037c0051fa600ac7d0806f1bb602c4068d18b193502c60378ddb000a3f4c0158fa1112a235c058828b053e0a5c14e86d90daa3e447be8f6701a23344669901b20560c1c18f82f9071e3f7ca4187350df23f6208ac04b00923df49b48f2881a3136c7d84043800a010c7e940b191921fc40158fa1000a3f4c34180b10dbe1aac3548fb101a23f7a058c7f1000a3f4c36980b11f62034433441058e923efa068c02b1f4201bc6ed8023000a3f4c2b78ead18523efa058c89500563e8403784db1bb501be06880051fa601bc7be802b1f424ffcb668fdf1cca00a44208fd901623f2c3d98f912a463f9a058c02b1f4200147e9806f1efa4ffc7ef80d12d9a399401488411fb2) (q (ReplayFast.packedGroup 6 0x15a4990408392de3f02021c02d0086174c2f588c50c4a1e247f289b901be020c7e040df8f123f942f58d1b0ba60fac9c580df177d06b60d6823b09ea34e211dcfa90a1e37320d6cf951f36140c6e540838b16163c5b387b51741010e0168645008a168c3fa88c5008608ec2e4859d1f9a3ecc0d6964f19fe020c190835e847713840d6c8c51782037e2c58fc0808701143fa88c50c4a00b42d181b9035a06dc0d98fcd0f123f940218fb31322040c48080df024e399c11d808306bd26467e680f11cce264411dc18f0bbe23dc7c981f91bba04d409d823b14fd010e2e280429323131404d852e91330874b4e4817806e010410447f5805a075402285a30c4a264427784e1118a1fd41d781b9184616747e68fb31e56015c40b84d9113249fc9a18ee1031600e404d8e671bba04ecac081352e8d275e322913a902f001c02b88168feb23144c884e1005a01142d187f5184616747e68fb3010610b44eb489d9846166c27085cd11c256723fac4e10b4606b47e68fb3010610b47c987ab0f623f9c1ba8fe4810713bc0ea828b014a377402684d9113a1fd4041934f0036062c77049d7841e082c04d818a932325bc4628fc08bc32f3c51d8baf2bce2d32016c0450c96061c01689070fa23b82016c5e109c213bc02281870c96168c4c885d30fa22d947708fb3075e538c4eb88951132462c93f802d1bba013497d8b1b19fe04047e08625298e163c548402d89de149c2958fa31faa3f04016858518212c6e32585e113221f4402282e109de061c77084e11f66275c44a8b1b2df9275e2d184d709b21ad402b89d69637462c8d7942727ce3e8c9c38f689323192c3e880db1f991786022864b0bc217dc58d45e18c9617dc0228b7b29c6061c32587cf1f9a3b84bd183090b1617846b7899096f7192c5b2c42f038e57ca58dc18716352d5e91f937c963f34f401b83d896375d3c4838ed49203240406f8018920f24644838169129d2bce34b84d295af189445a8ad3a256258490495f8958746c434b8dde957748247c74a8188225cd24eac47f0461271631d8d3e91b32aa45248c6115cd071e0e389c487bb138446c41c787ba27520dfc1c7037e00624ebc0050b823caa4eac411080a26ea4e2c3dd1386102c5aa49b98f062d7a4cec58f0b0a2e9a4bfc3ff157125b61f68d6892c718147f549539246259c6a389529263178c48343e387d20aac1f14045808a25f2480c9010031214642884ae925732a432a4909810a5892481c58517ad202e92c859d24ce4a9a0a1c6551016050a22dc45b2081240691593ec91ff181c06048e5ad2a4a9a3fcc461272d040e0db88e4808b086432587f90c7657dc47f80450206189406d94c90ca2041c45f8883243a26e419489c907f24e2c19a89ee8207189406d863b0ca222fc44184871205036e2f189e6808b1fe447f80f30442192c0ea888d0c4a24041b9914502fa05bca4887cd0c0a180c06d8ee1003201140db8f2b02a224242e985eb2992585c0818fa3005a4c440b64909836e1724030820892031fe448088fe92074bd45ba4901890e18ec0798bcf16ea161423093d10ca523fe0798ba90b0a235e32588bd8f9a3f023fcc0f311ae1fe453d8995117a2a323fcc7f911ae23fca71864b085e279c20896c491ff235c0798ba90b0a538c47f89d317060ffc1b9842f1f0923fe3fc8b6291db1134b21922a91d3191c24c9133057a06f409148d791ae2a4a1dfc26f077d23960d6801891b3498c0db959c8ff31a8cb20965524b2070ca73922b0ff11aa635186a891af22342d2d4d90896536c0d981252cd61694a5248d5802a00340c448d38066489a468c01702b24dd213ad67d28f100be017869104e9233e00a84ec918f410c6b048c388ca518a45ec58527050bae42b8461090a0b3417596fa9163163c7e0418383063b32457c49905aa11fc44680b30486048c9d3965f226502ce0d481750165089e2358226914b31ac89388b30c76331a448c6a1296d223e2028436911b11fcb8e488ba2a6222693288ec910b1b848c0486f8c4a194c8c191d08f031924b84863307664f943c08be690d3533c433d2db29a9214614f8df88fdb18ec3f68c6a909b1f247e0484b82fa082a423c70b0e1a2c7a076c17b01da5f7a421c0af1bbd0dbe3dd836e9083058400c46118c6218421e4c47f079120fea789465234108a61148d8c902353c440891a0907300049334811af025192401cc3b01f21e749ee4801a742472c9d247ff88fa0f223fed0f523411fee09196b88ff31504b2e47f797c200123f9d5870f291fc623688ba8fc75914acf47dfa39251ba3eec163082e0d9c3edc76f233d1f5e3128d5f1ae901f63c1807c8f8b526c140806915011f068cf95d123f51e8e24c8ce7057a06a409143c98c623cfc1188039092e0f2405b93b085a759048a2949102fa181406d93a705a6112c0b0966a8f3f21ec9e1425b88f6096c1b38c4a8f1718bc773478181ba4e9a3bfc4111ad11dce02781090ed3209489587688edb21e445988f1094235943d897568ed311cc316914d044e52340a880250fed1cfe6b193468e6b4ed4b8d47338f560012398c6a109951cbe324811f25fd1c8e3be8cf68e3b11940cd863d19f11c6605d80188e2718cc10c85390c8a33fc2b0861f022e046c2ce80188d5b124c32386ad191d092e32394e704951c2692993128dfb) (ReplayFast.packedGroup 6 0x3f547b486850085020e041802d04a2164c97c93fb2f022fa41914251805a020c9fd859317d20d2c1a18b1b04a2107ca4d8fd50717377414b8f7e84a3191460b84ae8107164c0168be901064be4128978106470d2c1a18cd51bba3dfc58d82931a123e4c179831309524092128c02d06960d0c04186f309c213bc2c992f917d211dc170849329c606f425a843100360dcc12f8f7f1f6634241288f688107164c0168be9068611dc1c580832cda33546ee97150645020e2c9802d17d20d2c1a1847705c2124ca7181bd096a526c00d843104be34a40418fd51d723da427784e1238a3b947d9432399ae37747ea8aad052e0a7c7bf8f9329360c8c61c438b805a2fa41a185930d5219141a58c1701060e2c2708531270e34a2354d7a729c61aa42184787820625422c9c02d069604d45f4857509c2020a1eac6b909bd04d609a856f005a11dc1a1859327f65e041ea8aa700b6482c91f87871cee067c6b847878bd60d2c296924d09a5055620f8425095207e40aa43d5805a0d2c1a181350ade164c1ea86178bd6309a2c9c02d06860d2c9258617026a00b41a1884f069615bc0808be90b2601c4057805b014e5c6401b852d0ba630bc4a9892a8b2704d4016834b0ade49342c94617826a00b41a1834b0ade0404925924d0b2601c405788e3006e14b42e989031255164e5f485930a62134c01e8b7a8b2700b41a583d597d2020a1c5c9531f810966247836e82ab185c4a8404b8182012c1824135805a0d2c1a1924d1cee0e2c09a82fb01ee4dac0aa4135805a0d0c1a5924d1cee04d4249848f09522644016834317d23e4c7578fd51efe399c14a8137155904d6016834b249a0d0c5f4847704b212d466a8eaf1cce40641348135006a377212cc02d06860d2c9268e772566096423b8305242a00b40aacc8f02a90e2e01683430696493473b86452cea0e2c247899118620bec0aa438b805a1914b3a821906860d2c9268e77256609645f4847707160bec0aa89911a4a30e41ed84bb0f0e447a0aac02d06960d0c5f4815487171914b3a821906860d2c9268e7708ee164c182808508ba23641c5899120360f5c1ea89b491b34774bef438b8432021422e92b3249a23641b3838b11c2447a46cc269006a12bc46c45938696164a12cc2d9005a0d2cb318b5680870b842d18e671ed2020c01384ef09c209647d9883723ce010a618c02d06962fa48bf8b9f01052d5e179802d06960d0c5f4924d1cee2d5c0aacf6902aa2c6a617c1e9075a04123f6c5e30fd926d64c8937320724dac92693c08fdb5d2c3f689b49853180c95b4c278a6614bc34b91f0871b4e1c1c64c17a036213c0329262980719cc8b84bf3a40658141254aa7ac624fec0574a45954e1fb45224be9805a0d2c5f0c64b0f912f369ff967295571b3c3f686d715552f261a1802c974f166c3cb4ba185ae03025cfc4e12709039602c80e49207163c48141bd8c8a0af40de9258970f37c469492f31f812b8629681150a6514a627386bb2c710a6e294805b247e158a146d669051a0a54b0e428d9ebe0a347ba4115806e48c2082c105022a0a5414d8ffa90a32b84257c4af10a2382414b9048822b045481a4b7b9bba5a8c7334b67815e3ae47ea8fcd2f0637725b2c6252f1634042c78af083a307446d58dc903ce37425abcc8f00592c6e4a98aac878f19bc1e34ae1a5e62ab256bc58f0b162efa0fac6451c9649a492692b300c2173c5ae81f501552ab63128a4f0fda2ab2569c21d234d275e8c9923b0b9926468c9949b28b20a049b8960692df519441a496b8b7e4e123bcd7172f02062230bc6170ef211724b2c61b2c7600024a9c58f0b0a2b824a8c5eb1845251e28b850b1c150dc60de83708dc71b8c7e3402d805a2eba480c72d2e15231629680370a65227623d91568f6b22649a64745aa82139c9b7432ba51a03fa016c02d12f9011626586a1270100b6022802d065517862418a70805b227419a8745005a538c23287b4805b538c3a2887b104a44940b186271542030c44e8647005a11ec2f0871f26fa0d1c2b188c52672550c18284332aee11340d983ab2bbe5a7c4b148c599fe131409292592bea22c6a7394a48bc301142f0489d8c961f444588bde8feb163c5ef47b5af3a128a3bad64f064233fa3a2c0451475157e2a694ec865728ec3ef8a9283eb03c42b1402d805a01143a2871f0abe0cacb27873b19fe040432586250f121f347f289b903ea532454941f58f12192c3e68fe519fe5e04b8b818b09c23ecc2d185d301b657845ab8605184606e40fa455f805a1d1438f85390c8a192c10d832b09c2593c39b87390f9a1eb40d985eb1a42173430286170eea130c2af432b92fa00b43a28789066a1c7c022864b0f9a0cac4dc8b9d0b1643fa3d6d4e3085e071c7c943dd8bd60f723a2c97d2f2a3f042c28bce86fb177c5e0437b8b0a1fb2195cbc10b1618945ba8b4d147612148b4967b06f60df49b38f5b0186352a159cfa51f6e13d42818f97006e373a0fac1d50f621eb47c98fd503f207d421682b31bba3b841458f7f003e507a11dc0372791014e87b874521f5010e26c910b09ae014c7bf86b11d5e0cac7f0402d805a010c11d8953036617ac4eb889c84770114021962d2e9e08ec56b89230c76194211dc0432e9e0114b16802d2bb225ac569887b116a19542c48951128e259424292f481bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe0cc819514e11d362468ce2878304fc1e089de8d0b21e4b4d45378c4a5eba1e0c5370781043e23286270c76121c08786511ad22aacbae43c1805a04fc5d48a8d090e21d2016c13f005a277a0f3c07507f607ba016caf503ce04fc5eb86850b1e2bd4bdb88b9008604fc0168b2107820cdc5714685827e25da2a8cd752306255a29bd195005904fe0169195027d055623388ba827f04fc0aa8994827f18ec0aa86230a6e04fc2a880431216194c45f888313a644a44d94551827e14dc31d8155005a274c4f79347117e220c8948333136504fe29b863b02aa188c57a80431216194c45a88b913de24344d9887310121fa409f453782aa079c5ae804313a624344d981e188c632fa0b9c71114ad055645e815516f607820aac8bd02e6010c31188b5117221cc40487e902aa14dc2c28a59027e2a6229bc15502e6249a0aac155117a05cc31d8684827f03343878551027e1d3429b89008d0b1614021864b0f921c9c87d886f0d0905560b980430c461dfc0b988bd02aa00b445c87e9008626144a0870f28a20cdc49a48bd82e622f40f389270b0a4e0c53d48bd82e6010c31181e7117a16143bf490f892a487a3bfc63b12ce2504243877e917b192c0f388bc819f243c067891c8afb24540668a0883cf0cfc01641e1970e160c54c417383ce07840b98583170d05ce0168a99170e15f40b94b87ae9619520f3c8b522560784016833316c907860f0863b143907865ae863b15ea00b45db85832faa0ccc589410f88ca079c0878c3d1046078460f41e7a24a119408781e718792dee31d862322bd2d761a0802c965f3fd4203926a95eb0cf401649318fd251420b9ca8302421cec0b9484daa32033cb414327864e4484abd402d979e00b4426858512f900b601682e116ba1c9c388864b1ab100b6426858516f62d74426802d0b060d24597484d95ea213406685ff8c4617fa426caf5109a24c257acb87109a010c57a4b87909a2e1ca53804316512e1e5bd8931a3a223ec43b89310ca92dee021893c96cf47444a049f3819a27ca5b2d1d114b12bde8e88af6909b2d74325884c96bb0d5401649b1a3a226c25abc5a30692298a58dc1012ce9209e4fd8a59104e2a6256bcd0d1236033c4a0490b8b061614485487590ea2a32016c02d179d2ab6545858914f92aae0ec8e6a8e3b122c38e473580221cd21d0c1f90741043e31393e880af015c0874593a566164a484c39b1211212e212884a8977123c25d426b804209aa139c29d04e5178624385e0954f18c40404a6380862f6a530c51d27ad16b628e85ac85f3016c17c4a5d85622ffa160c2c11ec10bbe23182ee948b121c67c45b78c7e16da087c6b9021d235e242848714b9157e3289565117d00b62af802d175e1e7c54988758c7626d23cfc485090e298a34ac485090e29822afc02d11ae16145d7855f00861e7c43a455f8c961f3434a811f24065e7451d84110c46157c9b3479f890a2522016c8d70b0a160c311879f13de24345d78995005a29142078353134d2916243863b01b635a2016c46300591e7e46b8585175e192c3e6890d023e1a54901898b139231643cf49b58c4a26d250ec5e30822121c31284671ad11dfe231877e936b119c3bfc5e30efd269631384651ad1254e3859704805b26cc1a6802c92a3054401548e1890a2382495c70b00dd240e8e88b0290eb23844a045ff90de474438885ff10e923febb78a1c91c31c4403748d9a86e2dd23d6c4852d351a5634a87ac90a31c3c3a647ed88c623ca352c4670d491a5632386a30d2a038406a868929ce091234ac6470d461fb434a94e70d12185a3f6c47d030208b2354c04306b91a163858b2e8c2f44cc22688ff17cd164e9268b5c89731afc2e341f5a93607d2254d0892205010e021897c88ef07e4694432388e622ea14dc5c70372589a128c48f1ab507d6901966117e5064635b84b882ab26142c18976808700b41988042826b4ae4a024105ac9e138430b40919c5a3d2c0eb8f0880872f2409a80432c9e33fc427810109c200b41a58be908ee06449fd85eb0c2e01c490580912aa648fc0aa81f525662d9408282fd26fa18144a88c5524f507d60cf829a83232f2409a80432c9e33fc427810109c200b41a58be903ea01c4b3f80f1098a00d42b1819f0a5a174c495858f03222b9a0facbc9026a010cb278cff109e1384016834b17d2309c2e981f51f82163c5738ddd1f260a4c7bf41f586960b842548eb91bba2dec7e08fb30c4a0bec18080f10b1e1ae47b48d091fb606f44d28a4d0d165ed45fb4135805a2f2409a8aa700860d2c0fa4135805a04d45f493fb06962f2437982510b260c8c0329285050a1736ba6911e8b2700b45f48043179204d41a586f3083e26445c342518c4a4fec1a5847704a20c8c6f7899086471bcc4284251a7f61bcc20f8fd51d5e37744c88eb9052e04e45558a44826b00b41a58be90c9604d431285f71f9a2b5c3f64135805a124c5f48477191e12d432585f7005a0d2c5e486f317d22d9ca71949a81072e9c2e64043805a0d0c09a86450b26020c553805b09c2010c9fd9262808700b41a1859301062a9c270805b026a2fa423b80a72e325e04019849329c612d421880430a5658ec97386bd04a1010e01685930106016c1a180a72f02124c5f484772e3212d4a71843106e60be41a5804284a31e5cb7195828087) (ReplayFast.packedGroup 6 0x427a21ec49b0c96070c3e8804b0226121431397331ad62f8c5ca83f926ce3e4c061842715d61b647ea811f09821bca0e1c04b022616a40e1843d14465ccc51e87930bae1e641fc8353140e09bc64946818bae28d221ed7330f3200140d88ea7069a084e5968793161506c65ea8793171d044e24b836729ba106c0d88d8b0d02044a0e1c30d0097012c0a9c55f13cd012e109815301e6012c4c5804b0426054c24d864b0f9a178c079864b023e19243fb926925fe3cdc1a2924d0b9e4bbc95293271c66441c82a8297140d012e1098153090a012a0a9c49b0c961f3450482a908ce054c0e18a1084270d3424d864b0f9a084c1e0855f087a262c2f8904306a6217c57b879908661d6c886908b0f52441a21ec22117ee277a109c2a908ce10f410984850946220443b898b147a189457a443d887a126c32587cd0936192c08f94e319fe27642fb83530866422c2088986887b119c109c133023e084c59443bf887a0efa16cc47b1cd23164225977e809703ac23d849b023e192429c92ff24d21b141a687f7172e49349598741068a158c30482d922d2378c44e816309a2139402584332b750c36b99811f0c92337c0d481af061916a68a2949101c2035464f4537994a05fc65281b3012a0822186d26901b24bfc26093d88387121429b8a3e82a7192408f8133046e14e42bb872d165200963138485059a1eb48b4887910f6216c0a9882524c22a8405a80250385084e3138485046e0b3475387ad22d221e443d885b104a2a8401280c502a6070c39696710abe277a0e1c30d0b520c420a9c21302a621b2037cb4d038601bc24292091aa901be45681c31abe26643c0848500de2be65b78711160126660e1849b15f227042af86251b2e220443b8cc310f2216c24297ad17b62c045b48cff1332593a6afc1c31436189c3f58b00976300c492d41c392fa070c6b18485093635543be82d31762357a456ca63090a189431c84671159231e59495551475070e6b1849b0c961f340e188c69ac728ec6b18a631ad718e42328627090a22b62eb88ac9ac7189c3f58b289abf5134b4995f490c3189c23291ce8d0b189ca2441c387821a8ca6583c12b3e070cb2a437f86ca11a443d8d5f10c20dfa172c62d0d0a0f4417293669ac311e4b944d5f90f221ec436912b2d69210604a81ff1081356e0d596e69a97173c0a64773890e46e443c887b224e08fc3b9823c9a87121c31697ae9a7f51ac62dcc5b029934f631987128383125c0e0428f851e37a481882971fed33e64a38cf89a73406c14280650ae934be22194189a4b110c0b04d23802200340e9428f851e0a4414e8df6851f415c1478e36928f348c4a38c1e9a47141428885131c1d348616284349a373f146ea81e51db1342676a8ec303be36aa680ce252ef213fc70b4cf99c1a388a67bc041099d33be03581ca99db0d141a9872699c7055c90b4cd3a036377a668c79107bd333e07f82bc99934e1c1144cc78f420012617d525185d16a6028940283db16a42d781ec9963082c10380a10bdd32a6107839904113296a6d816f0d11327e9d386050c060af4122844b02321a24ad28160993b02549d34c9b84de0ff4649ccdf2c06411c0fe9052991f081c04f96c8990b105c1b397890dda548435e91fa990311bca4c49998e5a2662630c64511311fde08f86490fed2e5e08f864926fa1fde97f859324d10bae3cc87f7172d088e41282eb04453176213820698271044609471381d214e43898d6a84971504125462b8c56348a094c0a10251044e089809f02ee081a62dc11b003131667348cdf089a06a40d7936d274d230e31588c298ab44d41074c51884e195a314c4670c525182627c089003131361b396c68473040411c820882ef05dc0bf801885af0b5ca354c4b8bd65ac238ec3f90e39311e27092351ea524fe66f811f127e06949ec93849883151431886431cd2337c08f885f08822f9c11880e101aa055ca73968f0eba15d24ddc5e70a5926660809260931303f40a64401854e15da1fac40107ea46a2200c999080226ea4c3c98907ea261a61fc47d2a7e05e49da8232909b11bc4264be98c522fa261dc62b154130c62f395e8985f4e1c1824c1fa156439c2868e24982f14d435f852e821b04347fa4bffa0d23a2c2a5907e97ef26cc633898a97e710ccae34b4382a22d0a5f4c48519912f265ae85fb2f692e9e0cc819514d92e1e9a096cf03952dee517816916d52d7624587930319157e2af8bce92b325640648b0496a711cc388884d859a213257bc11f19be06942ba957f2a7e01acadb4af58c723292555c4192c9129c631c89b494af105c1924a098782231e32588c6877f12241df493988663c5a439c2db121d157e1e088730c462f6c31c85d90abd24c62298445074d245e49c9519122d245692096e7031122ee3b1822890e721cc32587cd07822f6c2ec864b1ac121ce43983c117b6176445d85850c9617c47da48bb91760f045ed85d90c72188c32888b522562d9a1dfc3fb077d22ee1a583c117b6176445d49018f262b020f3c19903cd22ee32587c91ac121ce45d8baf1b1e0f043118349069e240419e82dd0b06188c48a85d90c9e22d4895862310e62d9248ac58305ba2cb4575870f268e24c445c490197c60cf454c874d16a522f66c78bae91770f0432583550bc61f346b048758f2629c2439c74d15ed)) (q (ReplayFast.packedGroup 6 0x192c3e486f31f823f543a4874b1fc25bcc7ed427782de18eca7d8651020222cc45a8551224e209406c827702c64532081c16f02fa524406a80e1276a040c04482068e6b0b6411e4713803a0c8c3408025169a1c4c31280430c761cdc4bd873514711cde8c8897c8e6b21a459347138086192c8a289790c0e5244ae09535256649343e487852d0d1a06191868107820074a3e8b4d091a036c312975d031e279c31d86250ca222d441297b508ea28ec8a687dd17251b8e38a937c8d032d344be80db0c4a5cfa2f1c8df12ad173e04a8c4e88732fb410743b7876e534a187c2cd1112255a178c8f111f221b442c83632b960bc200ecbdb06462ebc5a685e3003a1b8c340830f07821c4c246863b0e6a173c21c47358bbe5df47538b168e2718ec3118651117e220c3d6871308ca2842389c62324d91a061e086a9078205bc340862306f62fa449e46e38bc62f3a356c4730c7653ecbae8651230a0b62354d29d14c51a068a29491276a046c27493848bc7178c5ed464f8c66098c074896e8bc70c8c5a68baf091a18ec2f185cf047e040430bccff06f9178e246863b1b09173e233848d0c76449c3b645a9816e0062191c02515250c4632a89270b162a0a187c34d14c508d631389f882e3157c4f4410f8abe264a084d74d235900765a685a9004a08d400e830f1766123431d83110d02189c087846522d2128c43c887b224e209411f912315420424085815102e10c465d9863b091a1a1451e42d18c4e1234168430f969a007401285a9046a0c3c188832314721194087848d0b1318ec2ef8bbf13ca1db48938439847e448c080818f18950c8e246863b0d0a28fa188c63b026635b41888d430ee50c462468311125628ba188c63b2efa123467f964f02021cb411f8833224e217443c8438861f2eb431d830f144e0c4419144a5822e15ca191c32317490c462e997432e7605bc27080a119fe14bc08d811709490c3e5a6848d026628a431382d1aeba53ec084804f0c76189c32888b52256454c3b4401d804a2a540128b4d0b5208d453b8a99090a0074168892b15090b464fc86272e96177c168401d890a192c3e9801d07820c3c23284a3110221dc32a8583155a17ac7e6430f925627da00ec4850c961f4c00e89f90c4e1194251888110ee19542c482d185a20d1453f810581420412168c4852f5e295200ec543090a04cc32591b91f9a21e4440885b10ee19542c486450a724a942fb963b24d23ecc3968101028e052418792610622399c6ee922305a20074a938894846b178c31d82350b9e0aa494e855f13b627a44e69347117e220caee83451341154632294a0846b178c32582350fa62eac2a889790e4e3f6c4238b2b11c22f4a2a8c48d0c7615444da89e88aa327842a88b228bc72a3c11a85cfa53a173a11ac23502de05f4a4880e101aa4ed4081808918ba0d6211ac47d078208d4319871304c65bcc4b245cf85520f022d4c6a917b508ce2c7823289830d9c23e817d29221a7c64744a5898a0062229c0a1084a114c67f85eb02fe045c62a44538bd6347a16cc04f1686089213bc42508ea08f411f818f0202081c6478089012a114c9f695a08467066c41641e7832a178c5e441138f223452012c0251699021e06580c915f500960128b748097192423c88a1076659d2012c0250096021c6c781130b52192c5148b830c4e5ccc66f830d29c21e645d98ba90bae1e4c0f387d1176e44342c181fd0c9e0b6445a8b1310ae32020f3cb832e662ecc3c9835319362b32043c04b004a192c0438baf09265274119827703cd0b4e3c9895c83cf124c9fd8bdb084a24d4b0d87c512ba1e640f34233892652749fd8bdb0c961f24249842527f60d441a5961b0f32001431c85d729a6084a043c64b175e124c9fd949d17b6021c119827786a21f22119c42527f6124cb0d87c5140e1e6451181e787fa09bc6a7408789265274325914512f2524416987c90c0659d494b808680df240c5be404b809600945d781e713cd00b6037802c83cf157c24987e3147501be3198b410d5a08ca025c025117a0094025855f078224344ef89d313d6161431c94d113660d2c2af890d13be0f044f586390c4e161432988b91012032c32489ef163635ca025c025009601bc8218bdb12fa279c91488b5104a08840f388c706862eba037c043165225f4aa28bde80970094025806f17b6410c594834713ce079e2398627245222d489587c30efa20948a68163116e20745d7897d15d2345c0f38b9280df2f6c31c806f29a625f2037c5d913cd012e0218b29004a279c10d8649008608845d7897d118e124c23a80c9104a22d46618bc119fe593c2708101064e1cdc39c84a52b0e01c43719540804b00940258b30804b012c03780250b9e189c2604025809601bc01282770c2d009602580250c2f157c4e041af823e19247348cdf088206a40d793b50e6a185cb3545cf99be06a40d7843d276a286a260c465090a10f40619462887b39a42268cdf200e51ac64e427784ee286a012c0250c4e012c4e08b7715ea461446c40258c8e1194025806f0266126c11b864b023e49a467f94e325fe563c3968025160203ac1a687cf0fee49342b185cf068a10ac55992f1095d012e0258b4c83871e640028b330f262d3a025c06f0936192c02585a90226070c3e8843d14460fe4b998a3d0f32175c3c9910d0876) (q (ReplayFast.packedGroup 6 0x12600f810f000e106c21283eb0c96012431d819d228a25e43108651116a44ac18d8ac70f9a37747e685eb0bee01e4ad38ba4833b012431d801f021e001c20d842507d6192c3128651116a22fc41288832d162b1c801848b0f9a0e6ca7d8ddd0bd604042fb836100f21cec72585f08093043c003842507d64654024949112f2030c0b68a51123e29d42c285fe82db10dc4408877061e2a32024c10f000e10948ca83eb0092530c8ca8235086e21ec41283ba809308d432888bf110610dc1cf401f86e6043c003842517b6106c8ca83070c961f343cc8ddd000a175c1f581d51f9a3aec1018f2b1dc2054402485af003e3ecc8c48f7f077a1adc13d88451092203c93f816d033a189c14f81e8873f29444ff891e83d32b1c31c8625090e5d746b4819b03d10e6e245864b0f9a0c6ca7d89671c6604e4877431b8c7616ca14fc639053e194445988bf224e220cab695dd16fd0a7e3128651117e220caee8a7683d3118c54d40078c960e7c1cd810f000e08440bf820f1f9a37747c981e9082a0a7c18d44afa3120a1c3608532873746540878007042205f4325839f1bba0e6c087893502725d7c757441583721c121cfd6c10f990e6ebc58935154a5344501431f9d6a22441d4427f86ce09fc13581768533463cad140078c96001c14c84750922588214cc31f0ba6465414c431f892a001c325836108ea5882003c5d3232a0cfc003829885bb5e243784299821e192c3e68ddd1f26290414c8207031e0b74149829f1efe0c6e2fd8fd485bb1894bae848b15810a6631d810f02fe05f43128651117e220c16e829f05323f547978f6885bb2b1c89484ae800f0cfc003426b843e21ca003c64b0f9a3e4c6ee95f7021e31342e99195060e1894003818f03720b742f784ef04d62b1c149831b05323dfc7ea8f69063a0c7c94795931d5e3f847d98b851ccd09ae3128651116a2094459912722460eea003cf931bba33541d785d306e6043c0ea864b040e3cac389845f073e0e6c7f28f690d1e008414c826b04ae13bc41b883d0bde204c43585a3000e49b420a45f7917e220c2fb8b888e270d9c8f594348bef465c5d145f1922e257a257ca9d15364f0c4fe425181962562087c10f06e6040c199825085ab001478e85af1f490946087804306e6040c32582512bee0b54194864b0be2410c65e42d5821e298c0c684ae84a3043c1b9833102050636087837302060cd4087847b06e6040c16a82510c961f2419885f7031a298c02195f70f86335448745f78c960dcc0818251021e1f24198847b05aa063453186392bee33544878a7b0bc226d20c6c37302060ccc087c9e7031a18ec50e810f175d0eee4fd8927298a29620c6c2511525043e0878373067e040a0b8c48b1391043e12885f70782157c312810f0c725eb445a88bf2256220c0b88713031a0eec894895313551c4e2fb855f04a2043c1b981030c721da44ef833d121505c64c791d11319043e2af83c1021e276c0b889af0c76353218dccd5053e0a5c14e8f931efe3da418d87128f8b03fca3447c3839a35f425747759a0e14ac14645f78c9617dc2f8904317c23f322fbc3730206192c3ba85f713b21f247e647b583ba403a3c8c6450a721ed23b6d6e111691da62af89b30abe21bc4ef474da70e566239bc4fd21a91c4e18a90248d53446487085af1e9d1a0632492688c9b00d453545fb80d246fa2ecc069050d160e12e960c895f168c3cc92330009114e7a5907f03b23c220f4c4af1e5e07a21eec46f0c4e08921bdc8c52cfd020e04185c885b70b6c9f6425186e64654081413fab6e08b2081c103027e00745a6802506f6114c1aa899507ba0942229c417091e11d4325962087bb449cae4890c877726c44ee437b820600742d18025039a26542d1864b0be2410c78f819b13910c8eab6819b224e22cca1c97ad0bf619345ae4251916618e42d190431ac9079e23a82508207007409f8b4d004a1764549874d03ce123c08186270c422d0451d41e79526079c5c9427792ae2a4209fc9e7003a2d34012813f090a29c209fc13f14ed063632589d1135218944ab88fb10ee273c328413f8c4a1d32081c163091a18e42d1874d032a17ec606818d07d61e3c81c95d1237500765ed801d04ee040c1aa8025169a0c8c09f80430c460dec4a0862306f60bc66338918827f010c5a680250646188c1bd8941169a188c012832306f6150c09f94910186010c0be848d042a109423a82cd16ce11c438882f086470d54021830f116a44ac5b2430f8c460eec2c2892282072d34187801d04ee2d5c2a1813f084a0f7408184750c961f246f7834f13220c8a1eec5430e4e188c1bd864b12763562191c32307ba319c584960f15450f762a18727141e28145cc871107fa3e2a191c48d0c76188c2c19347138a22d445c912b0fd212f42a18727064627f4385945086471c44428830b1eed0c3e00e8277169a009418783230692209a191c043104d0c3e00e82770a8604fc2128b4d004a1aa4a48810301860c8c48e830f12490c8ea538a5884ef007413b83550d022d3419180250c4a114c3228043091a18ec4be837d299e041c1ee88330e5a21749308b2888a75cfc4be4277803a1a041918b4d0e262f3c24683490e6e1094081862508a628fc1a4834f08ea192c3e486f31bde3e4c7e08fd5132209dc7bf8511052a2b4239bc34f08a6) (ReplayFast.packedGroup 6 0x2c074cd5d088a35140ba970901d251ac69f8bf50c9d002e0058bae85b3123459e42238b0a0b920cecea1000604e46e2400b9476002c3ef806f000e29543ef862716da1014534400b801625f2085c1ab0031002e5d78311063e002c59440c5800e2c02005ca3b0636002c0ce8bcf1d4e2d32005c32308ca121c31d8215026606745a687ad10f221ec6bc9169224e088c891823f018a042c0b3816b0a861d0c3f0800b115249fc2ca82d90baa4d0a16cc46506ca0b62191c4870c761a1218fcb2917be0c446a18a3a8637001c5ba431180de2a4a186c18b043a4d92178c8ff16f90b9622c865285c72b5c4bb42db9b1e28a216cc3ed05c901be16c919500de25f45948bcf294e2d320d4c01102f61b5417140b3ae1202cc0d487fb274d02ce24c8243057a05d4059860d1a4901be3c0806e85b306bc037ca3b0c4e0b6c9fd919500de0b645d742db947601bc5ed8b290c721c14a6942d996521fac5a6406f92fa217c03791951b1e00941868baf16522e4c5e7848322dd01be6c791952e66217c0378a3c859f5ccc5d9427b8f26288a037c06f19be063c5088a23145228541f687ed113e21e213bc58f22d908d66919777233603f2037d1950049001e1b98007004a043c00e8639046a01bc4fc89790c4a168c8f08651116a44ac5b28a8480df0dcc003801d0c4a175c167827b06e6001c5a6848d046a007431c810f0ca25d7445a88bf033644ac44182d902fa351413b806f0f5a2c1a16cca0d0f5a2eba167c373000e00742d186250e0a0dcc0878007169a007413d82d908360d9c11a973f12322584a26877d1b3109ee1b98007003a175c1678373021e18940038b4d091a08d400e85a30c965d740c7819b04f605f4510864b08ea37bc1aa87c8859f0dcc3128007003a0b3c2d18704859f0dcc0878425000e2d342468235003a168c32594fb2e7e5d740808919031e05f48a2884b00920b3c2f742d98c720b64191895b21062dfa16cc323160d08d61b98007004a2a4c1b98007003a175c5948373000e2d3424682350c4e00742d1810f0c9648a4bae88b5117e063c41288832e8a1eb40b18baf04f71094658423586e6001c00e86390b46009411a91e104f6534c491427b86e6001c0128a54846b189c1b98007003a168c5a6810f091a09ec1b3841b046a0b6438292292eba22d445f818f104a220cba287ad02c6258423a87da85b3219cae442358c4e168c11a973f127909ee24686270b4609ec382975d0336256a13fc5d70d5909ee31385d72e7d07a6412912705b208fa0b6c0850649001e8ca80071525012610882070ba64d52003c10f0092001c0b694772289001e003833b02db07a40b64277883613020f4c5d3021e01240be837d0e0a1b4c628800682db2ca40f482770c4a05b213bc63b0c4a194445a912b12ae2eda11ac5d7164506763ef834112f905b6231926c80932ca40b68235033a1894024863b0ca222d4895847112ae49b44bd833d175906760b68a3b033a08d61a0804912f906760f48235033a5d8a11ac1e908de043c0ea8baf090e350c2c441e9867a0cdc003419d9a86175c5ec404982da04cc003819d066e01220cec133000e0cec0f4819d02d907a60b687df0266001c19b8bae833b18ec0588a3e82db46545494049961e1f7c506400782da043c325800708fa06745d74007800e0124087870502de0df404d8bf529264d3467f80fa809305b4003804903d22584087817d228a25e4bef833f2d9e1c9c94b8031127602ac1678fc483d30124b16816d021e258423a842503d218ec32888b5123220946bf80c322564534a9c81630e0e0c7c49e82f10ac625ca0f4d195124601260f48049021e11f4325819c8093012431d86250ca222d489588b3224e043c00381e9046a05b432587cd16265e5c3be827702de09ec1028fcc84f708d40be847d2d9252d4498844b006a50549a6866f2c220d8439d832c84ef2f6cab68b82846b05f423e836708365b220f4c0490c762ca4a698a3a82870e94042827e809305b40038071232a043c3258625009211f40a194c3033b1094b6141438ca2460c087817d232a29dc4bc97df067e030c13b9749028505b68ca819d02da248c243863b0ba6119cba784a310f2449c891823f031e0404b588704833b07a40b6819d0bae2f6c087863b090e35bc23384a310f2449c891823f031e04044bc85d32d622ee20f4c49b232a0674087897904f505b66b6810f033a05f423e849b000e46540f48437110221dc6b2863917b6043c0b78437110221dc0b694cb269a33fc18841e987d629041b396c8833b001c08781e9046a0674382816f090e18ecb168467123224f4ba782f117ea25cc251887910f6449c412823f1542040406182da846b07a4233819d0c76121c3ef8cbf094621e4893823f0202175c5ed977d19fe28ba0ced195046a126c524840f033907a623381e92c5a49b414fd195124d07a66b68049a32a27ec1db8a58803f27ccabc8a52800f007c0878007083610941f591950092174c0f4817d228a25e410486070c42063c13d829f16fe5cec4b0882d133a1cecb1d429f8c76119c522427b950a29dc52a88f5124507a60f48049003e043c003842507d62ebc31d85d308ce121cb458a4510f221ec0c79127104a082411f816302024494b58977c83d3043c003842507d6465411a819d93f229dc52a8b6d1245)))) (q (q (ReplayFast.packedGroup 6 0x262c5118a1107e2064c2348a45067a28a205ac22308d6189c005801d004a039c0d18169076e2a4c08e8bda8017040c005802512fa088c0b680e717b6063405a863b104a22d432a858b15265af45e0416d809605b40be8bae8207040c111802501ce2f6c0c6863b25c62a4a111c02d14750636531804b005a189c32888b5104a53acbd5890729a626b20bec4610c4a18e45c9848312d9039e63889e6816b298c025862529d61054486400b805a189418f802501ce002c02586390ca222fc441817d175e1fe45c98335005a0c7c073804b12fa189431c8651116a20945d7818d016a56cc012418d890e1f7c8a08a3e82fb00b418f80e702db002c1988024816b16cc546402d816a00b40c641558a7248f2016c025016a0c7c01695db02a900b605a802d08060c7c5ef80f30c4a1b7c594404384321cec021402d975e19fc5ed802d02ab02d43eb8a92816b279c05a8025001622bc0aa80f31519055605a804b0c72009400588af0446188c2c28653116a44ac1e08a7b1b0e0cd454c40b58b1e088c31280b5004a0cd400540b588b2012c31c80b502aa066c3fa882c82ab2e3c0aa8b98816b11642438025001611fc10c80b5095e05f4194841b02d912be5bc84eb16dd02d624380b5009511660058025066a012c31c800b08fe00941e0899d17522edc329870b0fe222cc45a8b63224e44ac0be956d0f7e1c8c5c143c18662002a111c1a312f9010e3228e4b025a010a025c00b003a298a012c0251699010e9b786330a72259444c84e70c3e1b842cd86e2805b4fec01640258096010c012822304c7129c51d404b8086088c18f804b0086009422c8bae8447279c02180250207002c00e857c81cf189407383c11316277c48684af0445010e5498b4d008600740818263034618ec9968b7484c71234021801d0206175451d80e70aa2098c38385df0c4a30ac5b145df8c4a1c245d745d58c4a1234073801d1316154413189d30e0e30aa021ca93169a25f42ea862518d65cfc41788251476535459480430e0917564be85d50b1e040c4f387d716e917565a688a5179d16ce82889fa8b4b087c09845959a7a3512077c0ef0765163e079800a8b13056c0c443c18782010c005457d8cfe298a2afd16500091546a3e80e6898302ec8eb44af8c7227aa0d4d4db0b4a06cc0d4427b84f628f221dd6a52c6d1056a628b2884a301740e541e184a20782117d26f284a08ba16bd4df252909fe4e5827f16bd0b463c98b82859f4e9c122427f82d2289a13bcd23102d093e5818ab9049e2d520d5c1ab279d08fe0d1867f031b06345ba41a3803a279a0a9c75d0e5d039e00e8152816b118411f404f967a12245c1401d80160ccc00583490982039c16b813305a2013c5a680b5003a2d8c31d877316f102d616c80e703aa09fa027c2d105b210545d780e708d60dcc31d82770142189c00581d5080a0b3c5229367134a02d41a2818f009e174c8b4816302d6059c106842d075e068c3ec8814882b0b4416c80e7175e11ac313823e85a3002c5498c5901c610f213fc62704fd0b3e31d8487082907a60f4887a84ef2f04005833304ee0d2400542778982039c09985df04ee0b3c59e8bb705a229ea167c62708ca0b3c93684ae859f1e7c21c42778c961f440058277087619fc167443b8bbe3f340058277080a10ec7c944c1869a002a257ca69095e18e400e44af94f61e7c6c24459890a10e697a9147295110562029740845b16743c340e79476002c073847f045a05d4446942901ae316a128c13304a110269d08c2e87bb11d4642402d88f200b21cdc5d3128d0b6624382d886fb046c2a842d785c2002a0c6c1d50319040e1b98102803b0dcc00e40d781ae0b5a18fc1d50abd0c6e10d880a8623087446842ed85161bda13bc333004902c64ba8fd8809301a48de400b9652001c005837d00922dd43c4835108f2001cb94806f86363442024c049001601bc003864b0f1209dc31d80b10f060c42058c0b116e509de5338625152211a42c782770e1a0bb489785e3063e1cb436b94a714fe593c542437d800e012451d94d5105623f48b18b74809301244be431b96ea093c574427797b6478431c827686231f247f241e18afa287a094cd23040d012600583550091041621c82108093002c003804928fa1e243938129085235840828b73208a0e6a094c00b009251f400381e10ba60f7439387890142083c0828b73208a1e0c2eb909517b20fcc0dc8b98820b002c18d834f05da2ba2024c00b03c210241888a3b009210a41be863b17be1cfc0828bce809328ec188840903c2174c1ee80a1025201240dc848b17250f761be81e08093189c31d8049041e058c0c797b107b9102638281e08777019425743b78c761db432841e180160d540f0439fae62081a0f0c0070c961f2418896ff0c7618940f08b7887372b9c3c1824f206d0c7e52f833714910c3e204824f0db24024a11908e83c31f944ab40c582ae074a005cbaf03c2002c6a380c483c3002c0378a5880170c3c005831f03c225f2187c00700de002c18f8a69111e220443b830e864706e489f431f8016336c005806f000e29a48e888e111fa220ca1d8a4f0672297a005c00b179d0b9637e9396847f18e42eb941a80172ebc5948311001625f431d8487225221e4893823f0202220443b8d6d08c633a4382861726f62f7c9708b4c8017) (q (ReplayFast.packedGroup 6 0x54522c5c61d0c26182cb1d80af0de6300432f858a8a8f1714a8a43e1a62a5b22053c321063a020430e821d08aa086c24880a719f60f7c1f0806303961714b1c40a786620cdc190831d067a020410e821b0a8e5a042c58431014d162e10d85e30bbe31942eb40a781020cdc19f833d063a0c84198854704360874b40861d0b1e0be402d80a7006e4634393858a8b1f32b45fc8ca70f6a321a2c5ccc52aa2566c61b8ada8a8f151c21880af0c3a184c305858b2a7a47622c5c6271959151e218867e8103007404086130c1612cc3314081867a04b4040831d066e0cc419f85470b1654ac10c8df523ca390c37987272eea0a3456d458b825a0204305858f066e0cc419f85470b22162ca23868509da0f0c337867523ca1c94bba8ada8b2319fc600975f2d6640ea2c7c21f043a006401d803917fa0cfc2a38685066e162e2c5858f0b22163465c46858c16476464682068d032ff47978c008103182c040801c8cff2ff4a118c008cf7115c04283a28cc31d946ef4655992200721dfc5ff05ca036c13783be8ca707e44204651af325d6a327c03303fe238a325cc0309a1001e0038a368c77001c5f84639800e4faa31bc0072bf9189e00396648c4b001c5374623800e3ac230bc007136d18360038b808bff001c5c845fd800e2f422fdc007151117de0038a788be3001c5b045ef800e271a2f5c00713d9178e00389a28bc3001c55a45df800e292a2ebc007157d17560038ac88b67001c56f4591800e2bb22c7c0071265162e0038ad48b0b001c2c8457d800e2d1a2afc007142515460038b3a8a87001c54b44eb800e2f9225fcff3041d12be60191728107020c39c959c85b7157c16d44a9886a3fd46198ecc89133ebc7ca8c5f1da111b67698ed709f63b42235cddd03ae3b82234c7cb28621f22230c0b7028a5baa22cc631228a088a21cc63f19be047c4b58662882b190c49f8c2087af1d0c3e543c3a396010441f431f8bce0c7a1d9c6430c622f9c9d28f3f024a110460d43b1a75a1e042f987810a7218c42b083b328120924340806b277a08c2173c3b129721104450925884ab1eec3de867a819b11946c040cb819627f40668a00819703240658a9e83c304cc0f042178ad64c82010cdc91eaa00841458f6b0d720f0c7c082171d461bec7c242179eaa37247c2800702021ae40108cab09fa442c8ff8c49258e225444b8133027612248d788711caa00f405b82171f161a2c12a825705c20b3417383650f3a20342a187470b210f0e27b8691004212fc35c8c6e878318c4a9f43b78bda519a1c0c01d16ea101451d916311fa220c473838115250e6e3688d52870350bc202846111e62d320f4c4870c5a11944738a4503d221e20b3c06f17b6536c0b394d886ff1e0c533431f8c7e51c2187c30f063d0d767ec87a722110ca63998cf0863f12a4844908f0f564452187c77d114e422488287b121210b6e7e48fd10f4e00120dbccf9073606dc60f8509216906de28a8e5081db088c198822300de2f6c00e85e90c7e18c49658661036e1f1c274944501da4ad447284b32e1d03b60378bdb003a17a496581b7044618c4079863f0cc21f1c076944f154e51142748001099a20a410c848f083e0bfc17d83d705b60bbe3c18b7485d71e0c55942db8de61e2416d82eb0dba1b5c57342eba1be42f4279910285cb001c57742db851a2b6214fc6d71595088e111823f8c6208ce037944717b5088e00387892e3e1f347f2417d88c20b92037c00700de218c5ee406f80de2dd2073c01d0f965202059c6430f4501be03780e7003a50c40b18c91016611b43c18b9315260d941f9838119f902ce19b833f0662107c3c4878317be2ba41878b2880df01bc0738baf04460a7c2028a93115e02cc0be8483165252b45e7417d961605f45c7422380de34d45c9406f975e088c073801d0f12101431883c308420cd4594822f00dd089e3c98b92831b120c0c642238f965bfa0d1c00705d50636236849f1a5617f41bf417d8e22033417791d081cf007443180e716e905c65b7858116d104760038b7081cf2d3408e80e70f0212143078bce82db4114386870b163905aea0482bd02cf1104ac5411d952618f4073846d12fa33a45a640e7975e0474a1f80e6823b039c08780070696168c175800706e61e24b8f8479083e0d44b948b251a5a2b92087c0071769039e5a6897d003a039c5ef810f2842030c59482cd0f065aba087cbdf01e611b45e7956b0dae2a9c5e041038e1a1c2c58640e792fa00741ae846d01e62eb45d2956b0dae2a9c5ce40db800e2d4205ac4852a6e5722025c007130500b631e8ce8804b1dc42d0401d800e2f72005c4410579001e01291950016009400383350446002c003810f004a0cc4325801d009618e43e78cd519ae0ca40168927153229ec2f08860805b002c003810f004a0cc4325801d0f9e335466b832904461894025802d0bc21f7c4ae93fd2ad900b6005810f0096007400380250662259c5db82331705002e5ba802d01b6002a016c00b0bae012a005c0e7001600940168627020653ac41288b50ca218dc6418a92805b039c005802d13f60b6c01680b51446120c21c41038016039c00e8025132a08fc98389ea81cf02d4005863b003a04cc012830701ce189c23583b70ca205a40b58167116a05c441294fb2eba00ac11340e7804a0ccc31d801d005a) (ReplayFast.packedGroup 6 0x1425ec90115d50a0e0a493850ce20692075c349068a0d34026845b01b60334199960301d6279c2098283086617cc3ba83bf85f60bf466442838bce1bcc219828d05f60bf414140eb868a116c075829f0692013421983332c060a34075845b06920d1402680db019a0cccb01843302960a7c1df85271a3a08a21dfc28d1a3a46c4114429f8a564fd2075c349068a013421983332c06341c1a2845b01b60cccb018349009a10cc07580cd05f60bf4114410fa0ca41e42a58e8681d7043c9c38dde81b703ac06d83450666580c02683490c2e178c2f7826f2cad036e06d829f01d70d241a6866c81c74c84bb040db868a0cccb0180eb08b601341a480e301b5043e29293f481b712f41fd83450666580c07980d7009a0d341a480db17e6157a06dc5f7021e0fec232849d10f2216c432854301b613ac0c9826f07a20efc3a38f70897b0d14199960301d6116c02683490bfe038ebec91a129e210cc17e8d07051a149c9fa40cd9716033425e8345066626441a4804d13ce038c2a88bf30af9154622d80d7019a12f41a2833313220d24026834d0bce10cc3798a8513ce038c0c98f17286658a225ec34515b503361a28349009a279c07180d7039a12f42fd94550aa22e3450f80cd14d917ee2fd8c070bf9154602680d7068a0d244f3860d039a1542306cba703262a1a2a8c9e701c624e225ec04d13ce035c1a2833306922b1459b8b7d14ea064c13796031e29038e071840d07f62df2071cac507ee2af206bc45b01ae12f40718bce897b154430640e3823e1924075926925fe0534030852127b1035e25e804d13ce39a4240885f068a337c06b834d069210cc30694550822189406180e329ce1e64461827b0f96427a312c349069a0d1442f804d13ce12f4208843319be047c22d814d26f21f2c5ff460d809a0d241a2885f09b710cc1a686372be512f642f8cdf01ae0d2425e80e329ce1e6439244bd89b61544199885f068a047c1a683490f9e12f40a64551869a0d243e5843889b7013408f8cdf10be116c1a6834506660d24a2f814d253614842ba92b50e49116e22d801c897b55f42a885d52c9a183214fc34505c909e61d58367086508e637981b683b734240ed81d703ca3c7a0edcdd103b636da112cc27246901361a4834d009a01fe1db801c80fb11ec1828cd907550136026834d17bd013600e804d0692515411c807d144e48e45d286d700fd01f613c804d23b2188411c94550ca20d341a2848700fa1194251887910f6449c412822480fb121c3109239053e1bcc0db807d008a285a14fc4670afe1c2ca46946111f20fac3f482110ea2472c36881b684f3013491c823928aa10541a2834904f20a7c4f889f70db6119c2bf870b2ad10a7e1a48345009a1054a2a82392472476413c86210ca20d34199829f11ae1bcc0db807d008a299222dc66507170d341a487ca853f1b3c03f4279948627d453a86db00fd08e6a2a804d0ca20ccc1a4841524724764310823914e6296c53e848509b508e613c8b35144a2e6c25e848d0e1623c46298c43224e08e213cc48708ce128c43c887b224e20945168225890e2a8411282398186058c11c814c809b0d341a487cb009901fe2bf870b0d01013600e85ed069209e45d182790666194400e85ed2fb20d341a286f328aa07540998381008a013480d807e84f3194400e85ed2fb20d341a286f328aa0a7c1c0804504f10a7e00e85ed06920d141a6865107161bcca2a80450f121c2414f9116871717b4379827880ff1bcc7ea838b15a1013622d8fd51f663e8c6ee804d004601fca3987ee8bef18942a8848d0bed1cbe88d91130e9643f2369c6d3245d1c9616880048e4708a45d44651803a05240a59429069a0d243e58665040a08040fd871317421c8c23d86508e471e243848fe48e27181c9dc4709870226e2382c60720251bf69ec93928df7258ca234047808e5212328c0950112173cad086508def19bc5f546e38f9633aa074ca3f09d61b7c4f3945516f203a4243816d22951b7e43189e68db316740c446d58c7a1cd220ac41500391b4e044809503f608040a5814923491ade01e93d2882b5ccc6c7874308290b461688bb2897b2e6c25e8a24879b32dc3218631079a05ec3448be6887310e433244c1af0e13041d346ada85e2d3229bc5e90a6d1a2e24395b12ae9050e1b3814328d11a1610e92c52e4a356a18ac315008d048e10d83172c46048a340d12d2a710c4e68394f724e5012618980491a0d164e29c8641263a164c2bb42758c5e09d4a78467fad4a4f6498e4627ab162214033838284b319e42bc82588c3319bcb544613866e2d322d2c21b0b49177e317947881932b5c0648a328b231c34802458f8e1a282a2c5c70b0e1a294a0b9c1731515151e507871114610f8663a81d71929029e6348bf903ae321a040ccfb025a020419e831d066e0cc419f80a70922151c1f0821d08aa086c0e592510f310f8622384552376162c2c7800d07c21154223858f001a3004bc486ed0de6138caa9458facfe1a022c5c21b043a5a042c584470432115479a458b8432086c52789a7154a24d45038c2d1581151e053833f066e0c8418e833d0102187410e84470c26115430c821f043612442a391bb2d02174403380192c765b4427380af235a3004057858e8a8f0cfc19b8321063a0cf404084550a8e49442c585bd0642))) (q (ReplayFast.packedGroup 6 0x1d1c3a4911081d73dcc00e83830106191c8ca94e31cd24ec415e8c47024a0bc40758303246a49dc20484b306864fd40578991035a58a456c4303a46a00741c18e692762191c15e812505e203ac10d845d060612cc18dd27700390c0e00e83831cd24ec432382bd024a0bc40de84b50f8e46541ad8613003a311c041838313ce0c6c181838512ee0dc403b82b3058e373a1c2c72701f608a2181c72701f60c0c11489691456551458a4303930a2f5ca538b1885e318c42b3959481d700749d88647057a06f40808c472c8639a4a71821b08ba020c1c189e70b4603ac91a923724ee17043e5874306360bc48f68f85000a3e347c18f810d5e135c44a8897235e21c42c2854b0a9239547c580fb08c20c0c3af82e11eaa49cc62b431b89965e4c339831a85e31f2c178803505110bc63e582892c6e4dfc1c2807113ce2a040f082f0870b1f2c3b28b1e85131d940d6419180423e0a075c21b08ba00749d881bd0036311c3239643057a538c8ca83830106086c2d18489097e48d4219842f23b20a2c12e8373070a0e1c2e0800501ca0a248e182b10cde132c0d6819081cb0a2c26380eb1f5a3de47ee8f630d6a0392075c28b0d5e03ac7d78f590ed61a3c651883711821be43d08fab0ebe3ea2075c28b01d63d943d082c51ebd03ae357857d1ef6016426f8895235e095c33e84cb01d515f6357876b0d1e328c41b91e72f82137c37c87a100b23ddc3af8f74898f3b6c7688edd1d963b24357805909be1a3c6458894897f1f2c244c01d07e748d493b43b98b0201dc5bd8eef1b5a13c401b8eec86eb1e240c3890724123bd2138c57f12ed06460c882711eae3d647b286b509ae479c7648887284d09c624482570d6a09c441b43718b0216345eb43658516210a178c13d100a209420883ff05e1078620883ff03c2255218dc1c506e10b96731922524e108b638d87450e2906ce03a82e48107020c0d4c5e90039020e0d9801d287a06a4041969f0df506a600e93fb28cd020e1f9837506ca007418d95d9036650f4a6d94d9089a11040d4822d2e664fec32386fb0106300c27387970cf20ee21f9c37506ca536422594db03660824a5285ee877347643109239287a058c7f783b9041e0fcc59f84670afa28b21f9c2c5036d0ee623081ff07e60ee437a43f38cca1d0c9bf872907e612fc263944320ce402431c9094898f165c3c184c68b2f419c2829086898f131c4a1894d0d4a24da263c58116d512fe47b840507f2252c2c08b5887e70b1c83d4375803a06cc9fd8597098e35da1b2c01d0352536ca1e973303664fec32386fb28ce020c601918f06ca3fbc21684be86cb5364220844b287a06cc9fd82091e76390c1d5842c863757640d9801d287a536c09589d7024a536422581a9247208b4b9993fb06360824a52846124b22fd404c8b7f173a56041b28ac704de2ce21b2ce791cfa141473d431b83660074a1e94db27f6058c7f7831b041e0fac5bf8b5f06ca476431089b928a50c6e00e94db1fde5364228943d03664fec0ff80330636258c1ba89b916fe3e3c1f98b5e8bdf026492c422d8366205ca6d812524b208b4a71864b18fd08368e584cd006e08322f1c4650afb34646cb44db883231da22dd08d20ee153474243bf8dda305c379434d9e9e38e40eb8f1086930d1427d8e2e868b09a4199851109f2386a199c5150a261cda134cd012ef2145c28090ca81b7181478940cd886a033206bc41112fd0336597944080fb3d4c268404d87ea0fbc4de40498a4a1bca011c04d13ce008c03e8349068a013421a80cd01ae116c1a68333009205245e683bf249a15d2024c04900fa0074a2a8349009a0d142548187165e008c337843506665104adf9628809301f400e9455069201341a284a9030e2cbc011866f086a116c1a683330de614ac34c94412b7e341a011c07d06920d140268435003a515406680d708b60d3419980230de614ac37695210bce1af44f383e509524a2c024402380fa0d241a2804d003a515406680d708b60ccc09980db09b609a4298802284d30d241a2804d00fa00744f3833308b6035c066945501b6406c5978435030e12a4a208ddf0b7e4a2c13444a9830e12a226dc34906660d141a6804d08b6035c066801d28aa01f406d866d086a279c2658b2f0bce061c269928b2881036e21a814b02922f341df931d01b600dc29384ce877f14849c7806107ca02b42df928a81b7279c597843502663e047b58f8307b2395406d8f848047061c0d683091d9e3b5c6d58ed1004651b435591ff112a0a748c58ec9182237c41df43019e460c046ea438b89d213942f940a7a9de029a180c1d71db10bde79081d71dad01f61c5807c832303ac7b2868d1ead03ae348868f1f3d01f626d80cd06ce11ec00e834d06660b8493b97d92492182c2be830105ee0bf41e38cd900fa495c61c845d24ba03ac00283cb034a3e8c7b48f2b1efe3f94327868d032237722bec01d2fb20d341a283330afa2f5c7ed8fc10e8e1d2cb96457d803a5f6493b845b1fb63f042a4854d1f46399c0228519028e4e1226dc4db069a0d243e58f9289b701341a2834909b6279c2afc411158d136e026841313cd03ae9c383ab0d3a33ca06dc54b0c4503360668345009a0d2426d40cd81b6033402689e708b60d341a2834901d610cc2a885e7159a10447c28ad10afe2bc22a8c7990a87) (q (ReplayFast.packedGroup 6 0x12fc86744a58c8212922cbd75b279e10b2221c57b0ada2932120c01d08b207fc318823108864e9410280d501b609020b0c1ff040a07e400e859703fe08140fc801d02c2190c15e8499089a110401a803106b20d5c9bf866482c3190c15e844b2812025434480db02c1165e32182bd08964764b9b96548b1b06f45e1450d8a1a2f022c5c6db1781143e2878bc08a17142c5e0407980f22f022c0c581178116162f28bc08aff16345e045098a122f02283c507178101ce0398bc08a27144c5e0457d8bb62f02281c503178114062808bc089ff13fc5e044fd89fa2f0227dc4fb178113e627c8bc089ef13dc5e044f589ea2f02279c4f3178113c62788bc08a2f145c5e045158a2a2f02288c511178115ee36e8bc08adb1b5c5e040c995ae0322089c417022514ce2f486fa8653174c194402f89f600ba282c525238d08b6322822c89df141c2d341c588ea071209fc47d027d137e0ea8b2e8287106c0a143cd82ea0f3202bc145176101460288056853f0b1c14f44398872007226cc13308b1013ebce804e8807112433d43f78d5a0072017c291005d091e2d2824687eb103420183f7155d01361fa804d1335135e31893a50066450a263c69719ed12fe2828bc086bf11cc6a4915286b30d64011835e895f57ec1d183252e72074a250c727211e443c71b905705260392240c1e10722179c265446d80c652ca1a4d2870dd501de03b8bc0819f1c9c0678e6102e7162c0b9407d8cce01f2064c0c91641021e043834883970174b0a93b3039510be10881d113cd0d1610483448813004400a80ac877f0efc0db44078d9a1b041c841b7836e14d45e04025a4ce085c012423984722f021fec57f17810b6616c972a87f7153484243d989c6594c35d8390879f00340088dbf03950ee634e91f882d305a457e42d385a626020a8cded0425035e06b8413081e0ff44e140d781ae3fc2015c151004e00aa03dc07b1781078629981e117810ece343959307210e4e0878e7f0a923a021c8c531035b06b45e041af835e3102135c26b2df10e3e25188790c5a15b443d8825224e302c36a868a84b7106412d438784ea4df433f9508870b0d7c308836085cf000417343718bd2519a173d3ad0c8218c410c83710a720b9c1d843718a7216dc1d843499226343450b4087810e556a067c01f019e24821a2c1db13cd0cce1fd8b54823b047420684070be104762ea84030bc1001e2f580070239048e09183171bc6517a184d3392f350c0e25996fc85e3515422c42e3a3820b8c36686cb0d8e4c12171d36923860c0c29982f1079e0b8c3004303879e07e41588acf14ba0734b6e942f00390bc68e183cf09de078415883a085c72f1c3c98b8882270d9c2478112856711d452b42978f8e4802144c78316f1046632381192bfd060e0ea822102d2060a138c40b16f109a624b8de3057a06ec476425d8efe48ca120c0890ca50786134834506660d2470c41bd8ce652ba092d4df265103ae317853918f90396072870d0e162a7a072cbd70e222a8a064c2e101920b8a02bc6b326bd00862ba802100360034072849709261264240844d0882112c041801d0706279c323811f0482311c07592350ae208c430a85d11a16300c265812523da078414581bd1d9a3b0c7688ecf1d9610bc02b837304ba20dc764869104ad06f60de830883c302bc2199440837b0974b4f83aa824b48d4118811f13ce04941c189e7246a08c40de969f1806132c0f08581049606b4236864d16f5092e91a876524ed078603b82b31b9e0b1c5e141bd895e0dc41594125870648d493b8125095e261413882b2824b2a044b9896112324cbc3159205127a253c061825f26fd03ae00e80e5004200e402080330482003424984990c8e168c2b886150ba2342c0de402181ca112c092802101d5049600e86470af61504334402181ca125c24984990882020c00e838313ce191c08f81250256090492c8c470b3a02a42e891cb1a16078435183b30c62565421781c7070a25c47c18dc900ea0bec0108ad083c3191c072824124b216742e8801d025612646858c470706472c041811f0152124c2d1922d037b36e41f987cb05121d943a181bd1ede3e947d68fa91b9a3e5472c86b32ed906f63a184d9112e226c43888cd037a3eec7cb8f711b9e3edc358829727b506f63a188bb0b09039607281bd01ca191c125857a81d70494458925881cb03ac041801d0706191c2d1919529c639a415e8c47246a49dc91b85c105e21f1c072847d10021e2421781c71f0a3e3c7c18f8109e2510a072c01b060611ec0f080e501f6396c1bbcd0d179d07864bb891b12c22514753893c81cb11ec1b985d3031e117c4f3800503c23aec1c98391071e4d6c07241e181f65e4c0f08ba323da5e742508e5510fa04ecb2341e181f60ddc0f08e5909e2395a1bbc76507b10c0e4f38187085e071c1bb837507723e12178c4b10f9507d65bc81691471071621183a281d74fe40e280eb010600741c189e70c8e15d491a9121023e0494097957b05e2311c18d8303070e02bc0fa8409097e06b48e59339008a0d94619846c897f0bcc1b28ad88813020c2598432870f03ac32391210aea48d418d812f2af60d1c1a187ca86070e0c2ba811f025e55ec4f3876527ea0bcc97c82c7058a0d0c0c88a81060647b21c2cf8529823e02181c37100ee373a029c72f00a6) (ReplayFast.packedGroup 6 0x424346865b0d5a46d48e593a11cea346c2c28ba51f6a153472e46ad9f2e25842c08ba48d1b079c34646ab8b0a3f32346c68d003912de19097808213007431784172f2604220f3c01d096e2ebc084c10903cd1a8e20b847506ce5e2406986f322e61a4615791fa8213105c23a83670cb61f1c19f86f302120aec1d243d38d22007410a862f02de279c33286a30d56076e26591cb1cea5e4c35081db07a60b6a355c691003a0854352c665067e1a8e3b287ca8d23007432d86911f821a6c28381491faa4b7429d469b9f8214246ee4691803a196c346c62f0be1180e9c384cb23961a84bb545f19f463f048e38e751faa14546ee45cb9f463f042788fb284833e8c7ea85071f8108361148bce82df007431785e9083605bc0dc820d0482083c04f85cf0cca045c9c993a3067d090600e85e90372181430185cb0c5e106c2e48689041e477c0308241293d0cfe2f8833e848306e420d85e923be05fc0b1820f0d1a083416394010572318cb56877d231e1a6c34883470f960902348c0fb2b9a08a4519468d88360d9c23a8d150ede083c0bf94008d17345499f91fa8ce319c43458f9b09e23ea2345c50709f63e52344c63100391a1e93d83d318451a0603c8dd28cff106c1b38207191e027c2208cd08cf701dc0f7418d8f060632338cfa51f2e13d47db466d8c82086c8ca811f0cda4f922c9c6410c5e49a42c9851928f11936057864c8cdb4bfc075923925664842334c1892fbd090e19a824311d24e72329c43509be3e12328c5e703a10fc62f385a687df4d3407583830b3e1cf2199cf831f0a13f46e4404d809a0ccc55c83f115610cce1f783328c9f1604571450b8a16372a326c6f30359192e030931c8c9337342798dca8c8b3a3474b850b1d2918e6ba6830e8c47001467887ab0f523f0a11fc133047d01be0378bda8c2342c486884f71c55165e7db850f1f2d12366e98dcd09f6373a238ce1f09e238a205bc0b72319050e23d814288df15ec6e943f38c820d8c9ec940c86c71904934940b241d0d7e9c7834a86ab17a48bd430b8f262e62028c6f900a21acc18588dc869f02940b0434ba59a0f9219fcf9b0b2e3f0a166d5bb0cee0b72126c01d0e8608541db8414842b093410a8bce849b1844126870d08e20fcc166801d291a23e442c947b08de030ca108a3a849b008c5944215869e008c1a58aa50696008ca3e801d0c5e18446c783f306aa0d3c19e82cd149e281c10a848d1aa2222c1af824d01860d8c19f97d924724df496f91a12a120e0c25884b30ba618640a493890a325e841d182070ada2adc3dc89a6869700741a597d8853306f414c434b803a18bc2598355069e0cf4011834b067e051c0a585392a124c74311924b19a50d2e1a5801c8c6f3e346eb81dd1e49189671b90f309fa437a308c35517bd15bebec801c8a9f1b142b784ed0a935ddc0a6453b834a49da1f9c33d16990d2e1aa834f24720e0c9e2801d069e0cf4011950902920e0c29c901b0c46377a19fd6f326f9077e6e48f8703be3c5a069c3550a76012c069943f06960cfc30840d381a60d5429d804b0c8250fc3e3834b067e1e2c8d5853906a21d5c1c18d330a3246821a8c62f04ea51e428c931c81a70d5429d804b0f8e5f641aa853b009650fc3e3834b06a203ec06987610c4a0fcc31c897313ce01ec05785490a9e382c2a68e108a9f152c2a78e268a93279c03d80af0c6e368c2a48d9e8c73471c06943f38eb60d5429d804b0f8e49dc33283f3034a17a41534637815e279c03d8da68c4b03ec49489111d3a24b2069c0d306a214ec1aa892e81a70d5429d804b0f8e18943b3834b2a0218dc1a880af067e49dc33283f3034a406cbd097cf2f02523c069463786aa14ec02587c7069649dc33283f3034a54042f494b08c4b0d5429d897706960d5429d8625128118ae712854d1b4918963ab83550a76012c3e3857b0e224442311ceb5120a1c5c8c6419d833a3d6a30bd679102114ee00e8d410c2d0c4629d83108c2f00741a58bcf0c2e34343e3834b06aa5b5a30bd43f003918464bb894112362d4c4a4460d89c226ea2ffc7cb10a911be23794968bfb1b14ba845fba03650b4abe83908bef19e4abd45ef8af63e2211ac20704220e4411a9211191a499c0a645b19a0e50b4939446388c6360221fc63d032a449c45594f30b62040421f4161840a00740b084b30cc917962b6898483f3058400e8205295505860b081f91525033e07d80ce8b6f17947d48fc309e63e6a0fcc1f90b6e1bcc00e8205247239d42f782408be317c4283850b1f6917c67cc85111f2d17be0fc87ca8b2f12fc7db42419f9a3e8c2858fd483f32ebc00e81f9040a07fc12091d90c0a19942cb897d0b9e045c2ed45e58bca13fc2858f948bcb3e9c27a8f98848316dc120801d040a179431f94710266121c11b83eb23b218842f5963102660cd451d80c926cd17ae2ed86648bcb007410283eb17b618f43328d0f0202176e3ae93928b6f090400e81f9040a07fc1f581d5014216dc5ed863d0bb6036c2cb8bf5175e17ac76284872d1621e443d9127104a55cc08085ef0bca28522f7c70519ea0f446bf8707018634c41ce8b488bd7121c31e891b22d607a22f2c73b2725176e10285d1a8ce00722dbc01d03f208142acc55923b1169e5cf91d88b4b16942d390af09e643aa2d3c4f909e242e22d2d0d9214a))))) (q (q (q (ReplayFast.packedGroup 6 0x43e2138c14d0a9e5e32133c153003a196c4f385ed02f61bcc01186df045e377c574424b803a17b410a82072f420484362858e82f7011c4f3801d009e054c2f6812900461d0c1a0824b0bf60e44126875d0ec6196c000879902f609fc10397a125223234337974d242208d413394b524ce09c213fc9e7009e00740a985ed0e86092c02381290722093432d800102f61e643b1875d0cb20d042fd802304de05342bb854101fa1b7c117878904e3377c17584bd223a3f6482d80511d8109be03381170ad605dc00c8175061905ee3cc8047042a00440068d232ec213b4103974d007205ec0bf814d07021c2493382d11b2504a626691cb0251093600e8023290249dc2a78767034a5404a58424b803a279c0a985ed009e1d943ad81b1054e14ea0d8c01d0eb6092a0d7c1af214a13f470941af8a1211c20a9c04f003a279c023820f085e055c0e9806b0232199408fc76503c1046600e810f842a519a045c2150115013e4f38215009e022e1b8801c809f00742f486650eba1d94027842f036e311c8e5404f803a17a4382863f261d011e10a801d008e538c1268353009e279c29b94db085a05241aa404f842a06bc1268473008e04648ca94e306a60a04027815303aa10cc06b808b093a3dac7c2887b104a44ac08796091875043e5a28b8b04de2b6a045c153042a2ea410a824d06a6007402394e303aa035c219864302a606bc1108023011609c408f81b1021e1d8c5ff41b19d6a06c2138c27f030e26e477a41b18e9a0ea4b568cce811708541268353003a011ca7181d501ae10cc0a980230f124aac045811f021e5e4ca0b8650823f09341a9801d008e538c10a8433035e08843218023028e5024124913308965b64b69408b849a054c0238023255608541a994e301ae10cc0a58115021d011e42f8215175e011c0458215232a013c01181af003a0d4c0a9811f0bda0e4c90041838f32001469484bc823f1e6406b8005179e4cbc109408b83620c2c300404790be337c14989e70362011c0d7945f023e022c5bc82710305047e08f8215008e46541ac82c3200d022e08f8215008e46541ac9007003a190c0a482b90116337412484ae852710f408fc215008e00040a981af044206c400e86430436008c0a397772812092489994670896125c63983f103fa025449f84c0812b08841c08bac808f06bc110815300460254bbb814b059a0074321811f226611441249409043646541a9844d008e125c10a829325765d4437e866f1d7639cc6ef8ac68527054c04a801d274206bc11080232eee052c08f82150c8644cc24b82cd05a211441249409043646541a9844d008e1e641d983910c221d943328ebb18e60f3c25787890e122b1c1498e3e812b0074321811f226611341a98439029a1b4c04a860701820b3a166c01d0c86047c899849708960924a048353035e088401182cd07424c5cb648380859b06bc11081530046007408f814d2eee0b343219133092e112c124940906a608549d081b71d7631cc1fb42cd803a190c08f9133092e112c124940906a606bc11082150eca199475d8c73059a0e022c8c64307220784bc986032bbd10e6a04814d0812072a0a9c15306a610e400e430b86162f8a0a9c01d0c86215410a919502a60d6221cc2150dc50fee2bd969b081e23aa1fbc5f507010fc6abf945f01f90a4e14984fd20990f3e83e8e0709fa41c20d7c24d003a06bc51d43938eba394a126c1b117bd071e2818dce821f043c1fd8392836309343a1801d1cd2114433689e710be0fdc0e38485042a519c2e9859108721cb435683cf08224bac43f887d0fd21f9c2b6874f0f6e0ff40d843cf803a337c1268439079e1d0c8ca8591249a4acc321821528ce39a4228866d023e0d6410d80a307e2484426986310dfe0f643a046ad887246543a1885f0b224ad40118213000910e63a184388b23007410a8743023e163e3e5853a838f1d0c0e384398872105610a87ca838f163c1f884150e86007473484510cda1104225885f023e337c10a919506b216440a682c3057233741d182d10f32071c7c843f18e86007473484510cda217c08f8cdf042a46541ac80a307e20534126859180460f3cabf80fc8b1f00742a283d7842a0f5a2a3c54714221c3c2c74103842a008c0818591162107962cb8dce82d310d43798e02800f2dec0ea9525000e01dc03d89071866008c0f2816906a657b40fa41e580f630cc0ea8077120e0ff41a981f4800f0794265866f099a003473a8b7b03aa001c346858107fa241c0fa87c706a60d046198435050a2b0a0b4c16914211a3673a8dce83cb39d45bd81d503ca241c03b85811c5907960ea818716f6549473a84cb0cde1a340f281f501a6471c3b384cd001a0d4c1a08c3326c610d456141e587fa38b40f281d70a063d2c87797a121a51a9687490cd2f423d22346ce75274254948e38b7b03aa18ac03b807b120e30cc1a981f507fa3eda315c62b1c6917c6883851521dd07960f2850d0a2e144c77c91c71e09079e0f390bb21de142471941e783ce42cc2898e1483cf12fc2868e2c83b70074317816f07a6076c32d81e70be239d42e545f1815e10642de85bf00c24c640549039006a110419241e78d3617c20edc01d0c5e05bc4f381e7238e076a285cdd30a16374224dc4412375079e00e810909361a92084c3d3003a18bc0b789e703ce) (ReplayFast.packedGroup 6 0xe449c38051851e2b3200ac01d0bda0304318801527ea49da00ac01d01821e243188023045e08642f685e90b864b34044821501d2080c9d28231028e110422284491a5e1b24276864129020054a44861f0ad20cb41ac87430ec6014408bcd2905d50146147805081d3007406087890c62008c11785ed0bd2170c9668089040e0f946ef81750d92555c175948909da1904a408f3f00ce00041158569022e1d0c3b1805180a238dc879850921790146074811b218a412c0288ebe8237141c2878e2881d303a4861411785d61e2425080e50e4e05ea060c01d0bda17a49668089042a008c1c081f9023613b433794df04ca02565638709051d022600e85e90bda058404481fb1cea0254060867125320d2a060d4f70b1a0f9204ac14b012a0db4a4985ce812b00742f685e9029207ec0b080951d66494204fc013001e00744f3802306ce106c04f80a1011203042f481fb040239d433f8341012a042e3798670818302240a58149003a008c06d87050182173c0bb81aa8183106c1b380c1073a113422296c903e659ba04fc9e7001e106c00e86df0026027c107842f031e06d4085936b022e228c9c94117803a19940bf81630046078465a8765047a0a0c57981168217106c00e820f036a10bc0bb8705094a106c107842f02fe06e40858117270e134ca0b96ad037a46ea08bc01d0cca14d43b2807e813f279c007841b06ce007436f8013004617b42f49793013e0d0408b81ad072207e427686c9047106b62f6841b06ce06b435e823989361bda0d6c41b06ce0b7437884412d6607dc1ef411780464b342038391050a4be42a4409faf260d9c10a86f306b206b404ac495259a52549284013801e00744f3821506a6027c21080130dbe02542f69793022e1f2c1864117803a17b404f81e908424b3408d913102174b3400e802303f213b432082710d92045c08583e483f3019c2a4411b8046007495d8641023507a62f48322833707dc34f93a482f71e2407490c3218242b43a4828881d3141c2878e268027007400982cf0701025600e8353021d004e10a8bae801f03a44f38013001e00742f48023012a05ec0cd871114222c8c023802315261c74583419b93ce007400785e9002603a404a817b008e0e041b983eb17962a4c31e81e9145d05ee10a8023161e1c445d24095803a17a40fe85ed042a06340fc8a29042a07e40cd8353058a109c0bd856d0129066e10a8235174a2b1c10a8023161e0854011857b16fe066c4268b3906821c9c3798f4c846b08545d541f987d6121c1e884870c5228ba0c6c047152503a64f38013001e081400e85ed008e085436f842d0f120b14676818d01d20dfc87c910f0a2a38ea074c18d001e279c00e85ed0026085436f842d06a6081440082c504fe33b41108fcf0ada03a20c6c00f13ce00742f685e90026080c10a86df085a0d4c102880104fe18c4118845f04420fac0238023059a05cc26e80e90906127c43c886519fa211a007c01d2916279c00781f9031901b6155806c83f300743828d77042a0edc3ae963a831b007400989e7042a519c00e866506a607e43b281b70996300c35082da818b1c4454e406d8c7e46240368ca0801f004c4f380c5001e027c162817d836e170c0f0400f842a011c00e81610cca003c2668129836e1d9411c40c5802600744f38215014219940628129036e1d941db4129825202840118eb50d2e07848c4818280ff085403f4129842a011c00e80a10cca003c6938c1725a606da007c00f001a348c10481770859031600989e7008e15740628277009d03164f38013084e0e04162855d06a60854350869d2b0a1c240bd810306b9013e693801c802700744f380470046013c04f8293018a17b432b820f02ae348c0e9801300c6522c4c440c58526279c027809f003a0cbc06282350dbe0d4c04f801d018a011c11a826f02c604a413f817d00460a0416684dd06aa3e141fe818d16410a0613f80230e4e0dc4140907884ff1e240118727042a040c4dc827e82fb2e64144817d16f10dc61fc840516b50d5616683ed09b909be2349480818b011c107842f00d6031211ac09f06a600740118727046a190408d854f2576014c5ef4235808e007404f812900024b3401186590cb6046c95d84ed059619dc11a803f04de09c208dc00d023609c2197c04713ce0a4c027809f02520cbc186cddd1f4613dc7d942cf86a618c410a92fc859b2e64385870d16090a4e4f3801d0bd21994197804e8507472c141423d808e008c08181730a8e119c24384a310f221ec89388250bf208f2141c2831c3a38c42798e1085070a0c85b850121450a0e28684f721ad0a06702850920c9093e21791cb036d092ea45801c82a7007414191d8809f279c02781530496052400e85eb0496052400e824f04cf19049c285750eba198a127c01d029608049d281fb068255f404480a102920854011929909da19bcba6941500060ea41c0870905a2093c84d8f51076a416a125c0a10de602240118e750aa219c496684ed051a19bca0a417b8702085401187270e121e24081910e82a705ec4f3804f003a054c2f6824b0de6011c0948390849708540bd835913ce054c1259567042a05ec1ac89e7003a013c0a985ed0046099c3208121290209c2133c9e7009e054c0bd821506b200742f692cd00461964090826704e109fe8618e3b0a12)) (q (ReplayFast.packedGroup 6 0x3041a98765014210d2060c01b003a18fc31884150cc500ee28a80c08037001c00d8029008e08540118229018600ec1a98339175a119c34a80c5093900ee00d8007005601cc11480c3003a179c31f800f03aa08540118433086a0f4c1b3866327ea00041c8803b086e031643d8825225630ec8e88a10807716fc2de8029001e08540118bad0682406c1f4844f264202ec07e803900760c0469480c480e7006c003814b0451006e0158029003a179c31f800f03aa011c10a802317ae0d4c1a08433086a0f4c00d80710296198c5d2876511ae2c84233849d15b621fc2bd88531cbe0a8c7e7401b803a00a45eb800f03aa00ac10a83530866179c21a83d300364fd4a3a401b803a00a45eb800f06a6179c56d807b08dd001e014801d0bce471c73a9339099a132c006866f000e2f5c1a98341050a34a456d4007803a179c26595250056001c99c91cb06e62004337867d099a006c9d08e75238e00a40078023021e037c7ad868d00f601cc0eb8257106e46bc464812104e63a5c06390f08243174c35280c71c9a16fc74940c785d2284406381650fa9037e00e85e7001e037c28a84fb024216fc6cd854d060104866d0854d1c39037e00e85e7001e037c315410f803a179c05141099b6613ec6d740a39da63b5c28a8daa800f00742f3880109961a848e593391cea471c014800f03aa085421a835316f2001c0518ed70a2a49c2051c00723963b4a015c029003a179c00780a3238e39d48e584cd099654949d0800d0cde042422d810f1bfe340c281802a821f14546ce854d1c0904265eb835306820a141768ada814700a400e85e7004604245eb80a302963e147c08e550a0e13c47c48f8316421d841609770814700742f380a2812b043c04a85090a0e380a084c01d0bce0424051410fa0be37fc2879076814737240518f848213052c7c28f810a96395204acdfb0a2a418a015c5bf20d500a600e85e7042a1d0c01483590516014401582c505760abc163856d0322236c04a8dc9014714247c0402b814600742f3802b0ada000431f800f03aa030406f92172a16040c2ce91f72395040e1e1801c81bf3edc17b84fd0b7e3ea2051c01d0bce00ac2b6800101821654400402b803a179c10a874300520d64145856d00a23e2410a874300520d64161801d0bce15b46e940298e8600742f383390de6028c2c580291faa196c01580de81430e4427480a081bf1d0c19c86f30b1608547db83fd174900ae3a1801d0bce0ce437980a30b16003c03d80010c7e00ac0a3814b182a49a406f8e4a80570074090926923424b7c6a540298e8600742f383390de6028c2c5800f00f60c1c2e981d5004604cc2068029020610dc6e9887d0292052c2048bbb2d0a20747558e5f1ebe3b5c01581ee8207003c0ea8215055235140b488d5266d00a600780a3081a1d0c00e85e706721bcc2c5807b060e174c09984371ba621f40a4814b1cea20747558e5f1f3607c40f7802912a1028e00e85e70ada01443a183390de6085400781d507ae424c04fc433086a0f4ca3a40959f0a0b147db4053803a18fc011862f0a720df404b85e70002226406c91a126fa20fc95695bc80a3003c208840b00a2003c20880530129025e91c801c812b01fc11a405380a6003c1ff8411042a2e0a029c01d013e003c04a83eb03aa08541b380530882040c0a580a305720b1c04b82ad275e519c1d1979b01fe0f942de86708207025404f8103003a179c029844106ce0fac184800f08220424228844f0672043c92680df07221aec1a4410f803a179c029844106ce0fac184800f08220424228844f042a008c0878147042e46841c8951b0e45043e00e94bb0142008c0a695352a125e7a081c0950231014e1f5821500a62aac8dd85c10ba103a6332801c80a70ce415682af00a503067cd85090b2d014e0078411042a1f2c060800f08220854011801d2fb21c9c0298bb68183008c00e96f3249a5f6408184811c7a444487d84e10a2902863188c3e813f003c10a855e812b08541a98acd0822003a045d1272d310226209807b03dd01fe10a8baf001e10442338d810319014610a8b6280271044231400f8026003c00a8bde80270854007801d0e86004c02886590bfd014600e97d9001d005629c801d0c825f643b1875d29e2051c2bb4013803a48e4007c9e70026027c007801d002a051c0288341021d014600e8665042a01fa00ac0150496008c0288089029206dc0f0925f20361e241c082150129022600e8665042a014403fc5db06b101461a08121029a02840458152802b0074332876500fe1bca007c01d13ce17a42f6809f0026003c00a80510112170c060408993ce003c009809f002a014400e85e903360e040da80890bda03a41c8824d04fd03a600e85e90bda085416b92bb0e1203a2028c01d0bd2066c1c081fd036a02242f6821500464fd40288391259a5d44563866f04ca377a028c089042a1c2400e85ed09961a843379525270e4fd41c0821500a100564f3800f0026027c044801d0bda085400a817527ea0e449c384cd1002132ca92800d070219bc350870900a305dc1a0828500a105de10a87090702040c7eb417593ce003c009809f002a030208dc11b09e213f470a411b9c42142485340e9835e433c71484f7215d030600e8713011208543209481241e15c41c081210f121c2442783590eb6) (q (ReplayFast.packedGroup 6 0x5084a188631024204f401781470296105c259878911a60dfc720414b891e034ca51865902521f041b38298828f123c19b96f7083a09648ec865902521f041b381bd0f2a1e1433a83a50af2242209cc1071b7a5722017c01d0c62476409e81210caa2f6c4f3877f0caa007409e8799027204840e68bdb2862508401c804d028e04cc6e18ce5057214ac29385211e823cf43548f451e9600bc7a341478caa007409e8139066e04840e681332862508401c80d3009a19642558db70126148412385932d1a15ca09cc13d024219540e6813317b600744f39431284200e4026824b0f3204e432c84b30efe051c0a4cdbb1b82104c4804147a4ea59fc29092688273007409980d306b61244318813928fd05063cc8f210522150a09ec01d0c623d4a090c23f00390136026801c811b1954bc097170cd257043bc814e809b04cc318804d0466279a026c63100ee3d4c026807503aa19545ed81cd02421e64002890104ba02347938bdb1202108c1774139896649da090d43103aa508401c81390312056c0904139a86205e4026865501a62f6c09085a10ce619e4670879903aa073403a8071000a0c2c480825d066e3c7479192b30e8e18da090c04d03aa19540e6879902662f6c03a863108f20864002890104ba0d0c78e81391d3e3224075958a809b01dc03a81d5284250c401c8631026611e432a8219091e522c2f38bdb024212d432c812906ce05e43e081bd2912463c1d2808512120bec739861f009a0cdc29e41298072062448a924102b605641ef8d9107b6187c8d182ff0e0615e2090c1d5083a105c3c482eb2482293c0ca8f26823b18fca109431007218c410c861f009a1b6205fc311113102de05f80b6823318bc1738f530761043e7318fbd0a963e7a081c69d244103f6265839081a30ff403f8984811f087400c4083803a17a404180d10372123c0f480990842477c00382bf23b205bc0c5815928020f7a041c0d1003a07a404c85e90842477c0478007010611648ec946702de062c00b8701026217aa068c01d01a2076ca2340d1803a17a491c8007037203f410791df1fe6527c318845901a211e46f240fd803a17a491c81b902c208248e581290cc903be3af833e81db0bac2c5828881c34b5c10340df8de600a48b940ddadaa4c6a06cc48b2ae103560c985852e45034643180ec818f17b44f340c585be55ec9ee40c180ce0e42051d3a300523b8a050c5ed2f25027e1b3841708ea5dcc159405d8b4e5c4c6234051a59a1a2a026c21908ea123c1b384bb05fe02e4aca400b803a002c32a8007009a25e4111404d8016001c07986330caa01344508f3f0462037465d8356809b002c12480ef0c86110415e847d00162ef40ab87fc80171954026801d05e2190c3188167079a4e9411880e101aa4e9c005404d803a001c02687ff0caa10cc026847d1e7e0f040bc865503021ffc028824306ae0bec04f85b115d1014632a8384809b279c050805100ba013403a8655086a137c3c480c0809b04cc04f86430caa030c026849727620af49d68101031e174c09e8807103a028c0f7404d885637241fa804c80bb1954050813300a2279c08e80c50856031c03a8dc905f258f402e82450c8e068a063c0c50bc216cc32a85d50bae120c30740c593ce195408e80a10266014406280c703663722063c2f929ae58f2062c655086903061758f8e80a30144050c00713ce19543c4843509be2aea028c01d274a20a400380a102ae43d4321863117ce04040c78163045e027c4f3865506c201446cd8dcb06ae4eb418e85d303d6207c40481410a9615140688ada80a3194c21a84df02763952007c00f00a1028e32a84de814318c4321816a812b10d404a409f813e01744f1963d2749027e3219409057a016c220963e80ff15fc2c08bd6805301fc0148fc081131ec47d7407f8d2600a47dc86e50d261a5c03f87cb0bbe0d0c0b6407f8dca1f2201dc03b1f2d01ce324850d0a023e5202cc05907a9014602890ac80a716e49ef4051a19a13dc713403b9b9e13dc7d240298dca1b9c01d802917ae160400389848097372c27e8f94808f14246ea40298d2e1b9401d802909d500ee00386e707fa15fc4bb86e70afe012c34b80298d26177a00dd0e309e2431a007c00f09e213f4708400fa146142470e4007800e01fc5ed4007803a18fc0039471179e003c01187111651003e00e8007001e19943b1875d0eca3f147dc8fcf188e144200ac2790869003e08c8007801e006c00a8029001e075410a803b00a2001c1ac8bad08662b9c2338367092a00742f3857b001e01ec01485d3008e008c5498b27187a121c43f887d10a62074150808904da063c1f4878f07f5001e028801d000e00ec2f38215002a000431780290c7e003c0ea804700460ce420c82c505862eb434a8467093e21e442d837d0a72226406c81c923420534081810100a64c841c1872d164e49845a5405397f20f8428a8c7b03ae3262028c01500520074003803b0bce014c37985ef15cd00ee00e85e70002001c2ca8015005200742f3800f03aa08540c381f500763b3469082c3014500ee00781d5042a10d47664015802a001e00780070037104c02840078046001c00d87268057079401d8dcb0a0e374a00dc007005600742f3800f03aa08541a98763013d001e003802b003a18fc00781d5042a01cc00d86310cc6) (ReplayFast.packedGroup 6 0x1aec10342bf851e0a6c04d805d09aa06a40c480db0b9206e415ec18902d2036c296818f1806171a14dc0a500ba13540d4818901b60a6c2e442bb8852058202ec08900ba029404c81a9012e1332150c6232dc61bd208ac1a9012d02ae0d485b6811301740d480a5058e0cfa02ec1a9031202ac06d8161022a017429185c719663e9c0448f82852b1d641174115835202ac19f81a901d21d940ff40ab822a001c05581611f05045602a800701563ea43d981890352001c055805521aa080408a87af21b102ae01b80610a3a02aa123c2952a59023e0c48247011e05520bfc2a109c205fa150c17f0d7e01cc0f9c1a903571d94074417f82fe06a40c480db035603a42e3815903e61a5c8e38c510eca4c2a0f9c1890352036c2e382a1180606240d480db0b8e32cc35e817f05421e5c2e8877703e61bc4297816107520e9c23d941483e7109c1a3838882ff06a40c4817f01b617240f9807d055f14bc033407d8d2e01f2150c1a90372036c953424782b2087c8b341ff83fe01cc30a852883ff062403980df0971040e165833b232502de0d480e90356056408182c1016e0a841574103835602dc15081a9036e07fc0f9824726a606a437a405d8352017205bc1ab02b206a407482bb058202dc0d482bb057a4d4c31140b785760af40d4820b0356056408180e905820afc29685a502a61ec405b42c18ebe0f1c72280a500e50afe2e2830e857b06ac0ac8103035205841a782c9067d0aee0d481ab02b20aeca9296ef057606ac34e81592a4a06a410880e901b6062428d875f18f2171a15dc1a901d206ac0ac81b7055f1d7c34983c72bd21baa150c0412365054e15082af09f2054a157d05f09e641aa155cf991f4e13c47da42a98d9218e2151d2990c7213b2150d06d20ea13c483040b7816e42a485084fb216902de05b90c909ea439a05bc4f10a0e435200ec0b70039046608c801c8533177c00e426784ce007214bc60d00390a4e2c8801c80db01b400e40a181420072063c0c700390a462ac801c851f0a5c00e4283887e0072140c53b003909fe2f5801c84f30fcc00e427786c6007213ac617003909ce1f7801c84e30d4400e426f87920072136c31f0039099626b801c84bb0e1c00e4259920a007212bd2370039093615f801c8497483c00e40eb81d60072124c2750039091e299801c80fb01f400e42458e26007206dc0db0039090e382801c847f512c00e423da426007211cc3c1003908d6900801c816702cc00e423389b20072118d2fd003908be623801c844730c400e4217954e007210ac83f003908264df801c840f0e0c00e4203a63a0072100d471003907e67a9801c83e3232c00e41ef98da00720f4caff0039072e673801c8393492400e41b3a86200720d7d509003906b6a7e801c8357511c00e41a3a84200720ced3930039066e9d2801c83234a4c00e418f8cce00720c6d1a10039062631f801c8303196400e417b8bce00720bcc641003905de2f6801c82eb190c00e416f8f8e00720b5c663003905a632f801c82cf197400e41658cb600720acc62f0039054e25f905c829b05347d284f31f2d053627c84bf1f29052e7d285111f51052627c84ff1f6d008e0118c34828f144c8804145803a18bc41a81452639050627d85031c5504e600e864124d20c841c14129a9e2007208ec5890c3d03ce8ec801c80bb017400e40e7a8ae0072068c3350662039a05fcf871e2e16ac7c140bb803a11fca2b408d80fe03444bb40738de600a4375406780e637447d384f71f31019695d800d27a500be069804d0266195400e94212862030c09089e7005e01945ed8067032a04e430980af1b6e055c677808c80cf00bc00e812102660194a1894210072034c026865501760d0c05f80671b9d02fe2bf8a988177279c5ed857d009a195409980af0de6110c2f98e2e80cb00bc00e812101a6013409986550282019405786f3025204cc05789e7009a36dc0c980bb01e601fc6e740bb826602bc0268bfb2862508401c8631043202fc39380f91baa02ec08e82cc817f02bc3798dd317f618fc046865f1b9e16d428391f71b95023605786f3091901961a1801d005e0484a189421007204cc0328067ae025f2432580a880cb195400e8337068618fc01781210c6250c4a10813308f20864a3a80bf095612cc046923f2e2e01940338627064e028c48482ca817f0cdc1a1802f003a18c4069804d28ea12ac0008dcf0c7e18c4a18847900fe02fc44284e92639050600e863f005e50c4a10863101a62fb40a0834324f216fc0a3926900fd051e0999431297e50845f6863f0c62013460785bf08f208642dd80bb2d210506099802f003a50c4a5f94210c7e048431880d3009a11e45fd865f0c6208642df85bb0c9a155431a41298886374a017c01d0c623d4c017809fa9020072017c0d3003a0484017834328420bec125814705ea0cc407989e7286200e4318804d026611e432a8219095612cc32c8141013e04a20a0c13317b61dfc3cc9603029259fc295819d02823c5204fc7c1013e34543f98ce5080d051e0799431284200e432a856702ae072c0e6924119de0f7404f8530827b06f4ae1402f803a04844f39421018650c40268133027a2f6c0178147032a04e4309814b11a600e49208db6829711e432a87c106ce105c14c4147803a18c48ec82190caa11e4099804d003a)))) (q (q (ReplayFast.packedGroup 6 0x6c0db93870c460b6c3c48ca90836109c17184770979006e00d81a9000e01bc0bb81d5009600ec0a891c7038f0a4c184415185a6080c10382931f6e071c8cc404b800205e402582ad01c615bc65c8bf90a2a3304a8f8286809700ac95d82a7009615bc02bc0a3050d012e015817901ee36a44bb822900461d4c12285768077012c01d401b8352001c037817700020bb40b2801b02a201845308057106a00c4a81415180360bb43ae8206814f0b4c338405780c24f645308311106a06bc38f8056803706a410281770036029c0a8828987ce4fccba6976482a306a45ed81fb05a9029e12982ed02ee029a00dc25305da05dc00d80a7a71e0a7c338401b84a605dc0d48007040a07ec037830100361df4ba680050ce24a541a382b507ca054200dc1a902ee08140fd830104a60a2400d8bdb014e16bc7d74289835205dc10281fb0602094c00287a505110c065ed835f044f089c00242ed840a05dc0d482ed271e0f9c9f985cc85db05dc2b782530b950b4e2b780a3040d0546169815104f50936126806e85270c0427e85151f51038e0ac82ed0aae51941498011001a038a184cfa5038e3eda0a0c5fd02810ba670a8515217d0b967e08fd50a0e14547d18a611bb90a1e29c81790802081a0fec8d5263505160a29637031907de00382c7015d07960b180e683af0c740e541b5a49a081a084c03d0082066a06bd7c9040501ee0eb807b20d61454837407b8a0613f483b407980f607949bc80790b7e123203dc0790352035c03d89e681af01e40d480070612279a050c10903ee3bfc27e8f0480f317cc034c07903ca01a4003937903fa02846f981b5267249cc49a80d7042906d699c84cd24e6035c49a40a1800201a40da81e527564e840bc80a080f307940a0820700f1028601e855509a2540c3398f4280f317cc0fe81e502824de499c8731014201e20fbc10905d2145477e4141a6b24a442e18c8d035e48440ac883881af12dc6d44079a4e60bac3128faf0a063762034c1e526f201a42df82df063e07940fb80690b7e06a418f800703ca4de4946807909663aea03cc0412672050406b80d300f20a1a149c5532a490a1e3c492090bca189203cc789001601e493982eb18660b944cb4079821201dc03c899e8283086c02093392f260ea4a2d84c9050e035e06b833280d307941498069028214e43984287892611d4bc74141863e07940a0945f03ed050618f81e5028207de2669465025105060f2933903ee07f41d4829300d24de400685392672170c265866f2b0a0a1c6ef8140852707949bc81590b8613342658731001a517c69186730cde07f4149879b050e2b0c0a04069863e0794034945f0ac901a60f2800103fa15449bc9339180a377c03482870cee19bc90884d10c3e05d4691431f800e07949bc9339275600f49d0866b0aaa1344339866f24225e840008323063e47dc0ba9585039a07f40fb83a9028217646ef414185d612f40a0431fa6f24ce410d8455088e540c0e68d1300d207f46ef831e86474ce40d485bb08aa111ca859503075601a42188365063f0bac66541e5800e486c1c885bf26920e442df929124224b3499f8c97000203ac0f296290c9e24d2023c435008d0c2603b89348603374c27d8dcc85bf0c2416f830109fa38e2184d0f721a6140c716430189f60b7a0ebcdff1bfa13ec701404b809613c40eb42f7958a2b746058a4685133e042788f8283af14246e641478f120a246da4047821a3722007c147008e0c040074147808e051c70e8e2709f638d20a3c1470a2a13f486e4147a1e2140c8664111898e10ba023c111028e011c7134147822214247dc4111998a0bdc184811103ae04a414c803d06224fbc0a34311853214e40ac932105d904466bd8d3b0d2e04420ebcf9d03ae170a186d1371945075e18482f709ce0c34bd091cb055a471c78681d71e990c368e38147828e43c2184c2f71c2238d4180c69709961a5c999812885ef0bdc70883011c6214447134301861216fc18691cb06020ab2186c3090b6a306466280ea8613306466282ed0b850bde28a8fb885eb16d407542ed825203ac01e84d10ce619bc46785a0855b279c0d485c284a7149c73a420b82ee082a013c4d5015e0a2c16382ad05720b0c7748f051dd63bcc27c82ed0d723c2c951803720223c3cbe48ec70d1e0de47fe8845235e4544129802705c2391c101970085e313fc27a84fb1df23c0c95192c11e0e1ebc77842ed85da13ec2838ef685db3bfc2788efa821304246d842e98a0613ec6d84141a1c6050488a42e7a6721a641c842dfa1c2145471042dd9f8613ec7da42cf859e0b7471084f91c590b76289850121a50b3e8778e3309fa436a11dc6bf00e5042e35d807281df142c167850f0a2e3e6205bcfb3016e13d42818e14816f38e427b90be814f3c7478d84f11e31024603880910a2a0d3204ac10d0129022605389e680471d8ca9280890216008c04482c70ce1008e011808903024ddc1c886930e4102261e387270f96001c26a8343016e08ec1f38089015d02de04680732a4a0792011d52501de05bc39383c700e6008c0db80b7068602ba077c0ef0ba102de0db85b7016e01841e384ec81df54940774023aa4a008c19f42d7a516478a167c50b1f8614347cd42cd9d1e141c74c40238ebe008c03942ab8ebe03a20a6c14d05550b1635d82568583) (q (ReplayFast.packedGroup 6 0xcf4037404f809e15bc003815900da00a40bb805d00360cdc19884b3027201a412e8619255a01ac1f3839f09d901b6183802902ee006c30986f280d70564248802900ba11d4212949d06620cdcb4481810a720da2027c33d0662006c0148177011a1c9c07d8fb91cb60ddc49d402980ba006c0148007057601bc03380e9095612c404b80f30c1201ac046804f066203eca498bf50d0a1e64002830b04f65514109404f8052006c04b800700d60234052805d009e02c2035c0f30c16025c07484b109560174014800700de0aec035803108c25bac13b80b9033a4fcc36280b280d7025c07484b100ba00a415d806d033a06449f9806b21d901b6079860b0c1203a425884ab00ba00a415d809929260c8418b825708ba29849f9806d0291026604c80f3012e017401480070576006cbc0809b014a013c05e82570a5a49340c740bd8052016c079805d000e0aec04b80990136029400d804f01d212ac258860b026202f427180b3a1da1fcc01f409b80b658c473a82c7054616da04cc09701d212ac02e8029000e0aec00d91952bd6026404d8037009e02340a485b6816300a415d805d0dea188cba6932880db2fd4569815d041501ae00d806d0e4e1b0c01493ff00ba0aec0588491066e0c643cc81bd0f2a50541b7806b198902c602e801b22c101b602e801b06624582035c28d01c9013e9f9924b04ad00fe876812520f500a602e800700de00a404b803f01e608d4304860b036e078425984e50422083c0ab80410d06062c0e9838d097500fe01f805d012e00a42e181b6807f0784014c0db009e001c01f8df300d601b4014833701e606442979781031d01b601f806b003601b2027c097007e01ac00d804f00db0894079404f807e0174003806f009e006c21483430422058c059406b80360b14039404f80ba006c06f81bd299a14bc1088041009d00fe02e801b0d7e01b428d80e9042e00fc3cc81bd0f2a123c1df8679068605e4079860b09620cdc1b79161018900fe35f801b012e00fc39383431c8900fe02e80ab041e01ac04b821102ae058c00d80b103a6069c34192f9007e02cc1a18005061612f46f3870b179d02ce002816d18a609ea058c0e9096202ac107806b01e6182c3048179012e08440ab8243003603dc3c4822b031600fc05993a9060a05b405840b3862a46f2055c4b301d101b635f801b00e5017602e801b00da06a40ff406d803601740368429053602cc117406d80ba006c14d81a9050d0176082806d0222017426a80aa8223045415f8e7480db04442128429023e3adc20f81a9096608fc302806d022e04442128302823f06a40db41118352025c0d4824f020b06a415f96ee820728ec5ef965b179d03de34883dc817f05ec03b4017800e05e4081829117b603cc344809703be07543c68f171f0a02fc01981a12d0a06540cc80f71caa005c549854b03822e2a081c09703be39d40ef800703aa054c03093190f1903de0ef85ad1f01031e2cd85f2816b1d6c92540b38d7601cc8f88697044500b60bd801b021a00b45ed96dd04a2031c78b8195152500b6293852b0e8604cc01640838036279a025d5012a2e1e52016ce551f123e142778f808037012c00d828f005a29ec088802d00360a3c07b8067010608cc0999581175235fc411882b224e23f4ae4956d167a2e0c633913d22c62c4c3be814316c5020e00d828f00ce08cc514802d88ce03dc04180b3016a03dc033801b051e08cc016833b142902d607b80670c7a006c14782330206281c20780b51a1e285408081792d7e28cc47a83351421040e07b80b3890e0e3a041ca930097006c1478067046605dc04181751be608043cc804b013602cc00281c304f60b44af38bce8097012c00d823d0c42020c6f98799051e019c11981770422058c08181050396001413d82d10bc6070a081c04b0036020c6f9817502ee080411a80670eca06dc0f093871b52040c1dd81828097006c11a80831be61e640ba817704020d3c3b2804b000903de0418bda80cf001c4be405792ee1c444a0401b80ae006c07480f7023e0584164806681ef006c02b8083029603dc1618160829703a415380a3033903de041801b036e025c2e140578106052c07b8057259a04448d88065059600dc44983e68223006c04b40578036015c088815926fa081c3aa81ac8223044407bc14b0106006c003806f00ae03dc003818d02fe0d1c0648645059a144425f8e908297006c0a58083029a05fc0db82a907cd05fe9f9876503cd053607b814b82960534088c01b010605fca07811082ff078401b84cf0d4206f4187414d8296053400380372ba6080a0a6c01b0296078416092ec8297006c04b80830b8505260db929921d903de00d814c80af006c02b406780ce052416e405782fe015c2db80972741019e0a58fa680af015c01893ef00ce05641558c2902d1019e02b80310106001c03780f708c209e202bc08302fe019c0f0805701d1019e03386b703c105fe041800700de025c00380f709da4aec3378ea9036e11840188278810706240d48201037205fc39891c70352020c2658c0305b506e60bf81a903e606dc10285b68197032ca94417f82ee05fc0dc82878422091627081e10a5e010403e41b982ee036c074809b00ba135495381b9052a0af2102c4d500b905fe0bb8291069e05dc0dc96ef051e1ba40bf842c8097) (ReplayFast.packedGroup 6 0x6c0c689e70bba3a6c009400d800e002c39d801b03c215d41bd80ae8017034c5d7800b08ca019c0418411086e21ec4128d37001a104421b846510f6209469b8049179d00365548adb090a07c2005c00d001628ea009ca8d1752004c590400d801a025c003800d017a1c7c0ac947902f214e49be8d3300561ce405380f10172011403481c709d216d40474045801a15bc024816f010605ec0298bda80571ce43ac92ed0a4a06b2006c0d3008a00ac00d89e7017200343ae80b5008e58a480d884f04cd011e02980c11bba02fc5ed4015800e011c254400d811602f400d843508f610cc022802b013602e40bc875d0eb605ac0e486050c16031400a8093001a0e2c9188390812702f404d801b086610d4015875d039205e40b586050c1603143ad8757011611ec1b389e701720a1404982ff07960192062c47b04c20e5c179930924ae1dea049c007017a02e41828d2923a636a4060408b803610d421983eb008a174c01589e702c62a4c16c8bdb02f6076c3ae831a808b00ac3ae80e88057001c00d80b90056011411780f304ae067434497812e2e0614049407998162b32022c0d30056006c4f3817b17b60114029cacd0f3e2a4c045917c808b02e4022809b1a72034c00d80bd2c5234a421a938705f6097cab1820c808b00ac28f81b0805701140d5802a808b00ac05c8045251e1d940294045813600ac97680b9007500ae05e80b9018a00ac03c80d30036279c8e580450199031605c81b7099a001cbc0819c813702e43378739018a026c07e84e700d205f2062c0070e7219bc05c96532d965e04269409b800e05e435e86bf0ae215d493186152f0211b49e9809a817b034c05e40c1800e24ba05ec00706ad02e6003801b2c6a02bc05c852104cd02e6003801b2c6a09fa054c6892285024e67783448123001c30d861d0c2a47dc9a0803d0e3101d601e85a880bf0274049801880b31eec2cf80ea80ab04d402c404f80ba279a013cfb71f36152c72f400380ba279c003805300063cac07485cb0482018493e931b1f2607647704003800e013c02980af0586014c01b80a900be16b40488f2b0172000c2d18055227201d405e802720b254b484940bd80a63cac27d82f120fe091c8274075a0e643943d790e0800702e402980370152017cbe485ad017a0244795800301d24a8c5ed89e708a6066403a8f0109f6009a03ac1d920e6427403a90488173472c0298037017102f602991b1006e013c05cc5ad01ad0246145805d015d01962358f2a80a7019402986d105be377402e86d10002143c28a90b31ace02e402e809081730bd42f94053816638e402991c70d363852029c0b31c7201946128e2d0002014c08d86970179014e032815900ba014a059cfc1016602e42848fa2817313f403280010d2e471c05c8d57017b017410380eb0216031caa040b980ba471c0ac805380a605aa059c50900ba0ba4059809193ce472c04840b380ca01742f98d8305be000417a4065859e079c03280b3017243dc2898e388173145c2888e2c81670b3c0f380650be238ca032c0650312059c0ac91c680cb06b4032405b8052279a01cc0392f2203d2018c05b01810046008803104c902c6b2c94f2815b01a42db40a5806e051204dc069055d01d618692d0808f0a2c086804700ea0dd204cc007015d01a602e85f280930a2c0bc804900d24bbc0ac80990a3205a204cc05d0002012403480990a7205e40ac81690516026c2f993391a0a4c8204dc061014901a6024817902b20a2c41a806900c200c404d852102d101a60568099051601a469440ad8516056414c804902f21afc349902302d10126145820700ba012414c819f0159012602e8207040615bc04c828b012e02cc02480b1000e04e45f78e6f1bbd02c6145856f040e025c0248007016101263ac804881630a2c101805d012e02cc103856f013202c40428ddf027239ba058c15926fa0a2c101805d012e02cc04c80b12f8e377a058c2070ade02c40ac937d007a02e41018273051639ba05cc28b0406017404b80b3040e15bc04c815909860b9c2f98ddf0f2239ba059c15905f20ee49be40b182b2080c377870726fa087410f8299007a006402d809905162fe40a88c09098639ca056c20302b220d417c839081330a2c04c40a784aa130c00040a58a3a00dc04dc05d0159026604c901b02f24c0204cc203109e081a03dc1e102f601ea046c5850cf501b61758c331db901a614c871703190176014801b0f96013e003856f003603a40bb808d1f8100a600d805d005205dc027800700d201b403781fb178a026416382e50ce1026603786f32c6219c41f386c5050101b6014817700d207542b7806c80d301a4014817700ba006c0c080010132026c05280a703f60542053c01b00ba00a40bb80690302000404c809b014a013c05381b523f1029e00d805d005205dc03481810002026404d80a501c2071a052d3390282236c9668a6101c60b2cb0f8182813702640148181000e013c0bb805d003601bc0fd8bc501360f9c29c818d0d8a34ca04dc02902ee029c04cc05d000e2f6c014806902ee006c0ea808d00da01bc0fd828905aa037c338406f807608ec015406d8a0a094c15681c680d721d454a4069884a00a43c4801b0852001c2598177057601a40768fe480d31e24379806905d61a0490440698de6445a027c05d009e))) (q (ReplayFast.packedGroup 6 0x33a074c57f00cd01de03b8066810f001c04340e782f209a2072d28300cd038e00681f481c300340b940df801a05b200fc01f00cd0376003967e81b7003492640d7800e52fa069c0070341033600385ac8197003406f40c7800e278a062c00d248d03060039590817f578c03340bd800e5e0205cc0072e3102ce6d480668163596c03340afaa8a019a053d53b00cd027e0bc91d68137041c0334095826e019a049c58700cd024600380fa811f00343a0408d801a1c9a045c00701f102260068bac810700345bc4081801a001c1ad4079801a28fa037c00d17ad018600687ca80b3012c0cd401180ce001c090801123c5015e00380af06865c02029c179001a05643e5816a802705e400380530a72056444c805d269a020407593210b36081c39e92df099203c421d801280a705e429c815911320864442812d2971012e0038b86808f00340374043801a08c2014c0290f81002e0058442807705ec611402d80162b9a015c77126b9009e00586f2804b001c126401b8932048a00cc28b0625005e00380612c6d003600680d3175d003600d89e702f2001c01280670036011c00b8789005605a40fc80770032061c0fe800d1bb2373c016878302e100660338047005607e403b8025002e1e2400c89d503360bbc00381f90036009c6ec4019808e00ac0fc80170f12009403382ef1f7a3b742c0801916f500ae0128043002e1e2402380670c0a1a240ac82ef082228bc7de8f8f1fca16040b28686804f0064b80402386fe376200cc17903f200ec0b440178016009420c804708223e4c011815902ca076c7c380190652005c37a85c515c1008e0bc800700960094021800b083210447c9804700ce006c0b481f900ee372406e84db004e28440158e5500460ae4bb8404b82f2002c0128419082232bc2338367008e538c033868908fa08e4af2816903f2058c02585d300ee1e7c410404b86ce002c20c801b04fa09ac0df9250808f2f6c021802500ce302c5498a3b04de2ca447a8119179d0116609845f03c9010e01280670016020c208862d094e2db401fcb7504b62ca201dd4e3005a05e4003801b02a2080c9b7873b2c5d00b60ac8001001616d42de85bf02aa115422783e2805705e40ac816b00ce01dc0c68539042a04a401b875f0085009e003806700ee000400d80fb087605645fc81550b6a0542012cb9301a60092006c1c7001a00ea012c3af004a0adc5ed4025975e019c04180250d1207e40bc80770d1205a42e983f90906119cb5b882110fa058c40e80e701aa0234220960b152500960bc8baf00ce0fe42418027004a2ebc033808307f2002c0bd807708ce5adc43e881d011a0ef40cb802b1b9e3e141588f70805705e40bd807700560594000801b0b022f3c29c8899005a1d643af82d325fe04a414c838b00e900b60bd800100161d0c01687a10c76141c021803f195a4c847c1404382f600045fc9321038d00fe1588f7b25463db2016cf891ba60ac47ba402b82f205ac0ac8fc10b022f3a012cbaf00ce0fe424183af005600142de817b0ba6300c233839b004900ae0bc802784022f3c67a8a3a804b071c8fc867080331ba4005401582de4932009c17b040e0e4435d853904b20e441168072801b042403e400b801605e439d800d002a5afc9b785390026049c09680270432010c03485610a32138c00c80250531009e00382490ec615ba012c0590e2900560058335000e006c4f3800d0ba6002c0138101025e00541f5802500e202bc0bd8bdb01622a4a012c00b001a00ac069801b002a10cc24a8435004e04bc012802d007e0e440228d29062e0e540449024808b0c74005403fa70e0c74694402d800e03ec00d802d13cd0056003800b004e04bc01580d30036009407d89e7001a005401f802d819600b472f8e5b1b3605ec28a403f80160c74b14402d97b601e45274015800e003400d89e7001600ac0698027025e009407d8015025a02bc2939719262a05ec1d492ab04520c7414682f6802b001c00d8015005a02ba012c0070016009c09681270e76034c00d89e7008a009409f84df03364c54a12809f0f123e143b1831d0cc20bac84c90091d1220ec7eb4025800e011434482190016009c093812f0056034c00d89e7001a0be43ce97032b1a0e4401f80072682100c012836a808b1a240058027025a049c069801b1bc210d2013c00b0e7600340bc801b034a15d4022802702d501160038521015d009e003800b001a465400d873b0aea0e2c0bc85770a8200ac06989e7004e563407d80f9012208e401fc095007e0332013c00b001a1cec2ba802b000e36a44bb8057008a05ec28c802704524aac0258cc7021d0116011800e80570034005801b00561b4439d87650912377428f928f016500fe0bd928a8057001c1d6400d8016465400583350019004e19a800a801b025c00381ab002606dc005873b02f2006c4f3802b001a200c9d0402b8b0a1774b778bda801b002ca49801b13ce004c0d5800d01d205bc01584e109d200fc09f8044807f006c21a84df2102380428a90748057002ca49801b13ce06ac00981b71d6a03a40b7802b025a011409f84df007d011600381b71d6a374472e8fc31eba0a74065403f800e006c21a803f210238048008e83053a04ec497402b80161cec0ce4013800e006c05781ab001a1474030963d01d205bc2708bdb0ec6) (q (ReplayFast.packedGroup 6 0x2f140d3821b0006075423a841705660d9c20184bb003600e42fb95ba800f00445494003800601dc00a80070002011c6e78bf925ae0104a3291cb06220a4a003c00300ee161400a8dd08007005400f80250006001c00e80250006001c00b8029037a0d9c20b800d08ea0754b6a918f249e0e9468a950f054a5c94004401d88ea115c304808503f2005c20b813d005100360178024800f0094003804d0022000c00a87890045000e01281d50caa061c0128bc502ae069c03181ef092619540ea84750056073c20b803519c600ccba69329237606341428343004a000c0468bc503aa055c0d380630056073c20b8475003a07bc32a821b002a338c019974d2652003429881b70192037c2b58165188a027a01ac025178a07540ab81a700c600ac0e78367082e11d419b83310036075c37b87bb0f2a47ea015c01d002a007e0bd8244803b00945e28157034e018c32a801503aa0074671801f00560e442df80ee803f00940ea81cf00a21a8c056401d804a1954003c1d5030d000e0ea8003030e00540038024800700540128003000f01346ee40038006001c012841703aa5b548db8bc5002d001e2b781d5004a11d4b338003000e5b54927801d0662044c00b401d80060754069802508ea599cb6a924f0039001e01284752cce000c0ea83432daa001c927856f003b004400a801f01c202347278da703ba3a1a005c0270016374a001c02508ea00d41cc9667003a4abc355801503aa000c19585bf0d4602da01ac01d0d56009423a81d5006a599c01b80cb00e61b048fd832b000500de88f85c1000500d6012801d00ee005421180271c7200b62b6857b0059007600a81d5003a338c111401d802a00740208222803b07547f4803a802b004400a8a92802f1804008806a802b0054012865504c5005601281a703aa005400b809901ba0be40244017802a075400b8015003a056401284932c8a2f1410d81d5012e0c6c13685210a4e31ccb0a815f01d6081c14c8449010a23bcb9782ef199900760128bc5034e06ec01a809700be149c00e403583aa005a00ac025034e19542308037008a01fc0218025034e07540788035178a035c2498337290e108c0e282b303ee160c8f7945f2d3e005401085bf21d9011601b80250caa124cb228bc503aa027407f804508ea108c15c82c72bf60c941d481cf2e9a05ec1504045806e00940d3865508c2010e1a1803f804a19540468044806f00940d3865508c2124cb228bc503aa026406380dd017200dc021808d007e011657c80871cc100fe01281a703aa02645e280c701ba124cb2280b9006e0acca2f9195007d010e0128bc503aa00c419882b328be00fe14b80b5045d00c6012865501062f3c0588a18804b014c0128031007e104451780792ea6361a01fc0250062289a01cc47b010a097c073403386ce5b443e240318d12010a015c10701fa0082012cbaf082210dc43d8209175e104421b887b104a02fc5e74011807e00c4344801100720114019831b004a053c0304025804a1cac34485390ac206542ee85a3043208dc0b1804b191203ac07d859902b600aca44959f05063c9c00284e510321e940f68f1a8097493c89a84e5040500ce02285a3004a08dc019804b01760162025cc0b032a06cc11c878913723c9a019c045032a17742d18689046e058c02a804b00ae01c401981eb1032449ca79810101e63c742908095049639242a0808a80af08dc02285a300aa012c0ca8c0b1e3a36dc049804d1751012e012928b0096055c0544055808a302c0ca85a3004a08dc02a928b249e50742728063049615d429f80d1011e036c26983d880ab3c74049802f1751011634481f917b500e6018802513cd0046018802513ce00fc0748031004a08dc03b80110b4606546e781091e39004601f803900e61b0408380fd040e009c145807701d200c402b8055008a004202ac07729fe01540c9848b01aa026c4184057820e3e92022c0250346015c6e34031806228ea01fc031007e279c0128078807f00c403c802f0d1200440fc8bdb01120114ad7401180ee00fc0088061000500fe0308ddc807315b40748fb6806300e4110806700de00c4034809700dd00c604b80010a720564630805d0062011c0a884e92642016c5fc8cb900ea029a018c15901da4df41dc818c802700040ac8013035e00fc05280c50061004e00980f880df088404880c900fe396a033c03900ce01bc094818d018a081c28c809680df019c110806f0e0e03d404b406f8186310a033c06701be0392033c06f015e2c8201cc03900cd033603b807f1b9d019e1108066807315bc01c806080b7080c04b80470166156c0668310809313140c6403980b6012417081e9094e449c07b80392ada03643538bda81ef082440d84a7009201dc06a8038806314e40ac817b00ba063401880ed07224c84066cbf900ee279a018c18d0a72056463082190dc200c4a5c40a5820e03f42ba403f80ba14e414c937d040652e401e838b2a05005e01f80cd002d00fe101812b014a03c201ccae9007e2e4a00bc0170319003600680f6800f001c01c4067801a040c0334109800e0b5a083c00d04750416006814681fb0034085404d809a019a017c02f00cd01ce006807281f705e408e407f801a01fc03340f9800e09d207ac00704e1032600380c881e3001cbe440ed800e10ea067c007001a) (ReplayFast.packedGroup 4 0x4f001200040bd8bdb000e1e641134001801201a403b802500022f140048003002a16fc0058005020a003c0504005801600940008bc5001216fc2e0800303660054071800f000a00343d4802d084601ea007c0250006009c03984232e9a5aea006c077002a374a005c02500022f1400485bf00ee00542b680e9004238940518e2c8003002c0048015001a05ec03b8001008e2fe401e807d183a033418881c6801b001c00b400b801a002c0048007000600540128331001e12cc00b80b31a0605ec05e821500fd003e0058003002a0192006c0110012001c01280030366033c00b817b0025002e0088009000e07540e6817b00ee0054012800d0686002a006c009004a001c0ea81cd02f6000c0d980150026004404680e1001d00260128015000602ac0e8400780120094003848f2c8a000c0d9800d003a0cc41a18019096615bc00d4019802a006400f401d800e00243c48003002a007401182ef1bb2078c76e40238f120bbc7c7401f8f12009400181b300d90076012848f2c8a538c5e281a704360754259841d095a0f140e49303010100360048007004a000c0d9800d06860bec17e8eb70ac6006e1318030801b009400181b3034e030492f8025000606cc131818d007d0026012800729c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37905 : (runProg 6 (evenMask 217) (s37905,get4 s37905 0) p37905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h63 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4669 u42 42) u63 63) u106 106) u127 127)
  have u81 := (R (R (R (R Z4670 u42 42) u63 63) u106 106) u127 127)
  have u33 := (R (R (R (R Z4671 u42 42) u63 63) u106 106) u127 127)
  have u97 := (R (R (R (R Z4672 u42 42) u63 63) u106 106) u127 127)
  have u62 := (R (R (R (R (R Z5852 u42 42) u63 63) u106 106) u126 126) u127 127)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z7515,(R u1 Z3 1)⟩,⟨Z606,Z5079,Z606,Z606⟩,⟨Z1424,Z5978,Z1424,Z1424⟩,⟨(R (R u45 Z2312 45) u61 61),Z6832,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z164,Z3618,Z7712,Z164⟩,⟨(R Z983 u81 81),Z5271,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1553,Z6226,Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6984 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z300,Z4735,Z7818,Z300⟩,⟨(R u88 Z1137 88),(R (R Z5442 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1827,Z6416,Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R Z7264 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z502,(R (R Z4893 u63 63) u127 127),Z502,Z502⟩,⟨Z1330,Z5658,Z1330,Z1330⟩,⟨Z2043,Z6668,Z2043,Z2043⟩,⟨(R u62 Z2953 62),(R (R Z7434 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z7537,(R u1 Z38 1)⟩,⟨Z671,(R (R Z5131 u42 42) u106 106),Z671,Z671⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨Z2329,(R Z6855 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z185,Z3675,Z7734,Z185⟩,⟨(R Z1014 u24 24),(R (R Z5320 u42 42) u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6288,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4775,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1184 88),(R (R Z5480 u63 63) u127 127),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1853,Z6516,Z1853,Z1853⟩,⟨(R Z2781 u126 126),(R (R Z7301 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z535,Z4946,Z535,Z535⟩,⟨Z1353,Z5713,Z1353,Z1353⟩,⟨(R (R Z2133 u97 97) u106 106),Z6722,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u60 Z3054 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7581,(R u65 Z70 65)⟩,⟨Z767,Z5196,Z767,Z767⟩,⟨(R u93 Z1484 93),Z6078,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6882 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z244,Z3765,Z7759,Z244⟩,⟨Z1031,(R (R Z5362 u63 63) u127 127),Z1031,Z1031⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z6326 u16 16) u80 80),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2605 113),Z7170,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4812 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1237 88),Z5545,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6560,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2835 u127 127),(R Z7331 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z555,(R (R Z4990 u63 63) u127 127),Z555,Z555⟩,⟨Z1383,(R (R (R (R Z5773 u42 42) u63 63) u106 106) u127 127),Z1383,Z1383⟩,⟨Z2225,Z6777,Z2225,Z2225⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,Z7690,(R u65 Z118 65)⟩,⟨Z927,Z5231,Z927,Z927⟩,⟨(R u29 Z1501 29),Z6148,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2484 u80 80),(R (R Z6941 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z284,Z3829,(R Z7786 u64 64),Z284⟩,⟨Z1095,Z5386,Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z6362,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2660,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z455,(R (R Z4852 u42 42) u106 106),Z455,Z455⟩,⟨(R u88 Z1253 88),Z5603,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R Z1972 u104 104),(R Z6612 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u88 Z2879 88),(R (R Z7406 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z575,(R (R Z5036 u42 42) u106 106),Z575,Z575⟩,⟨Z1408,(R (R Z5856 u63 63) u127 127),Z1408,Z1408⟩,⟨Z2260,Z6795,Z2260,Z2260⟩,⟨Z3327,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,Z7519,(R u1 Z12 1)⟩,⟨(R Z613 u80 80),Z5090,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1428 60),Z5990,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2316 109),(R Z6838 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z172,Z3633,Z7716,Z172⟩,⟨(R Z988 u81 81),Z5280,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1564 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6989,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z314,Z4745,Z7824,Z314⟩,⟨Z1166,Z5450,Z1166,Z1166⟩,⟨Z1831,Z6432,Z1831,Z1831⟩,⟨(R u62 Z2743 62),(R (R Z7271 u64 64) u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R Z509 u106 106),Z4909,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1341,(R (R Z5671 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2047,Z6680,Z2047,Z2047⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7438 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,Z7548,(R u1 Z42 1)⟩,⟨Z714,(R (R Z5147 u63 63) u127 127),Z714,Z714⟩,⟨Z1456,Z6032,Z1456,Z1456⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6860 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z189,Z3696,(R Z7741 u104 104),Z189⟩,⟨Z1019,(R (R Z5333 u42 42) u106 106),Z1019,Z1019⟩,⟨(R u88 Z1637 88),(R (R Z6300 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2576 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,Z4784,Z343,Z343⟩,⟨Z1192,(R (R (R (R Z5493 u42 42) u63 63) u106 106) u127 127),Z1192,Z1192⟩,⟨Z1860,Z6528,Z1860,Z1860⟩,⟨(R Z2785 u126 126),(R (R Z7305 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z539,Z4955,Z539,Z539⟩,⟨Z1357,(R (R Z5724 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2197,(R (R Z6733 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3061 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R Z7587 u64 64),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),(R (R Z5201 u42 42) u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1488 93),Z6094,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6917 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z261,Z3794,(R Z7769 u104 104),Z261⟩,⟨Z1035,Z5368,Z1035,Z1035⟩,⟨Z1757,(R (R Z6336 u16 16) u80 80),Z1757,Z1757⟩,⟨(R u113 Z2615 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4825 u63 63) u127 127),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1241 88),(R (R Z5558 u63 63) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1936,Z6576,Z1936,Z1936⟩,⟨Z2846,(R Z7372 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z559,(R (R Z5001 u63 63) u127 127),Z559,Z559⟩,⟨Z1391,(R (R Z5785 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2237,(R (R Z6782 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7471 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R Z7696 u64 64),(R u65 Z128 65)⟩,⟨(R Z933 u81 81),(R (R Z5246 u63 63) u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1505 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6946,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z288,Z3861,(R Z7798 u104 104),Z288⟩,⟨Z1114,(R (R (R (R Z5402 u42 42) u63 63) u106 106) u127 127),Z1114,Z1114⟩,⟨(R u103 Z1809 103),Z6374,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2673,Z7209,Z2673,Z2673⟩⟩,⟨⟨Z471,Z4859,Z471,Z471⟩,⟨(R u93 Z1286 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2893,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z585,Z5043,Z585,Z585⟩,⟨Z1412,Z5938,Z1412,Z1412⟩,⟨Z2275,Z6803,Z2275,Z2275⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,Z7524,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R (R Z5101 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1432 60),Z6002,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2320 109),Z6843,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z176,Z3641,Z7721,Z176⟩,⟨Z993,(R (R Z5294 u42 42) u106 106),Z993,Z993⟩,⟨(R u93 Z1581 93),Z6252,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6995,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4752,(R Z7836 u64 64),(R Z325 u39 39)⟩,⟨(R Z1172 u24 24),Z5460,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1835,Z6444,Z1835,Z1835⟩,⟨(R u62 Z2754 62),(R Z7282 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z515,(R (R Z4930 u42 42) u106 106),Z515,Z515⟩,⟨Z1345,(R (R Z5688 u42 42) u106 106),Z1345,Z1345⟩,⟨(R Z2051 u39 39),Z6696,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u60 Z3003 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7554,(R u65 Z62 65)⟩,⟨(R Z720 u80 80),Z5161,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z6044 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2359 109),Z6864,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z193,Z3756,(R Z7746 u104 104),Z193⟩,⟨Z1023,Z5341,Z1023,Z1023⟩,⟨(R u88 Z1647 88),(R (R Z6310 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2587 49),Z7082,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z347,Z4793,Z347,Z347⟩,⟨(R u88 Z1229 88),(R (R Z5520 u63 63) u127 127),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1867 u104 104),(R Z6540 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2808 u39 39) u63 63),Z7310,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z544,Z4962,Z544,Z544⟩,⟨Z1362,Z5738,Z1362,Z1362⟩,⟨Z2211,(R Z6756 u104 104),Z2211,Z2211⟩,⟨(R u60 Z3068 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3510,Z7612,(R u1 Z100 1)⟩,⟨(R Z904 u17 17),Z5211,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1492 93),Z6114,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6932 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z269,Z3813,(R Z7774 u104 104),Z269⟩,⟨(R u29 Z1056 29),(R (R Z5375 u42 42) u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6342 u16 16) u80 80),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2628,(R (R Z7193 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z4834,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1245 88),(R (R Z5580 u63 63) u127 127),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1948,Z6588,Z1948,Z1948⟩,⟨(R (R Z2866 u24 24) u64 64),Z7395,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z563,Z5008,Z563,Z563⟩,⟨Z1395,Z5802,Z1395,Z1395⟩,⟨Z2241,(R (R Z6786 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7476 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7703,Z141⟩,⟨Z953,(R (R Z5257 u63 63) u127 127),Z953,Z953⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6192,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2507 113),Z6952,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3873,(R Z7803 u104 104),Z292⟩,⟨Z1120,(R (R Z5414 u63 63) u127 127),Z1120,Z1120⟩,⟨Z1819,Z6384,Z1819,Z1819⟩,⟨(R Z2678 u124 124),(R Z7240 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4867 u63 63) u127 127),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1304 u81 81),(R (R Z5633 u42 42) u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6638,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2927 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z591 u16 16),Z5057,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1416,Z5960,Z1416,Z1416⟩,⟨(R (R Z2291 u106 106) u124 124),Z6811,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3432,Z7533,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5120 u42 42) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,Z6012,Z1441,Z1441⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z181,Z3647,Z7727,Z181⟩,⟨Z1003,(R (R Z5309 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u93 Z1593 93),Z6270,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),Z7016,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,(R (R Z4761 u42 42) u106 106),(R Z7842 u64 64),Z331⟩,⟨(R u88 Z1178 88),Z5469,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1846,(R Z6504 u104 104),Z1846,Z1846⟩,⟨Z2770,(R (R Z7297 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z522,Z4940,Z522,Z522⟩,⟨Z1349,(R (R Z5704 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2083,(R Z6712 u64 64),Z2083,Z2083⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7446 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7559,(R u65 Z66 65)⟩,⟨(R Z745 u16 16),(R (R Z5174 u42 42) u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z6064,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),(R Z6873 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,Z7751,(R u65 Z226 65)⟩,⟨(R u88 Z1027 88),Z5352,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u49 Z2591 49),Z7088,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,Z4802,Z360,Z360⟩,⟨(R u88 Z1233 88),(R (R Z5535 u42 42) u106 106),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6548,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2819 103),Z7316,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z548,(R (R Z4978 u63 63) u127 127),Z548,Z548⟩,⟨Z1375,(R (R Z5754 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2220,Z6766,Z2220,Z2220⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R Z7622 u64 64),(R u1 Z104 1)⟩,⟨(R Z908 u17 17),(R (R Z5221 u63 63) u127 127),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1497 93),Z6132,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2467,(R (R Z6937 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z277,Z3821,Z7779,Z277⟩,⟨(R u93 Z1077 93),(R (R Z5381 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6350,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u60 Z2646 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4840,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1249 88),Z5589,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z1968,(R Z6600 u64 64),Z1968,Z1968⟩,⟨Z2871,(R (R Z7402 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z568,(R (R Z5020 u63 63) u127 127),Z568,Z568⟩,⟨Z1403,(R (R Z5839 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2249,(R (R Z6790 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3319,(R (R Z7481 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z160,Z3614,(R Z7707 u104 104),Z160⟩,⟨(R Z960 u17 17),Z5263,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1529 93),Z6206,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z6961,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z296,Z3877,(R Z7809 u104 104),Z296⟩,⟨(R u88 Z1132 88),Z5432,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1823,Z6396,Z1823,Z1823⟩,⟨(R u49 Z2682 49),(R Z7249 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R (R Z4883 u42 42) u106 106),Z491,Z491⟩,⟨Z1322,(R (R Z5649 u63 63) u127 127),Z1322,Z1322⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6652 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2939 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z599,(R (R Z5066 u42 42) u106 106),Z599,Z599⟩,⟨(R u60 Z1420 60),(R (R Z5970 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),(R Z6817 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3373,Z7499,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,Z7516,(R u1 Z4 1)⟩,⟨Z607,(R (R Z5081 u42 42) u106 106),Z607,Z607⟩,⟨Z1425,Z5980,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z6833,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z165,Z3619,Z7713,Z165⟩,⟨(R Z984 u81 81),(R (R Z5276 u63 63) u127 127),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1554 29),Z6228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z6985,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z302,Z4741,Z7820,Z302⟩,⟨Z1140,Z5443,Z1140,Z1140⟩,⟨Z1828,Z6424,Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R Z7265 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z506,(R (R Z4897 u63 63) u127 127),Z506,Z506⟩,⟨Z1335,(R (R Z5662 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2044,(R Z6670 u64 64),Z2044,Z2044⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7435 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7538 u64 64),(R u1 Z39 1)⟩,⟨(R Z692 u16 16),(R (R Z5137 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1450,Z6024,Z1450,Z1450⟩,⟨(R u45 Z2331 45),(R Z6856 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z186,Z3689,Z7736,Z186⟩,⟨(R Z1015 u24 24),Z5323,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6294 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,(R (R Z4777 u42 42) u106 106),Z340,Z340⟩,⟨Z1186,(R (R Z5488 u42 42) u106 106),Z1186,Z1186⟩,⟨Z1854,Z6518,Z1854,Z1854⟩,⟨(R Z2782 u126 126),(R (R Z7302 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z536,Z4947,Z536,Z536⟩,⟨Z1354,(R (R Z5716 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2189,(R Z6723 u104 104),Z2189,Z2189⟩,⟨(R u60 Z3055 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7582,(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z5197,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1485 93),Z6080,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z247,Z3767,Z7760,Z247⟩,⟨(R u88 Z1032 88),Z5363,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1750,(R (R Z6328 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u113 Z2612 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4813,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1238 88),(R (R Z5550 u63 63) u127 127),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1924,Z6564,Z1924,Z1924⟩,⟨Z2840,(R Z7345 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z556,Z4991,Z556,Z556⟩,⟨Z1388,Z5774,Z1388,Z1388⟩,⟨Z2230,(R Z6778 u64 64),Z2230,Z2230⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z7691,(R u65 Z125 65)⟩,⟨(R Z930 u81 81),(R (R Z5234 u63 63) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1502 29),Z6152,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6943 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z285,Z3830,Z7794,Z285⟩,⟨Z1102,(R (R Z5389 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u103 Z1797 103),Z6364,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,Z7204,Z2666,Z2666⟩⟩,⟨⟨Z459,Z4853,Z459,Z459⟩,⟨Z1254,(R (R Z5607 u63 63) u127 127),Z1254,Z1254⟩,⟨(R Z1973 u104 104),(R Z6620 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2881 88),(R (R Z7407 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z579,(R (R Z5037 u42 42) u106 106),Z579,Z579⟩,⟨Z1409,(R (R Z5859 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u60 Z2261 60),Z6799,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3328,(R (R Z7486 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3399,Z7520,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z614 u80 80),Z5093,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1429 60),Z5992,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2317 109),(R Z6840 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z173,Z3635,(R Z7717 u64 64),Z173⟩,⟨Z989,Z5281,Z989,Z989⟩,⟨(R u29 Z1565 29),Z6237,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z6991 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z317,Z4747,Z7830,Z317⟩,⟨Z1167,(R (R Z5453 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1832,Z6434,Z1832,Z1832⟩,⟨(R u62 Z2748 62),Z7272,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4920 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1342,(R (R Z5673 u42 42) u106 106),Z1342,Z1342⟩,⟨Z2048,Z6690,Z2048,Z2048⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7439 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,Z7549,(R u1 Z43 1)⟩,⟨Z715,Z5148,Z715,Z715⟩,⟨Z1460,Z6036,Z1460,Z1460⟩,⟨(R u45 Z2338 45),(R Z6861 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z190,Z3716,(R Z7742 u104 104),Z190⟩,⟨(R u88 Z1020 88),Z5336,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1641 88),(R (R Z6305 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2578 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4789,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,Z5495,Z1193,Z1193⟩,⟨Z1864,(R Z6532 u64 64),Z1864,Z1864⟩,⟨(R Z2786 u126 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z541,Z4957,Z541,Z541⟩,⟨Z1358,(R (R Z5732 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2198,(R (R Z6749 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z3062 60),(R (R Z7456 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7594,(R u1 Z91 1)⟩,⟨Z776,Z5203,Z776,Z776⟩,⟨(R u93 Z1489 93),Z6096,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z6918,Z2435,Z2435⟩⟩,⟨⟨Z262,Z3795,(R Z7770 u104 104),Z262⟩,⟨Z1039,Z5369,Z1039,Z1039⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z6338 u16 16) u80 80),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4826,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1242 88),(R (R Z5568 u42 42) u106 106),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1937,Z6578,Z1937,Z1937⟩,⟨Z2852,(R (R Z7376 u64 64) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z560,(R (R Z5005 u42 42) u106 106),Z560,Z560⟩,⟨Z1392,(R (R Z5796 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2238,(R (R Z6783 u16 16) u80 80),Z2238,Z2238⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7472 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R Z7697 u104 104),(R u65 Z129 65)⟩,⟨(R Z934 u81 81),Z5247,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1506 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),Z6948,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z289,Z3864,(R Z7800 u104 104),Z289⟩,⟨(R Z1116 u24 24),(R (R Z5407 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1810 103),Z6376,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R Z2675 u124 124),Z7221,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z476,(R (R Z4861 u42 42) u106 106),Z476,Z476⟩,⟨(R u93 Z1287 93),(R (R Z5618 u42 42) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),Z6630,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u49 Z2895 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5046 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,Z5954,Z1413,Z1413⟩,⟨Z2277,(R Z6805 u64 64),Z2277,Z2277⟩,⟨Z3337,Z7491,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z7525,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5110,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1433 60),Z6004,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2321 109),Z6845,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z177,Z3642,(R Z7722 u64 64),Z177⟩,⟨Z997,(R (R (R (R Z5297 u42 42) u63 63) u106 106) u127 127),Z997,Z997⟩,⟨(R u93 Z1582 93),Z6260,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R Z7001 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z4755,(R Z7839 u64 64),Z328⟩,⟨(R Z1173 u24 24),(R (R Z5463 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1836,(R Z6448 u64 64),Z1836,Z1836⟩,⟨Z2757,(R (R Z7293 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z518,Z4931,Z518,Z518⟩,⟨Z1346,(R (R (R (R Z5692 u42 42) u63 63) u106 106) u127 127),Z1346,Z1346⟩,⟨(R Z2052 u39 39),Z6702,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 Z3009 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z7555,(R u65 Z63 65)⟩,⟨(R Z721 u80 80),(R (R Z5164 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1464 u124 124),Z6052,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2364 109),(R Z6868 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3758,(R (R Z7747 u64 64) u104 104),Z194⟩,⟨Z1024,(R (R Z5345 u42 42) u106 106),Z1024,Z1024⟩,⟨(R u88 Z1650 88),(R (R Z6312 u16 16) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2588 49),Z7084,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z353,Z4794,Z353,Z353⟩,⟨(R u88 Z1230 88),(R (R Z5531 u63 63) u127 127),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1869 u104 104),Z6542,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2809 u63 63),Z7311,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z545,(R (R Z4965 u63 63) u127 127),Z545,Z545⟩,⟨Z1365,(R (R Z5742 u63 63) u127 127),Z1365,Z1365⟩,⟨Z2212,Z6758,Z2212,Z2212⟩,⟨(R u60 Z3072 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3512,Z7616,(R u1 Z101 1)⟩,⟨(R Z905 u17 17),Z5213,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1493 93),Z6120,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6933 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3816,(R (R Z7775 u64 64) u104 104),Z270⟩,⟨(R u29 Z1057 29),Z5376,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6344 u16 16) u80 80),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u60 Z2633 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4837 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 Z1246 88),(R (R Z5583 u63 63) u127 127),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z1956,Z6592,Z1956,Z1956⟩,⟨Z2867,(R (R Z7398 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z564,(R (R Z5011 u63 63) u127 127),Z564,Z564⟩,⟨Z1396,Z5803,Z1396,Z1396⟩,⟨Z2242,(R (R Z6787 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7477 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z150,Z3594,(R Z7704 u64 64),Z150⟩,⟨(R Z957 u17 17),Z5258,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6200,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2508 113),Z6953,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3874,(R Z7805 u104 104),Z293⟩,⟨(R u88 Z1122 88),Z5422,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1820,Z6386,Z1820,Z1820⟩,⟨(R Z2679 u124 124),Z7242,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4869 u42 42) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1307,(R (R Z5634 u42 42) u106 106),Z1307,Z1307⟩,⟨(R (R u103 Z2025 103) u104 104),Z6642,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,Z5058,Z593,Z593⟩,⟨(R u60 Z1417 60),Z5962,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6812,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3357,Z7496,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3433,Z7534,Z35⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5126 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,Z6016,Z1442,Z1442⟩,⟨(R u109 Z2325 109),Z6850,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z182,Z3649,Z7730,Z182⟩,⟨Z1004,Z5315,Z1004,Z1004⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z7017,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4767 u63 63) u127 127),(R Z7845 u64 64),(R u103 Z333 103)⟩,⟨(R u88 Z1179 88),(R (R Z5472 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1847,Z6508,Z1847,Z1847⟩,⟨Z2772,(R (R Z7298 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z531,Z4941,Z531,Z531⟩,⟨Z1350,Z5708,Z1350,Z1350⟩,⟨(R u109 Z2121 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3049 u124 124),(R (R Z7447 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7562,(R u65 Z67 65)⟩,⟨(R Z746 u16 16),(R (R (R (R Z5177 u42 42) u63 63) u106 106) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),Z6068,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z6875,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R Z7753 u64 64),(R u65 Z227 65)⟩,⟨(R u88 Z1028 88),Z5353,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1734 u33 33) u42 42),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u113 Z2602 113),Z7089,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z4804,Z366,Z366⟩,⟨(R u88 Z1234 88),Z5537,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z1905 109),Z6552,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2823 103),Z7318,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z550,Z4979,Z550,Z550⟩,⟨Z1378,Z5757,Z1378,Z1378⟩,⟨Z2222,Z6768,Z2222,Z2222⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7630,(R u65 Z115 65)⟩,⟨Z920,Z5225,Z920,Z920⟩,⟨(R u93 Z1498 93),Z6136,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2473,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2473,Z2473⟩⟩,⟨⟨Z281,Z3823,(R Z7781 u64 64),Z281⟩,⟨(R u93 Z1082 93),(R (R Z5383 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6352,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2647,(R (R Z7198 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4842 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1250 88),(R (R Z5591 u42 42) u106 106),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z1969,(R Z6604 u104 104),Z1969,Z1969⟩,⟨(R u88 Z2873 88),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z569,Z5023,Z569,Z569⟩,⟨Z1404,(R (R (R (R Z5842 u42 42) u63 63) u106 106) u127 127),Z1404,Z1404⟩,⟨Z2251,(R (R Z6791 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z161,Z3615,(R Z7709 u104 104),Z161⟩,⟨(R Z962 u17 17),(R (R Z5267 u63 63) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1531 93),Z6210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6963 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z297,Z3878,(R (R Z7811 u64 64) u104 104),Z297⟩,⟨(R u88 Z1133 88),Z5434,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1824,Z6406,Z1824,Z1824⟩,⟨(R u49 Z2694 49),Z7251,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z496,(R (R Z4885 u42 42) u106 106),Z496,Z496⟩,⟨Z1323,Z5653,Z1323,Z1323⟩,⟨(R u103 Z2029 103),Z6656,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2942,(R (R Z7420 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z600,(R (R Z5072 u63 63) u127 127),Z600,Z600⟩,⟨Z1421,(R (R Z5972 u16 16) u80 80),Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z6829,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3375,(R Z7500 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3393,Z7517,(R u1 Z5 1)⟩,⟨Z611,Z5084,Z611,Z611⟩,⟨(R u60 Z1426 60),Z5986,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),Z6834,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z166,Z3620,Z7714,Z166⟩,⟨(R Z985 u81 81),(R (R Z5278 u42 42) u106 106),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u29 Z1555 29),(R Z6232 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),Z6986,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z303,Z4742,Z7821,Z303⟩,⟨Z1146,Z5445,Z1146,Z1146⟩,⟨Z1829,Z6426,Z1829,Z1829⟩,⟨Z2731,(R Z7266 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4900 u63 63) u127 127),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1336,Z5663,Z1336,Z1336⟩,⟨Z2045,(R Z6672 u64 64),Z2045,Z2045⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z7546,(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z5138,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1451,(R Z6026 u64 64),Z1451,Z1451⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6857 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z187,Z3690,Z7738,Z187⟩,⟨(R u88 Z1016 88),(R (R Z5326 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6296 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4780,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1187,(R (R Z5489 u42 42) u106 106),Z1187,Z1187⟩,⟨Z1858,Z6520,Z1858,Z1858⟩,⟨Z2783,(R (R Z7303 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z537,Z4948,Z537,Z537⟩,⟨Z1355,(R (R Z5718 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2191,Z6725,Z2191,Z2191⟩,⟨(R u60 Z3056 60),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7583,Z88⟩,⟨(R Z772 u80 80),Z5198,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1486 93),Z6084,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6903,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z255,Z3773,Z7763,Z255⟩,⟨(R u88 Z1033 88),Z5364,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1751,(R (R Z6330 u16 16) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2613 113),(R Z7180 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z380,(R (R Z4819 u42 42) u106 106),Z380,Z380⟩,⟨(R u88 Z1239 88),(R (R Z5552 u42 42) u106 106),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1925,(R Z6568 u64 64),Z1925,Z1925⟩,⟨Z2841,(R Z7361 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z557,Z4992,Z557,Z557⟩,⟨Z1389,Z5775,Z1389,Z1389⟩,⟨Z2235,(R (R Z6779 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7692,(R u65 Z126 65)⟩,⟨(R Z931 u81 81),Z5238,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1503 29),Z6158,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6944 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z286,Z3854,(R Z7795 u64 64),Z286⟩,⟨Z1105,(R (R Z5398 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u103 Z1798 103),Z6366,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2667,Z7205,Z2667,Z2667⟩⟩,⟨⟨Z460,Z4855,Z460,Z460⟩,⟨(R u29 Z1255 29),(R (R Z5610 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1974 u104 104),(R Z6624 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2884 88),(R (R Z7408 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z580,(R (R Z5038 u42 42) u106 106),Z580,Z580⟩,⟨Z1410,(R (R Z5865 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u60 Z2262 60),Z6800,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3331,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3408,(R Z7521 u64 64),(R u65 Z19 65)⟩,⟨Z615,(R (R Z5095 u42 42) u106 106),Z615,Z615⟩,⟨Z1430,Z5996,Z1430,Z1430⟩,⟨(R u109 Z2318 109),Z6841,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z174,Z3637,Z7718,Z174⟩,⟨Z991,(R (R Z5284 u63 63) u127 127),Z991,Z991⟩,⟨(R u29 Z1567 29),Z6238,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R Z6993 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4750 u63 63) u127 127),(R Z7832 u64 64),(R Z322 u39 39)⟩,⟨(R Z1170 u24 24),Z5455,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1833,Z6436,Z1833,Z1833⟩,⟨(R u62 Z2749 62),Z7278,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z511 u106 106),Z4922,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1343,Z5674,Z1343,Z1343⟩,⟨Z2049,Z6692,Z2049,Z2049⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7440 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,Z7550,(R u1 Z44 1)⟩,⟨(R Z718 u80 80),(R (R Z5150 u42 42) u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1461 u124 124),Z6038,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6862 u64 64) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z191,Z3719,(R Z7743 u104 104),Z191⟩,⟨(R u88 Z1021 88),(R (R Z5339 u63 63) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1643 88),(R (R Z6306 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2579 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4790,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,(R (R Z5498 u63 63) u127 127),Z1200,Z1200⟩,⟨(R Z1865 u104 104),Z6536,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,Z7307,Z2787,Z2787⟩⟩,⟨⟨Z542,(R (R Z4959 u42 42) u106 106),Z542,Z542⟩,⟨Z1359,(R (R Z5734 u42 42) u106 106),Z1359,Z1359⟩,⟨Z2199,Z6753,Z2199,Z2199⟩,⟨(R u60 Z3066 60),(R (R Z7457 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7603,(R u1 Z92 1)⟩,⟨Z883,Z5204,Z883,Z883⟩,⟨(R u93 Z1490 93),Z6102,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2446,(R Z6924 u104 104),Z2446,Z2446⟩⟩,⟨⟨Z263,Z3799,(R Z7771 u104 104),Z263⟩,⟨(R u29 Z1044 29),(R (R Z5372 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6340 u16 16) u80 80),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4829,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1243 88),(R (R (R (R Z5571 u42 42) u63 63) u106 106) u127 127),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1940,Z6580,Z1940,Z1940⟩,⟨(R (R Z2864 u24 24) u64 64),Z7383,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z561,Z5006,Z561,Z561⟩,⟨Z1393,(R (R Z5798 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2239,(R (R Z6784 u16 16) u80 80),Z2239,Z2239⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7698,(R u65 Z130 65)⟩,⟨Z936,Z5249,Z936,Z936⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6180,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6949,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z290,Z3866,(R Z7801 u104 104),Z290⟩,⟨(R Z1117 u24 24),Z5408,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1815 u97 97),Z6378,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2676 u124 124),Z7238,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z480,Z4862,Z480,Z480⟩,⟨(R u93 Z1292 93),Z5621,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2021 103),Z6632,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2902 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5050 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1414,Z5956,Z1414,Z1414⟩,⟨Z2286,Z6807,Z2286,Z2286⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z7529,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5114 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1434,Z6006,Z1434,Z1434⟩,⟨(R u109 Z2322 109),(R Z6847 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3644,Z7724,Z178⟩,⟨Z998,(R (R Z5302 u63 63) u127 127),Z998,Z998⟩,⟨(R u93 Z1590 93),(R Z6262 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2550 113),(R Z7009 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,Z4756,Z7840,Z329⟩,⟨(R u88 Z1175 88),Z5464,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1837,Z6496,Z1837,Z1837⟩,⟨Z2763,(R (R Z7294 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z519,(R (R Z4936 u63 63) u127 127),Z519,Z519⟩,⟨Z1347,(R (R Z5697 u63 63) u127 127),Z1347,Z1347⟩,⟨(R Z2053 u39 39),Z6704,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7444 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R Z7556 u64 64),(R u65 Z64 65)⟩,⟨Z722,(R (R Z5172 u42 42) u106 106),Z722,Z722⟩,⟨(R Z1465 u124 124),Z6060,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6869,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7748,(R u1 Z195 1)⟩,⟨Z1025,Z5347,Z1025,Z1025⟩,⟨(R Z1655 u80 80),(R (R Z6314 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z7085,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z354,(R (R Z4798 u63 63) u127 127),Z354,Z354⟩,⟨(R u88 Z1231 88),Z5532,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1870 u104 104),Z6544,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2810 u39 39),Z7313,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z546,(R (R Z4972 u42 42) u106 106),Z546,Z546⟩,⟨Z1368,(R (R Z5746 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2217,Z6761,Z2217,Z2217⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3527,(R Z7617 u64 64),(R u1 Z102 1)⟩,⟨(R Z906 u17 17),(R (R Z5215 u42 42) u106 106),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1494 93),Z6128,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6935 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z3818,Z7776,Z275⟩,⟨(R u93 Z1070 93),Z5377,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1765,Z1765⟩,⟨(R u60 Z2637 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z429,Z4838,Z429,Z429⟩,⟨(R u88 Z1247 88),Z5587,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z1957,Z6596,Z1957,Z1957⟩,⟨Z2868,(R (R Z7400 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z565,(R (R Z5014 u42 42) u106 106),Z565,Z565⟩,⟨Z1400,(R (R Z5806 u63 63) u127 127),Z1400,Z1400⟩,⟨Z2247,(R (R Z6788 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3317,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z158,Z3595,(R Z7705 u104 104),Z158⟩,⟨(R Z958 u17 17),Z5259,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1527 93),(R Z6202 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6955,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z294,Z3875,(R Z7806 u104 104),Z294⟩,⟨(R u88 Z1124 88),(R (R Z5424 u42 42) u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1821,Z6388,Z1821,Z1821⟩,⟨(R Z2680 u124 124),Z7245,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z486,Z4872,Z486,Z486⟩,⟨Z1315,(R (R (R (R Z5637 u42 42) u63 63) u106 106) u127 127),Z1315,Z1315⟩,⟨(R (R u103 Z2026 103) u104 104),Z6644,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2933 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z594,Z5062,Z594,Z594⟩,⟨Z1418,Z5966,Z1418,Z1418⟩,⟨(R Z2293 u124 124),Z6813,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3359,Z7497,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3434,Z7535,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5127,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,Z6018,Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6851,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z183,Z3651,(R Z7731 u64 64),Z183⟩,⟨Z1005,Z5316,Z1005,Z1005⟩,⟨(R (R Z1627 u16 16) u24 24),Z6284,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2554 113),(R Z7030 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z4769,Z7849,Z334⟩,⟨(R u88 Z1180 88),(R (R Z5474 u42 42) u106 106),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1848,Z6510,Z1848,Z1848⟩,⟨Z2773,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z533,Z4942,Z533,Z533⟩,⟨Z1351,(R (R Z5710 u42 42) u106 106),Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z6720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7448 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z7564,(R u65 Z68 65)⟩,⟨(R Z747 u16 16),(R (R Z5182 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R Z6070 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),(R Z6877 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7756,(R u65 Z232 65)⟩,⟨Z1029,Z5354,Z1029,Z1029⟩,⟨(R Z1735 u33 33),(R (R Z6322 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2603 113),Z7092,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4806 u42 42) u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u88 Z1235 88),(R (R Z5541 u63 63) u127 127),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u109 Z1906 109),Z6556,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2829 103),(R Z7319 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,Z4980,Z551,Z551⟩,⟨Z1380,(R (R Z5768 u42 42) u106 106),Z1380,Z1380⟩,⟨Z2223,Z6770,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7688,(R u65 Z116 65)⟩,⟨Z923,Z5226,Z923,Z923⟩,⟨(R u93 Z1499 93),Z6142,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2482 u104 104),(R (R Z6939 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z282,Z3825,Z7782,Z282⟩,⟨(R u93 Z1088 93),Z5384,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1789 u33 33),Z6358,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u60 Z2648 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4848 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1251 88),Z5598,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z1970,(R Z6606 u104 104),Z1970,Z1970⟩,⟨(R u88 Z2875 88),(R (R Z7404 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z573,Z5025,Z573,Z573⟩,⟨Z1406,(R (R (R (R Z5846 u42 42) u63 63) u106 106) u127 127),Z1406,Z1406⟩,⟨(R u60 Z2252 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3321,(R (R Z7483 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z162,Z3616,(R Z7710 u104 104),Z162⟩,⟨Z967,Z5268,Z967,Z967⟩,⟨(R u93 Z1532 93),Z6216,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,Z6964,Z2522,Z2522⟩⟩,⟨⟨Z298,Z3879,(R (R Z7814 u64 64) u104 104),Z298⟩,⟨(R u88 Z1134 88),(R (R Z5436 u42 42) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R Z7257 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,(R (R (R (R Z4888 u42 42) u63 63) u106 106) u127 127),Z497,Z497⟩,⟨Z1327,Z5654,Z1327,Z1327⟩,⟨Z2041,Z6664,Z2041,Z2041⟩,⟨Z2946,(R (R Z7421 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z601,Z5073,Z601,Z601⟩,⟨(R u60 Z1422 60),Z5974,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2301 45),Z6830,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3378,Z7512,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3394,Z7518,(R u1 Z9 1)⟩,⟨(R Z612 u80 80),(R (R Z5087 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1427,Z5988,Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6837,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z167,Z3632,Z7715,Z167⟩,⟨(R Z986 u81 81),Z5279,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1556 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6987,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,(R (R Z4744 u42 42) u106 106),(R Z7822 u64 64),Z308⟩,⟨Z1148,(R (R Z5447 u42 42) u106 106),Z1148,Z1148⟩,⟨Z1830,Z6428,Z1830,Z1830⟩,⟨Z2734,(R Z7269 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z508 u106 106),Z4905,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1337,Z5666,Z1337,Z1337⟩,⟨Z2046,Z6676,Z2046,Z2046⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7437 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3455,Z7547,(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R (R Z5141 u42 42) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1453,(R Z6028 u64 64),Z1453,Z1453⟩,⟨(R u45 Z2333 45),(R Z6858 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z188,Z3691,(R Z7740 u64 64),Z188⟩,⟨Z1017,Z5330,Z1017,Z1017⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6298 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4783 u63 63) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1190,(R (R Z5490 u42 42) u106 106),Z1190,Z1190⟩,⟨Z1859,Z6524,Z1859,Z1859⟩,⟨(R Z2784 u126 126),(R (R Z7304 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z538,(R (R Z4951 u63 63) u127 127),Z538,Z538⟩,⟨Z1356,Z5721,Z1356,Z1356⟩,⟨Z2194,Z6726,Z2194,Z2194⟩,⟨(R u60 Z3060 60),(R (R Z7454 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,Z7586,(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z5199,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1487 93),Z6092,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6911,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z256,Z3793,Z7766,Z256⟩,⟨(R u88 Z1034 88),(R (R Z5366 u42 42) u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1754,(R (R Z6332 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2614 113),Z7182,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4822,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1240 88),Z5554,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1935,(R Z6572 u104 104),Z1935,Z1935⟩,⟨Z2843,(R Z7369 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z558,Z4997,Z558,Z558⟩,⟨Z1390,(R (R Z5778 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2236,(R (R Z6780 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3310,(R (R Z7470 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7694,(R u65 Z127 65)⟩,⟨(R Z932 u81 81),(R (R Z5240 u42 42) u106 106),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6168 u64 64),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z287,Z3860,(R Z7797 u104 104),Z287⟩,⟨Z1113,(R (R Z5399 u42 42) u106 106),Z1113,Z1113⟩,⟨(R u103 Z1808 103),Z6368,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2670,Z7208,Z2670,Z2670⟩⟩,⟨⟨Z465,(R (R Z4858 u63 63) u127 127),Z465,Z465⟩,⟨(R u93 Z1281 93),Z5613,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1976 u104 104),(R (R Z6626 u64 64) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2887 u104 104),(R (R Z7409 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z581,(R (R (R (R Z5041 u42 42) u63 63) u106 106) u127 127),Z581,Z581⟩,⟨Z1411,Z5874,Z1411,Z1411⟩,⟨Z2273,Z6801,Z2273,Z2273⟩,⟨Z3333,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7522,(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z5098,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1431 60),(R Z6000 u104 104),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2319 109),Z6842,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z175,Z3639,Z7720,Z175⟩,⟨Z992,(R (R Z5292 u42 42) u106 106),Z992,Z992⟩,⟨(R u93 Z1580 93),Z6244,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6994,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4751,Z7834,(R Z323 u39 39)⟩,⟨(R Z1171 u24 24),(R (R Z5457 u42 42) u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1834,Z6440,Z1834,Z1834⟩,⟨Z2750,Z7280,Z2750,Z2750⟩⟩,⟨⟨Z512,Z4928,Z512,Z512⟩,⟨Z1344,(R (R Z5679 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,⟨Z2999,(R (R Z7441 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,Z7553,(R u1 Z45 1)⟩,⟨(R Z719 u80 80),(R (R Z5158 u42 42) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z6042 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2357 109),Z6863,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z192,Z3733,(R Z7745 u104 104),Z192⟩,⟨(R u88 Z1022 88),Z5340,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1645,(R (R Z6308 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u49 Z2586 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4792 u42 42) u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1228 88),(R (R Z5505 u63 63) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1866 u104 104),(R Z6538 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2791,Z7309,Z2791,Z2791⟩⟩,⟨⟨Z543,Z4960,Z543,Z543⟩,⟨Z1360,(R (R (R (R Z5737 u42 42) u63 63) u106 106) u127 127),Z1360,Z1360⟩,⟨Z2209,Z6755,Z2209,Z2209⟩,⟨(R u60 Z3067 60),(R (R Z7458 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3508,(R (R Z7611 u64 64) u104 104),(R u1 Z99 1)⟩,⟨Z894,(R (R Z5207 u63 63) u127 127),Z894,Z894⟩,⟨(R u93 Z1491 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),Z6927,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z267,Z3800,(R Z7773 u104 104),Z267⟩,⟨(R u29 Z1051 29),Z5373,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1761 u97 97),(R (R Z6341 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2626,(R (R Z7192 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z406,(R (R Z4831 u42 42) u106 106),Z406,Z406⟩,⟨(R u88 Z1244 88),(R (R Z5576 u63 63) u127 127),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z1943,Z6584,Z1943,Z1943⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7387 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z562,Z5007,Z562,Z562⟩,⟨Z1394,(R (R (R (R Z5801 u42 42) u63 63) u106 106) u127 127),Z1394,Z1394⟩,⟨Z2240,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7474 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z7699,Z139⟩,⟨Z941,Z5253,Z941,Z941⟩,⟨(R u29 Z1508 29),Z6184,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),Z6950,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3868,(R (R Z7802 u64 64) u104 104),Z291⟩,⟨(R Z1119 u24 24),(R (R Z5411 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,Z6380,Z1818,Z1818⟩,⟨Z2677,Z7239,Z2677,Z2677⟩⟩,⟨⟨(R Z482 u42 42),Z4864,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u93 Z1293 93),(R (R Z5624 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),Z6636,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5053 u63 63) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1415,Z5958,Z1415,Z1415⟩,⟨(R (R Z2289 u106 106) u124 124),Z6809,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3351,Z7494,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3427,Z7532,(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5118,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z6008,Z1440,Z1440⟩,⟨(R u109 Z2323 109),(R Z6848 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z179,Z3645,(R Z7726 u64 64),Z179⟩,⟨Z999,(R (R Z5306 u63 63) u127 127),Z999,Z999⟩,⟨(R u93 Z1591 93),Z6266,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2551 113),(R Z7010 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4757,(R Z7841 u64 64),(R u103 Z330 103)⟩,⟨(R u88 Z1177 88),(R (R Z5466 u42 42) u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1838,Z6500,Z1838,Z1838⟩,⟨Z2764,(R (R Z7296 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z520,Z4939,Z520,Z520⟩,⟨Z1348,(R (R Z5701 u63 63) u127 127),Z1348,Z1348⟩,⟨(R Z2055 u39 39),(R Z6708 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7558,(R u65 Z65 65)⟩,⟨Z724,(R (R Z5173 u42 42) u106 106),Z724,Z724⟩,⟨(R u29 Z1468 29),Z6062,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6871,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z221 65),Z3760,Z7749,(R u65 Z221 65)⟩,⟨(R u88 Z1026 88),(R (R Z5351 u63 63) u127 127),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1712,(R (R Z6316 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z7086,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z357,Z4800,Z357,Z357⟩,⟨(R u88 Z1232 88),Z5533,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R u103 Z2816 103),Z7314,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z547,Z4974,Z547,Z547⟩,⟨Z1369,(R (R Z5749 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2219,(R (R Z6764 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3528,Z7620,(R u1 Z103 1)⟩,⟨(R Z907 u17 17),Z5218,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1495 93),Z6130,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6936 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z276,Z3820,Z7777,Z276⟩,⟨(R u93 Z1076 93),Z5378,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u60 Z2645 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4839,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1248 88),Z5588,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1967,(R Z6598 u64 64),Z1967,Z1967⟩,⟨(R u88 Z2870 88),(R (R Z7401 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z567,Z5015,Z567,Z567⟩,⟨Z1401,(R (R Z5813 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u60 Z2248 60),(R (R Z6789 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3318,(R (R Z7480 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3613,(R Z7706 u104 104),Z159⟩,⟨(R Z959 u17 17),(R (R Z5261 u42 42) u106 106),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1528 93),(R Z6204 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6957,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z295,Z3876,(R (R Z7807 u64 64) u104 104),Z295⟩,⟨(R u88 Z1125 88),(R (R Z5430 u63 63) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1822,Z6392,Z1822,Z1822⟩,⟨Z2681,Z7248,Z2681,Z2681⟩⟩,⟨⟨Z488,(R (R Z4875 u63 63) u127 127),Z488,Z488⟩,⟨Z1321,(R (R Z5642 u63 63) u127 127),Z1321,Z1321⟩,⟨(R (R u103 Z2027 103) u104 104),Z6648,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z595,Z5064,Z595,Z595⟩,⟨Z1419,Z5968,Z1419,Z1419⟩,⟨(R (R Z2294 u106 106) u124 124),Z6815,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3436,Z7536,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5129,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z6020,Z1445,Z1445⟩,⟨(R u109 Z2328 109),Z6853,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z184,Z3672,(R Z7732 u64 64),Z184⟩,⟨Z1009,Z5318,Z1009,Z1009⟩,⟨(R (R Z1628 u24 24) u64 64),Z6286,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4773,(R Z7852 u64 64),(R u103 Z335 103)⟩,⟨(R u88 Z1181 88),Z5475,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1852,Z6512,Z1852,Z1852⟩,⟨Z2776,(R (R Z7300 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z534,(R (R Z4945 u42 42) u106 106),Z534,Z534⟩,⟨Z1352,Z5711,Z1352,Z1352⟩,⟨(R u109 Z2128 109),Z6721,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3051 u127 127),(R (R Z7450 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z7566 u64 64),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),(R (R Z5189 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6074,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z6881,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7758 u64 64),(R u65 Z233 65)⟩,⟨Z1030,Z5358,Z1030,Z1030⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z6324 u16 16) u80 80),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2604 113),Z7134,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4809,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u88 Z1236 88),(R (R Z5544 u42 42) u106 106),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6558,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),Z7323,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z554,Z4981,Z554,Z554⟩,⟨Z1381,(R (R Z5770 u42 42) u106 106),Z1381,Z1381⟩,⟨Z2224,(R Z6771 u104 104),Z2224,Z2224⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7466 u16 16) u80 80) u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R Z7689 u104 104),(R u65 Z117 65)⟩,⟨Z926,(R (R Z5228 u42 42) u106 106),Z926,Z926⟩,⟨Z1500,Z6146,Z1500,Z1500⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6940 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z283,Z3827,Z7784,Z283⟩,⟨(R Z1091 u81 81),Z5385,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6360,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2651,(R (R Z7200 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z447 65),Z4850,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1252 88),(R (R Z5601 u42 42) u106 106),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R Z1971 u104 104),(R Z6608 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2877,(R (R Z7405 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z574,(R (R Z5028 u63 63) u127 127),Z574,Z574⟩,⟨Z1407,(R (R (R (R Z5849 u42 42) u63 63) u106 106) u127 127),Z1407,Z1407⟩,⟨(R u60 Z2259 60),Z6793,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3323,(R (R Z7484 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z163,Z3617,(R (R Z7711 u64 64) u104 104),Z163⟩,⟨Z979,(R (R Z5270 u42 42) u106 106),Z979,Z979⟩,⟨(R u93 Z1534 93),Z6224,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6982,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z299,Z3881,(R (R Z7816 u64 64) u104 104),Z299⟩,⟨(R u88 Z1135 88),Z5439,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1826,Z6412,Z1826,Z1826⟩,⟨(R u113 Z2719 113),Z7259,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z499,Z4889,Z499,Z499⟩,⟨Z1329,(R (R Z5656 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2042,Z6666,Z2042,Z2042⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z605,Z5078,Z605,Z605⟩,⟨(R u60 Z1423 60),Z5976,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),(R Z6831 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37905 ok37905)
