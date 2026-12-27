import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s39612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136905775456441) (lf 16845537300) (lf 57349)) (node (lf 127555698213028) (lf 16107462768) (lf 107764488110136) (lf 127555698213028)) (node (lf 48933703852041) (lf 10469621788) (lf 48933703852041) (lf 48933703852041)) (node (lf 106994141370981130044981282) (lf 1008901980485681198) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13355901063) (lf 3293461) (lf 16845930564) (lf 13355901063)) (node (lf 3691405331) (lf 864785697394393132) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 12214452278) (lf 62128917192783) (lf 62128917192783)) (node (lf 13282196226605860044900) (lf 9150485880549023481910) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 46732801187861) (lf 3342663) (lf 78074452492296) (lf 46732801187861)) (node (lf 1515577) (lf 900827140072210486) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 8855220867485170778140) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192058031) (lf 1135023662652096588) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12819095703) (lf 3449251) (lf 135249326424076) (lf 12819095703)) (node (lf 12819226783) (lf 139651063988300) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 9371909846634584522782) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 1130494775330652172) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1597575) (lf 2072827) (lf 1062939682415673380) (lf 1597575)) (node (lf 7315234859) (lf 878296495806578716) (lf 108864805060676) (lf 7315234859)) (node (lf 114912455598217) (lf 116558836432926) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 9298239972726016966702) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3490079) (lf 13288562758) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 878300895061114926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430984) (lf 138551351017536) (lf 131956429430984) (lf 131956429430984)) (node (lf 136905372803273) (lf 9371954895824997842998) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 954862087049461892) (lf 3539285) (lf 8707800026287440527368) (lf 954862087049461892)) (node (lf 16711688377) (lf 1144021519950659638) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571222) (lf 1008892084881031196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7584194665) (lf 1144031961552699470) (lf 7584194665) (lf 7584194665))) (node (node (lf 352291) (lf 3506559) (lf 130851414065166) (lf 352291)) (node (lf 1728707) (lf 963886874261880899) (lf 1728707) (lf 1728707)) (node (lf 8389369885) (lf 9371756731943835041836) (lf 8389369885) (lf 8389369885)) (node (lf 69826975031351) (lf 1130534357749841932) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630683653) (lf 14093884496544902398014) (lf 1130534359494672422) (lf 4630683653)) (node (lf 3154468903) (lf 1135014318951071772) (lf 114362497499206) (lf 3154468903)) (node (lf 128656485138570) (lf 131952938975276) (lf 128656485138570) (lf 128656485138570)) (node (lf 16443613413) (lf 9371810779537410097204) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301854223) (lf 3457325) (lf 1130533263338471512) (lf 5301854223)) (node (lf 1098979476296319124) (lf 1080971124630487086) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327403610133) (lf 17046683724) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727060930637) (lf 9298113881832055013440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 3440993) (lf 8707601870102859120652) (lf 118209782210711)) (node (lf 2056371) (lf 1135012667535679552) (lf 2056371) (lf 2056371)) (node (lf 12691900403601495457864) (lf 8264916051025648255006) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16443662515) (lf 9150666047623862812768) (lf 16443662515) (lf 16443662515))) (node (node (lf 15369412773) (lf 12080930868) (lf 9076536757075279380502) (lf 15369412773)) (node (lf 1630279) (lf 1117010368419266646) (lf 1630279) (lf 1630279)) (node (lf 8523604047) (lf 8855446056262632734764) (lf 8523604047) (lf 8523604047)) (node (lf 140204310421719) (lf 1130504671069667342) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 936856485035114564) (lf 2617319431)) (node (lf 1071961176664260750) (lf 107212987547678) (lf 127557845188696) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 139649654702126) (lf 61028331806735) (lf 61028331806735)) (node (lf 7986798631) (lf 9371909858729212428340) (lf 7986798631) (lf 7986798631))) (node (node (lf 106505) (lf 3350935) (lf 15838961772) (lf 106505)) (node (lf 105015777091751) (lf 954862082686738484) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 136353804124246) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135037413930598572) (lf 9298113886230101524552) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478020865789331144716) (lf 3244397) (lf 7674737324360576057356) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 13086867532) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 8264961087021922041886) (lf 778333) (lf 778333)) (node (lf 139104933028083) (lf 1130522262853320712) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15503515783) (lf 1597516) (lf 108862657576996) (lf 15503515783)) (node (lf 48933166964805) (lf 1135043453861691459) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098192) (lf 9150404811357684154414) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66528440295513) (lf 1130537656418992142) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 548871) (lf 136905641107641) (lf 1130512368188047382) (lf 548871)) (node (lf 127555698196616) (lf 16644333688) (lf 8707800052675719594040) (lf 127555698196616)) (node (lf 114912455614661) (lf 131951865233436) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 1135002771931119662) (lf 1876163) (lf 1876163))) (node (node (lf 1188989884648439812) (lf 3293463) (lf 972886381565771846) (lf 1188989884648439812)) (node (lf 12282388627) (lf 94568939356204) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 131953610063926) (lf 62127843418185) (lf 62127843418185)) (node (lf 13282196226605860028488) (lf 963870381587398710) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 83418980840616371454885892) (lf 3440973) (lf 81372987424776) (lf 83418980840616371454885892)) (node (lf 66524816023605) (lf 107214598160438) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151126) (lf 8264961085922410414108) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788374758) (lf 1117010363385823308) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12953313437) (lf 3375485) (lf 7674593210272011567118) (lf 12953313437)) (node (lf 4362575929) (lf 117653516173379) (lf 4362575929) (lf 4362575929)) (node (lf 1663131) (lf 6641611587432091074604) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 1130511268005314572) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335443) (lf 2072701) (lf 16845668388) (lf 1335443)) (node (lf 59926403915789) (lf 878307490923020316) (lf 8781587035567761784900) (lf 59926403915789)) (node (lf 128107668971721) (lf 136350046027806) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258181) (lf 7379517383576880857140) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3227941) (lf 1130522267685158992) (lf 42334217805837)) (node (lf 101716973740197) (lf 900827139535339566) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309199059) (lf 116561655005256) (lf 16309199059) (lf 16309199059)) (node (lf 9150666052579048063176) (lf 105558351380544) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 47830836371463) (lf 3490135) (lf 134149546344456) (lf 47830836371463)) (node (lf 499739) (lf 105558351306816) (lf 499739) (lf 499739)) (node (lf 1777753) (lf 1008892084881047580) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 1144052852273938510) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 10469531676) (lf 7305793440084505690132) (lf 1400995)) (node (lf 46734412128261) (lf 1080980471888609364) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353237) (lf 7379562415175108132908) (lf 16980353237) (lf 16980353237)) (node (lf 113038991888536552793096246) (lf 1130538755796418572) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 11074084997) (lf 1148555360443678942) (lf 1130511270958104632) (lf 11074084997)) (node (lf 7449468967) (lf 878296495940796446) (lf 8707836094666878156880) (lf 7449468967)) (node (lf 59928551710733) (lf 98967723868206) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547813) (lf 8855337974269622157364) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3391797) (lf 14496235547) (lf 96217938911367)) (node (lf 31339772698647) (lf 1135014320159031342) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 16107044942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 110016382146554406048989228) (lf 9371954901322555981888) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851410) (lf 3539297) (lf 7674593209172499939340) (lf 963870386419851410)) (node (lf 1126004372394033306) (lf 109956397858883) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709622509769) (lf 7379481342685233922078) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 698134917183275016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526040113556504708) (lf 12214362166) (lf 108861718052886) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1144031961552699459) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114603743) (lf 9372062976718496792620) (lf 17114603743) (lf 17114603743)) (node (lf 140204310192311) (lf 891797947900542990) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 1130522266879852612) (lf 4764852231)) (node (lf 385069) (lf 1008895937332641822) (lf 134155988795496) (lf 385069)) (node (lf 100949364644900102929465414) (lf 12080218164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257863) (lf 9150666023434607001652) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080049508360) (lf 3506497) (lf 16846274670) (lf 1225023080049508360)) (node (lf 135802102669463) (lf 963877534721294388) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 136354475212896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574767) (lf 9150666034429723279432) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85837127663780156267462668) (lf 3285391) (lf 108861046964236) (lf 85837127663780156267462668)) (node (lf 4228309023) (lf 123156241842252) (lf 4228309023) (lf 4228309023)) (node (lf 778315) (lf 963857187447865374) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 1071941932593037320) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8486322024707295297670) (lf 1597518) (lf 101166210285606) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1144050657881211000) (lf 57729796874311) (lf 57729796874311)) (node (lf 123709890961617) (lf 7822284274044454305838) (lf 123709890961617) (lf 123709890961617)) (node (lf 66528306077753) (lf 16845488142) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1106053) (lf 1121531563521802424) (lf 1130533258909286422) (lf 1106053)) (node (lf 11745468587) (lf 16912449603) (lf 127555697705016) (lf 11745468587)) (node (lf 119311039013063) (lf 94568603549726) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892547) (lf 9298113871936450363438) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3440925) (lf 1062958374113345606) (lf 1006739467)) (node (lf 1482805) (lf 1080958479508570156) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 109964048269376) (lf 7583965261) (lf 7583965261)) (node (lf 136904835915977) (lf 1116992771199713334) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117110136283283) (lf 3359055) (lf 7674674271766769500168) (lf 117110136283283)) (node (lf 12416639157) (lf 1008906383028650038) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881991) (lf 864776895597117468) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144046262788341934) (lf 1117015860944044108) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12886196380) (lf 3473789) (lf 7674728318260832927758) (lf 12886196380)) (node (lf 1597507) (lf 131954482479182) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 7895990184446622285868) (lf 6510321741) (lf 6510321741)) (node (lf 66528440377399) (lf 1130517865075179532) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 872488965) (lf 14020088513050138345532) (lf 1130512369261789222) (lf 872488965)) (node (lf 130303739125901) (lf 85767142006812) (lf 127556503011396) (lf 130303739125901)) (node (lf 8560262142083443769540) (lf 98967589650476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 8264961099116549947444) (lf 7315693605) (lf 7315693605))) (node (node (lf 85771370446980) (lf 3162407) (lf 1130534362313244752) (lf 85771370446980)) (node (lf 134702322573477) (lf 107214061289518) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 139651399532616) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906726091) (lf 1116998268757835840) (lf 15906726091) (lf 15906726091))) (node (node (lf 10256777031044682629126) (lf 3391835) (lf 7305550241306580729868) (lf 10256777031044682629126)) (node (lf 417835) (lf 963875879145463872) (lf 417835) (lf 417835)) (node (lf 53332287348809) (lf 9371954881531346681884) (lf 53332287348809) (lf 53332287348809)) (node (lf 1085498367919587536) (lf 9372062998708729348180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10773348927599370608674) (lf 13087522846) (lf 8707800032884510294036) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 1135023665269669972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 9298059827641410191404) (lf 1826911) (lf 1826911)) (node (lf 136905775538391) (lf 698139315632504846) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13221601413) (lf 9408965512754617893054) (lf 1130531062167699512) (lf 13221601413)) (node (lf 61026049810471) (lf 819744752982736926) (lf 8781695128555888640080) (lf 61026049810471)) (node (lf 59928551661581) (lf 11677564974) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944167) (lf 1135006070465986612) (lf 7449944167) (lf 7449944167))) (node (node (lf 95668115988618) (lf 3424567) (lf 1062977065811017832) (lf 95668115988618)) (node (lf 65424633258007) (lf 819754092724666420) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530389) (lf 117661971955796) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104396091621) (lf 9372081002112122585152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1269787) (lf 3260771) (lf 7674674273965792755724) (lf 1269787)) (node (lf 4094074925) (lf 1117002669690388552) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930389) (lf 8855220868584682405918) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329415221) (lf 738675560167014408) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10847144907794593103878) (lf 12885450816) (lf 9076897045045469675542) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 1135030259721961539) (lf 127008023044231) (lf 127008023044231)) (node (lf 17114587295) (lf 8264952088618760306734) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968232630) (lf 972862741193359374) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 1130533261996294212) (lf 9597689991)) (node (lf 925743) (lf 1134993975838007326) (lf 925743) (lf 925743)) (node (lf 100949364644900102929432590) (lf 123157382692916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911015) (lf 864791189114060854) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 3195205) (lf 16510050422) (lf 12013707411)) (node (lf 135802505322663) (lf 1116999922052169780) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 138554572243056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 61030076637231) (lf 116553870327884) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 990878240020267148) (lf 3342709) (lf 8781587004781436207116) (lf 990878240020267148)) (node (lf 8523341855) (lf 131954482479180) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 1080950779504345118) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 16845438984) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416508041) (lf 14362632278) (lf 8707800042780114944038) (lf 12416508041)) (node (lf 57729259986953) (lf 86871887822876) (lf 57729259986953) (lf 57729259986953)) (node (lf 1013431976714764496) (lf 9371810776238875213870) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 13872496543863466033208) (lf 1130494775867523092) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 1597573) (lf 1024123) (lf 16845553686) (lf 1597573)) (node (lf 15772016811) (lf 17047249022) (lf 135252279214136) (lf 15772016811)) (node (lf 119310502125705) (lf 105563719991326) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925283) (lf 9150593962542034059310) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3359007) (lf 1130537660177088582) (lf 13624254603)) (node (lf 64325255864357) (lf 1144008871808360492) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430984) (lf 117660629778496) (lf 131956429430984) (lf 131956429430984)) (node (lf 132506789388489) (lf 9298122883533751631926) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283269) (lf 3375445) (lf 7674737322161552801800) (lf 117110136283269)) (node (lf 16711622839) (lf 1116999922186387510) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415255) (lf 9298023790048298139676) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584211053) (lf 1117009263874179150) (lf 7584211053) (lf 7584211053))) (node (node (lf 15033958556) (lf 3383707) (lf 8781587005880947834894) (lf 15033958556)) (node (lf 680003) (lf 138551552344142) (lf 680003) (lf 680003)) (node (lf 8389369941) (lf 810742496027377708) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260759) (lf 1130531059214909452) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1409392645) (lf 139105000063196) (lf 1130531060959739942) (lf 1409392645)) (node (lf 129753983303820) (lf 1080971123422527516) (lf 135253084520516) (lf 129753983303820)) (node (lf 8560262142083443769480) (lf 11543363628) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 864790089736650804) (lf 15906709733) (lf 15906709733))) (node (node (lf 94568470126724) (lf 3326247) (lf 13959913552) (lf 94568470126724)) (node (lf 134702591025301) (lf 1008901980485607470) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135158293) (lf 15033172044) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224444023324234301610) (lf 1116998268757852224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488019) (lf 3539291) (lf 78074720927756) (lf 100615985488019)) (node (lf 1564827) (lf 1008913531800387648) (lf 1564827) (lf 1564827)) (node (lf 66526963769429) (lf 9372080982320913285148) (lf 66526963769429) (lf 66526963769429)) (node (lf 1990771) (lf 9298167937122211463254) (lf 1990771) (lf 1990771))) (node (node (lf 12148121765) (lf 11677319203) (lf 134150351650836) (lf 12148121765)) (node (lf 954873085387358340) (lf 1008923970718318659) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6510338079) (lf 8265105209906579554348) (lf 6510338079) (lf 6510338079)) (node (lf 140204444672183) (lf 738675560569667598) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 7231862348606289805445) (lf 3260675) (lf 1130538758749208632) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 900806791725080606) (lf 9076870055333542608976) (lf 131403384938639)) (node (lf 100344827939109294114947084) (lf 123156980039726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986864231) (lf 1116991671688085556) (lf 7986864231) (lf 7986864231))) (node (node (lf 122893) (lf 3359035) (lf 16846225512) (lf 122893)) (node (lf 93696104730989123407855638) (lf 900827139937992756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 138552693194836) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135039063399416036) (lf 1080973869248528456) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1302683) (lf 3211625) (lf 7969876222341210996748) (lf 1302683)) (node (lf 8389107757) (lf 1144024267454660680) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454570708) (lf 810734799580200990) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329300533) (lf 891797947497889800) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745419399) (lf 13423370312) (lf 101166076067876) (lf 11745419399)) (node (lf 8486466154191170060422) (lf 1135039055815114819) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 7379517380278345973806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2039929) (lf 1062934733740933134) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 1130538759554515012) (lf 10134610055)) (node (lf 925761) (lf 783720904101576748) (lf 925761) (lf 925761)) (node (lf 53331750412365) (lf 139650057355316) (lf 53331750412365) (lf 53331750412365)) (node (lf 9076870068535266164902) (lf 9298023804341949300790) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161436819) (lf 3162439) (lf 7969624018563054534664) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 1144021519816441908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 139654889193596) (lf 65426915254343) (lf 65426915254343)) (node (lf 110620845065368920025317422) (lf 136347495546956) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777399830) (lf 3277175) (lf 118756651761676) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 138546787221571) (lf 17114341567) (lf 17114341567)) (node (lf 1827027) (lf 8265105202209998159902) (lf 1827027) (lf 1827027)) (node (lf 139104664461525) (lf 698140415009931276) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15637880997) (lf 15033720928) (lf 127554489745446) (lf 15637880997)) (node (lf 57730333745221) (lf 100066027552796) (lf 57730333745221) (lf 57730333745221)) (node (lf 942183) (lf 9298059828740921819182) (lf 942183) (lf 942183)) (node (lf 136905775554793) (lf 1130512368053829652) (lf 136905775554793) (lf 136905775554793)))))) (node (node (node (node (node (lf 155653) (lf 136905775325369) (lf 1130494776001740822) (lf 155653)) (node (lf 127554490237064) (lf 16107044931) (lf 108863999754296) (lf 127554490237064)) (node (lf 57729796874249) (lf 116558702215196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 1135002771931103278) (lf 1892581) (lf 1892581))) (node (node (lf 13356032135) (lf 3162391) (lf 936857584546742342) (lf 13356032135)) (node (lf 12282405043) (lf 878307491996762156) (lf 12282405043) (lf 12282405043)) (node (lf 6510223439) (lf 116560447045686) (lf 6510223439) (lf 6510223439)) (node (lf 13282160193960349040712) (lf 9298059833138968330294) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10182836931262867980292) (lf 3424585) (lf 7231790284410349322248) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 100066497495094) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 8264952078723155656732) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735727) (lf 1144030862041055308) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095695) (lf 3506553) (lf 9076473702282449567758) (lf 12819095695)) (node (lf 17114325167) (lf 116553870327875) (lf 17114325167) (lf 17114325167)) (node (lf 2056403) (lf 9372026940224896368670) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 828747552983023628) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1204363) (lf 2089211) (lf 1130533259848810532) (lf 1204363)) (node (lf 3020201997) (lf 878297595318222876) (lf 7969930296323065118788) (lf 3020201997)) (node (lf 128107668906181) (lf 117658348077086) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 9372026949020989390894) (lf 1876069) (lf 1876069))) (node (node (lf 3020136461) (lf 3522847) (lf 16845946950) (lf 3020136461)) (node (lf 93091568025198314593337364) (lf 864786796906020910) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 139650862661696) (lf 1728595) (lf 1728595)) (node (lf 16712081641) (lf 9150666024534118629430) (lf 16712081641) (lf 16712081641))) (node (node (lf 954862087519248516) (lf 3359063) (lf 114358336749576) (lf 954862087519248516)) (node (lf 1116998273120780468) (lf 900827140743299136) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076770979996205891734) (lf 1116978477548535836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584161873) (lf 1080987063388209230) (lf 7584161873) (lf 7584161873))) (node (node (lf 417827) (lf 3539327) (lf 134149948997646) (lf 417827)) (node (lf 1613893) (lf 1008922871206674499) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 7379517379178834346028) (lf 15101305045) (lf 15101305045)) (node (lf 113039213253971786519593046) (lf 1098963530625744908) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 4630814725) (lf 14093884496544365527102) (lf 1130537658029604902) (lf 4630814725)) (node (lf 7449468971) (lf 1144000075715338268) (lf 118760544075846) (lf 7449468971)) (node (lf 44535388921925) (lf 136350985551916) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676933) (lf 900818886755680308) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301985295) (lf 3359023) (lf 1130534362850115672) (lf 5301985295)) (node (lf 1098977826827436180) (lf 1116999921649516590) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327672045637) (lf 14227767374) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727060930605) (lf 9371900858127027437632) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 3473761) (lf 90169349013516) (lf 118209782145159)) (node (lf 1400987) (lf 1135014321366990912) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 9371720695450234617886) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 9298276037806919712880) (lf 16577880275) (lf 16577880275))) (node (node (lf 15369281669) (lf 12080144436) (lf 7305739397988488773654) (lf 15369281669)) (node (lf 47834058006599) (lf 1135024764781297750) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 9150593961442522431532) (lf 6375989279) (lf 6375989279)) (node (lf 140204310421687) (lf 882790748645785614) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 1130517868833275972) (lf 4764803079)) (node (lf 1071961176664227982) (lf 954870333990141982) (lf 130856380121176) (lf 1071961176664227982)) (node (lf 61028197556295) (lf 100067638165556) (lf 61028197556295) (lf 61028197556295)) (node (lf 6912794663) (lf 9150593965840568942644) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435924489) (lf 3375425) (lf 16846258284) (lf 5435924489)) (node (lf 135802505339063) (lf 954870335466537012) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206597) (lf 138552827412566) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135039063399366828) (lf 9150548940839411433544) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10478164980977407000588) (lf 3309933) (lf 7969885229540465754124) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 116553870311491) (lf 4362592287) (lf 4362592287)) (node (lf 761939) (lf 9150404802561591132190) (lf 761939) (lf 761939)) (node (lf 136905641320661) (lf 1044920334828765192) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100617059360903) (lf 639011) (lf 114360215797796) (lf 100617059360903)) (node (lf 57729259987013) (lf 1135043458626453624) (lf 57729259987013) (lf 57729259987013)) (node (lf 123710025179345) (lf 9371765740242601426990) (lf 123710025179345) (lf 123710025179345)) (node (lf 66528440295481) (lf 1130538755930636302) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 155659) (lf 136904835801273) (lf 1130517865746268182) (lf 155659)) (node (lf 1400875) (lf 16643981379) (lf 8781587028970692018232) (lf 1400875)) (node (lf 119310502125765) (lf 136349911810076) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876131) (lf 1144009971320078382) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 3326231) (lf 1130522267014070342) (lf 13490004103)) (node (lf 16308953267) (lf 107213927055404) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 136351656640566) (lf 5436448841) (lf 5436448841)) (node (lf 136905372803303) (lf 1008906378532192310) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981059645553156100) (lf 3457357) (lf 82472499068936) (lf 10182981059645553156100)) (node (lf 1405189058262908980) (lf 954863182198366262) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 119311441748167) (lf 9150404801462079504412) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 1135024762163740748) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15100797085) (lf 3391869) (lf 91268994875406) (lf 15100797085)) (node (lf 1441187619047702584) (lf 117660831105102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 7084333445201925619756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 891797947766325260) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1597587) (lf 14020088513050675347548) (lf 1130504672680280102) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 900827138327379996) (lf 114362363281476) (lf 90673421238057828838834188)) (node (lf 119311039013001) (lf 138549069316126) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258149) (lf 819754093328646196) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3260709) (lf 1044949473161969744) (lf 95118293049483)) (node (lf 101716973740181) (lf 95668450983982) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 117661166649416) (lf 14295916691) (lf 14295916691)) (node (lf 7449976939) (lf 954868679756578880) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832447049751) (lf 3539287) (lf 5534662810227242549260) (lf 47832447049751)) (node (lf 1007677) (lf 107215269249088) (lf 1007677) (lf 1007677)) (node (lf 53332287348821) (lf 8265096193911231774748) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057856721) (lf 9371909876321398472788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1466531) (lf 13087506460) (lf 7674728321559367811092) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 1117009266760155220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832803997) (lf 900814488574951468) (lf 14832803997) (lf 14832803997)) (node (lf 113039213253971785714155574) (lf 10403020812) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 13221568645) (lf 1148555360443678910) (lf 1130512370469748792) (lf 13221568645)) (node (lf 4228243471) (lf 783713201077731358) (lf 8781623070961850581072) (lf 4228243471)) (node (lf 59928820162629) (lf 100067235512366) (lf 59928820162629) (lf 59928820162629)) (node (lf 15369543845) (lf 9150485879449511854132) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3424565) (lf 14496784472) (lf 783713206178758790)) (node (lf 65424767508519) (lf 1144009973803499566) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 16643981390) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091627) (lf 9150666030031676768320) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963870385950048390) (lf 3162467) (lf 7969741114352389636108) (lf 963870385950048390)) (node (lf 4362575925) (lf 109964249645128) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930391) (lf 783713201681711134) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 698136016694919176) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 13087719478) (lf 8707800033984021921814) (lf 1368103)) (node (lf 127008023060679) (lf 1080987068958376032) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321375) (lf 6715425586424339398702) (lf 15101321375) (lf 15101321375)) (node (lf 135805189939383) (lf 1130512367651176462) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 1044942876092203076) (lf 2617434119)) (node (lf 7583686701) (lf 1080971123556745246) (lf 135255500439656) (lf 7583686701)) (node (lf 100948774286038799349235726) (lf 12080234548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15638257831) (lf 9372062981116543303732) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3522881) (lf 1130538762775740532) (lf 1204243)) (node (lf 100617327796375) (lf 1008905283517022260) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 138553498501216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856700463) (lf 9372026963314640552008) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10537312397) (lf 3482023) (lf 7969930265536739541004) (lf 10537312397)) (node (lf 8523341879) (lf 123151745384515) (lf 8523341879) (lf 8523341879)) (node (lf 680011) (lf 954849988058923038) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 9127026696) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416508069) (lf 14228414548) (lf 7305793449980110340134) (lf 12416508069)) (node (lf 44535120453641) (lf 1144052854756982908) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305049) (lf 8265006131814288850990) (lf 15101305049) (lf 15101305049)) (node (lf 66528305946681) (lf 1130485979774369812) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1138821) (lf 9187586568371679461560) (lf 1130534358420930582) (lf 1138821)) (node (lf 11611234443) (lf 16913031292) (lf 129754720993336) (lf 11611234443)) (node (lf 128107132035271) (lf 95668115193886) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 8265105211006091182126) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3473693) (lf 1130533262130511942) (lf 2885804043)) (node (lf 29140480991253) (lf 1080971124496269356) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 12885524544) (lf 6510223433) (lf 6510223433)) (node (lf 16712016103) (lf 9298113876334496874550) (lf 16712016103) (lf 16712016103))) (node (node (lf 99516339626117) (lf 3408207) (lf 101164197019656) (lf 99516339626117)) (node (lf 136901614297269) (lf 1008913531129298998) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881943) (lf 7822284264148849655836) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144045712696983726) (lf 1117024657037197388) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15033680028) (lf 3506557) (lf 107761669537806) (lf 15033680028)) (node (lf 565315) (lf 136347495546947) (lf 565315) (lf 565315)) (node (lf 8389402717) (lf 8264925065921484406828) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511255) (lf 972862741059141644) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1409359877) (lf 114852565098911132447113276) (lf 936839992360697894) (lf 1409359877)) (node (lf 130303739076749) (lf 107212853329948) (lf 129755526299716) (lf 130303739076749)) (node (lf 7969930299079227113608) (lf 100067101294636) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 9150404814656219037748) (lf 7852564549) (lf 7852564549))) (node (node (lf 94567463469188) (lf 3211559) (lf 1130537660848177232) (lf 94567463469188)) (node (lf 134702322573461) (lf 954870335063883822) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 639052) (lf 1744981) (lf 1744981)) (node (lf 15906726059) (lf 1144019866924712000) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044239291965458) (lf 3440987) (lf 7674485122781442850828) (lf 10256777044239291965458)) (node (lf 94905178124558540946620442) (lf 963877535526600768) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526963769431) (lf 9150666010240467468316) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507124990160) (lf 9372081013107238862932) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10773348923200854310916) (lf 11544059948) (lf 114359142055956) (lf 10773348923200854310916)) (node (lf 97926681115943859833552900) (lf 1135023662652096579) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338135) (lf 954857684640317484) (lf 6510338135) (lf 6510338135)) (node (lf 136905775538359) (lf 1130484879860072462) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1130533261190987832) (lf 11074183301)) (node (lf 61026049777679) (lf 878301993499017246) (lf 127557308317776) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 11677581358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986815079) (lf 954862082686828596) (lf 7986815079) (lf 7986815079))) (node (node (lf 95668115988614) (lf 3178809) (lf 1130533264412213352) (lf 95668115988614)) (node (lf 65424633159703) (lf 878301994975412276) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 123159530176596) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507057823917) (lf 1080973869248512072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 237595) (lf 3309923) (lf 101164465455116) (lf 237595)) (node (lf 4094074909) (lf 1117002671837872200) (lf 4094074909) (lf 4094074909)) (node (lf 136903762026697) (lf 9150368773764572102686) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727597867093) (lf 747682759421771784) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10847144912192639614982) (lf 13087801408) (lf 134150485868566) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 1135030264486920288) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144037465621446814) (lf 9150395804158429397038) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9150697582724241866934) (lf 1130522263255973902) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 1071964473856475204) (lf 10134560903)) (node (lf 532525) (lf 1135014319085289502) (lf 532525) (lf 532525)) (node (lf 100949364644899552838074382) (lf 131953475846196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781959) (lf 864791189248278582) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 3260741) (lf 16846340214) (lf 14161191059)) (node (lf 135801968320663) (lf 1135006073083625524) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834291348) (lf 139654083887216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438291535) (lf 117653516173388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302559) (lf 3162487) (lf 114358605185036) (lf 1302559)) (node (lf 12953575607) (lf 136350381572172) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 1116979577060179998) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 698136016963354636) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 15637880999) (lf 14362001475) (lf 8781587019075087368230) (lf 15637880999)) (node (lf 48933703852101) (lf 94568469331996) (lf 48933703852101) (lf 48933703852101)) (node (lf 843877) (lf 900815588220796974) (lf 843877) (lf 843877)) (node (lf 113643491687329514818043960) (lf 1130504671472320532) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1138823) (lf 1040507) (lf 1130504672546062372) (lf 1138823)) (node (lf 8633859947400709554314) (lf 711654507528044572) (lf 7674737355146901635140) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 109961766567966) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 9298167915131978907694) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3408159) (lf 1130538759688732742) (lf 11476787339)) (node (lf 64325255864341) (lf 1144021519279570988) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097864) (lf 123158187999296) (lf 15034097864) (lf 15034097864)) (node (lf 16175145189) (lf 9371909859828724056118) (lf 16175145189) (lf 16175145189))) (node (node (lf 810733704834072708) (lf 3391829) (lf 108860778528776) (lf 810733704834072708)) (node (lf 12953526453) (lf 1135007172595253302) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 900805692616146972) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129856913489) (lf 1135023662652096590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1335331) (lf 3408255) (lf 114358739402766) (lf 1335331)) (node (lf 1614019) (lf 139646433083459) (lf 1614019) (lf 1614019)) (node (lf 6241820701) (lf 810742496161595436) (lf 6241820701) (lf 6241820701)) (node (lf 69826975260727) (lf 1062934733606715404) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483134469) (lf 1139548161054703836) (lf 1062940781927301158) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1116982328255512604) (lf 8560226107782356140102) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 116559775957036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 7822284277342989189172) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3162411) (lf 13959651408) (lf 1171471)) (node (lf 134702322458773) (lf 1008913530592428078) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076869) (lf 16107044940) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941613) (lf 1135012667535769664) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 3318163) (lf 7231790286609372577804) (lf 118208171532435)) (node (lf 2056383) (lf 1080969474624847936) (lf 2056383) (lf 2056383)) (node (lf 66526426865737) (lf 6420241643651337650206) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986913395) (lf 9150666042126304673878) (lf 7986913395) (lf 7986913395))) (node (node (lf 11611185285) (lf 11678277678) (lf 135249863294996) (lf 11611185285)) (node (lf 1026930679425286276) (lf 1080981565829988419) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6376054863) (lf 8855401020266358947884) (lf 6376054863) (lf 6376054863)) (node (lf 136905775440087) (lf 747682759824424974) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1105927) (lf 3293443) (lf 16845832248) (lf 1105927)) (node (lf 855780147877691534) (lf 900827138461597726) (lf 130855843250256) (lf 855780147877691534)) (node (lf 100344827939109294114897932) (lf 131953073193006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927751) (lf 1135006070466002996) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435940877) (lf 3391803) (lf 1071986464089030764) (lf 5435940877)) (node (lf 93696104730988573316399126) (lf 98966985867316) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237781) (lf 139652204838996) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007368016167084) (lf 1117002666804363336) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269907) (lf 3260777) (lf 8560172032700990390284) (lf 1269907)) (node (lf 8389107741) (lf 1144024264971190339) (lf 8389107741) (lf 8389107741)) (node (lf 1117012018962530504) (lf 9371756724247253647390) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 68727329169461) (lf 1130512367248523272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15503581351) (lf 622627) (lf 107763145932836) (lf 15503581351)) (node (lf 1035945575395639430) (lf 1135039060579942512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348696) (lf 7896026214343152943150) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393833) (lf 1130533258372415502) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208351879) (lf 3178773) (lf 13153894427) (lf 11208351879)) (node (lf 1369155863667130412) (lf 878297596391964716) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62127843434573) (lf 105565330604086) (lf 62127843434573) (lf 62127843434573)) (node (lf 1908841) (lf 9371810780636921724982) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 76974940848136) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 864791194952532022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 7379472334386467536924) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203907735787) (lf 138546787237964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10551960982613777399822) (lf 3309943) (lf 127552744914956) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 138551552344140) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 8855401012569777553438) (lf 1827019) (lf 1827019)) (node (lf 139104664461493) (lf 1130485979237498892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15637717129) (lf 15033172035) (lf 134151559610406) (lf 15637717129)) (node (lf 48933166948361) (lf 105563585773596) (lf 48933166948361) (lf 48933166948361)) (node (lf 843843) (lf 9371846805035894243374) (lf 843843) (lf 843843)) (node (lf 136905775554777) (lf 1044920335634071572) (lf 136905775554777) (lf 136905775554777)))))) (node (node (node (node (node (lf 548869) (lf 136905641238745) (lf 1130504671606538262) (lf 548869)) (node (lf 1044936279761125512) (lf 16107724912) (lf 7969930289725995352120) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 117658213859356) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925349) (lf 1008901980485697582) (lf 1925349) (lf 1925349))) (node (node (lf 7305658333200028598407) (lf 3211543) (lf 1130517868967493702) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 900814488306286627) (lf 12148170899) (lf 12148170899)) (node (lf 7583965263) (lf 117659958689846) (lf 7583965263) (lf 7583965263)) (node (lf 13282196222757368004680) (lf 9371846809433940754486) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10182981059645553156114) (lf 3375437) (lf 7305577260705321746440) (lf 10182981059645553156114)) (node (lf 66524279136309) (lf 107214598144054) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151174) (lf 9297969746852769595420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773485231) (lf 1008923970718318668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14966579343) (lf 3187075) (lf 82472901722126) (lf 14966579343)) (node (lf 17114325151) (lf 116561319460942) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 9372062969021915398174) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 1130504670935449612) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1335435) (lf 2056435) (lf 1071946881670430756) (lf 1335435)) (node (lf 7315234853) (lf 819740898585133084) (lf 8560226106682844512324) (lf 7315234853)) (node (lf 119310502109321) (lf 123155906297886) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315726437) (lf 9298276001523035996206) (lf 7315726437) (lf 7315726437))) (node (node (lf 5167620109) (lf 3178789) (lf 972891874627551259) (lf 5167620109)) (node (lf 93091568025196665124454420) (lf 864786790463569966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 13422395464) (lf 5839167571) (lf 5839167571)) (node (lf 16175145161) (lf 9372062982216054931510) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 3408215) (lf 118756383326216) (lf 1237015)) (node (lf 516157) (lf 105558217089088) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 1134992876326453276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192107241) (lf 1144046255204073550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351843) (lf 1335363) (lf 90169885884436) (lf 1351843)) (node (lf 46734412161093) (lf 1008922877850550356) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980386013) (lf 7896026213243641315372) (lf 16980386013) (lf 16980386013)) (node (lf 113039213253971786519593014) (lf 1130537656284774412) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 9463472261) (lf 115457101795695841518534718) (lf 1130538757541249062) (lf 9463472261)) (node (lf 4228243495) (lf 1144021518205829148) (lf 130855172161606) (lf 4228243495)) (node (lf 59928551710789) (lf 138550008840236) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676901) (lf 7822320306140008218676) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863667727) (lf 3178801) (lf 1130537661385048152) (lf 43433863667727)) (node (lf 1098979476296204436) (lf 1135002774548742190) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327135043605) (lf 14362001486) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722466349) (lf 8855446067257749012544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003734659206) (lf 3490145) (lf 7231871351402665394188) (lf 819742003734659206)) (node (lf 2056363) (lf 1144021520621748288) (lf 2056363) (lf 2056363)) (node (lf 119311441764553) (lf 6641611579735509680158) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880243) (lf 85221681618958) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 13087703092) (lf 101165136543766) (lf 99517413499013)) (node (lf 98531217821735768226848834) (lf 1135024762163740739) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8523603999) (lf 9371954890327439704108) (lf 8523603999) (lf 8523603999)) (node (lf 140204310323415) (lf 1130511268139532302) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 972885277557686299) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 963857187447791646) (lf 134154915053656) (lf 8781505959233624260750)) (node (lf 61029271330887) (lf 105565196386356) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040927463) (lf 9298167918430513791028) (lf 16040927463) (lf 16040927463))) (node (node (lf 663565) (lf 3408193) (lf 1130537662861443182) (lf 663565)) (node (lf 101717107859607) (lf 963869287243235380) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 139652339056726) (lf 121510330671253) (lf 121510330671253)) (node (lf 1957999) (lf 9298122893429356281928) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606868) (lf 3211631) (lf 8560181039900245147660) (lf 10478164998020038606868)) (node (lf 8523358271) (lf 116561319460940) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 8265006123018195828766) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 1130531058946473992) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 127005875364007) (lf 1335374) (lf 9076770951952484466724) (lf 127005875364007)) (node (lf 40136939708425) (lf 1144050655733727352) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321433) (lf 7379562416274619760686) (lf 15101321433) (lf 15101321433)) (node (lf 66528440164409) (lf 10403037198) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 548883) (lf 1121531563521933528) (lf 1130522263792844822) (lf 548883)) (node (lf 3154485291) (lf 16644595832) (lf 114361557975096) (lf 3154485291)) (node (lf 128106595147973) (lf 138548935098396) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 8265096203806836424750) (lf 1925351) (lf 1925351))) (node (node (lf 13490004101) (lf 3375389) (lf 1044943975603830854) (lf 13490004101)) (node (lf 16308920467) (lf 94568939372588) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 138550679928886) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789404873) (lf 954863182198456374) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 99516339626131) (lf 3490125) (lf 90169080578056) (lf 99516339626131)) (node (lf 1405189058732695604) (lf 963870386754863158) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 135804250415315) (lf 9297978754052024352796) (lf 135804250415315) (lf 135804250415315)) (node (lf 1080995317913796782) (lf 1144031961552699468) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15101075615) (lf 3416479) (lf 7674674275065304383502) (lf 15101075615)) (node (lf 12953575609) (lf 123158389325902) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 783720898263105580) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 1130512367516958732) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 14020088513050675347516) (lf 1130511269750145062) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 85767007789084) (lf 8707836088069808390212) (lf 95119232770189)) (node (lf 128107132035209) (lf 139648580960286) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852630117) (lf 819754093462863924) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049477) (lf 3309861) (lf 1130533262801600592) (lf 95118293049477)) (node (lf 134702591025331) (lf 107214061273134) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 136352864600136) (lf 16309215443) (lf 16309215443)) (node (lf 7449960523) (lf 1008911876090331200) (lf 7449960523) (lf 7449960523))) (node (node (lf 47832446984199) (lf 3277145) (lf 6051171644292049518604) (lf 47832446984199)) (node (lf 516123) (lf 954868679756505152) (lf 516123) (lf 516123)) (node (lf 48934106603593) (lf 9371900838335818137628) (lf 48934106603593) (lf 48934106603593)) (node (lf 1085498367919587536) (lf 9150666041026793046100) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351717) (lf 10940039198) (lf 107762072190996) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1117009263874179139) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353181) (lf 900814488709169196) (lf 16980353181) (lf 16980353181)) (node (lf 113039213249465437307715638) (lf 9396248588) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 10000375941) (lf 1148555360443547838) (lf 1130517868027969592) (lf 10000375941)) (node (lf 7449600047) (lf 878297595452440606) (lf 118761215164496) (lf 7449600047)) (node (lf 44535388872717) (lf 105564793733166) (lf 44535388872717) (lf 44535388872717)) (node (lf 9003074085041038983332) (lf 9298059832039456702516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86871016292486) (lf 3359031) (lf 14496522328) (lf 86871016292486)) (node (lf 65424767508503) (lf 1144021519413788718) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307530437) (lf 16912449614) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057873069) (lf 9298276011418640646208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963870386419851398) (lf 3195235) (lf 8707610877302113878028) (lf 963870386419851398)) (node (lf 4362575901) (lf 954873085252239432) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043081) (lf 7895990176750040891422) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727597867123) (lf 698139315229851656) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10846928735012479320070) (lf 12885426211) (lf 114359276273686) (lf 10846928735012479320070)) (node (lf 118210990497927) (lf 1117015863829921888) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 7084360467899201519662) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363734) (lf 936833944174329870) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 1130531062973005892) (lf 4764917767)) (node (lf 532527) (lf 1116979577060089886) (lf 135255768875116) (lf 532527)) (node (lf 100949364581849158054887438) (lf 116560312827956) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577847527) (lf 9372080995515052818484) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3547567) (lf 16375832692) (lf 1543675923)) (node (lf 135801968418983) (lf 1008913530995081268) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 139653010145376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438324303) (lf 9372062992111659581512) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14832345237) (lf 3195253) (lf 8560226075896518934540) (lf 14832345237)) (node (lf 4228243487) (lf 123158389325900) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608356753915930) (lf 963857187447881758) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 10402988040) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11208532105) (lf 14227767363) (lf 107763280150566) (lf 11208532105)) (node (lf 57730333745223) (lf 1144052852273938499) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101305041) (lf 9150449847353957941294) (lf 15101305041) (lf 15101305041)) (node (lf 66527500640313) (lf 1130493676355878932) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 1204357) (lf 1121531562716496056) (lf 1130537656955863062) (lf 1204357)) (node (lf 15772000427) (lf 17046986878) (lf 130854232637496) (lf 15772000427)) (node (lf 114912455614601) (lf 98966650126366) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 8855401021365870575662) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3490077) (lf 1071965573368102982) (lf 9597722763)) (node (lf 64324987412517) (lf 1116999921515298860) (lf 64324987412517) (lf 64324987412517)) (node (lf 7584096337) (lf 12885540928) (lf 7584096337) (lf 7584096337)) (node (lf 15638257865) (lf 8855401025763917086774) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670533) (lf 3457359) (lf 7674728314962298044424) (lf 117108525670533)) (node (lf 12953526455) (lf 1080963977066709046) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415303) (lf 8855301932278463594524) (lf 135804250415303) (lf 135804250415303)) (node (lf 1974385) (lf 1135039055815114828) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507292) (lf 3539325) (lf 7969930266636251168782) (lf 123158188507292)) (node (lf 581699) (lf 136352529055822) (lf 581699) (lf 581699)) (node (lf 6510321693) (lf 8855220876281263800364) (lf 6510321693) (lf 6510321693)) (node (lf 69827109511223) (lf 1130522263121756172) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 2483101701) (lf 139105000128748) (lf 1130517866820010022) (lf 2483101701)) (node (lf 95119165653132) (lf 954870333855924252) (lf 130855037943876) (lf 95119165653132)) (node (lf 8560226109437932765320) (lf 105564659515436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 7379562419573154644020) (lf 7852564517) (lf 7852564517))) (node (node (lf 94568470126730) (lf 3260711) (lf 1130538760359821392) (lf 94568470126730)) (node (lf 101716973625493) (lf 963865983540813870) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 14227767372) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040943819) (lf 954868679756595264) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777044238822162438) (lf 3473755) (lf 7969633027961332547596) (lf 10256777044238822162438)) (node (lf 1564851) (lf 1008911880586788928) (lf 1564851) (lf 1564851)) (node (lf 66526426882121) (lf 9298239962830412316700) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507124957392) (lf 8855446079352376918102) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10773348927598900822020) (lf 11543273516) (lf 118757188632596) (lf 10773348927598900822020)) (node (lf 125908377215173) (lf 1135023667417153620) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338127) (lf 1008900880974069804) (lf 6510338127) (lf 6510338127)) (node (lf 140204444672231) (lf 698140415144149006) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 1130534360702631992) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 864777994370547742) (lf 8781713142954398154832) (lf 91277957943849737030778894)) (node (lf 100344237589254090412032012) (lf 116559910174766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274567) (lf 1008905279020580916) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 3211577) (lf 1130534363923857512) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 864790088998453300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 131955623329876) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104396091565) (lf 1144024264971223112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 253979) (lf 3342691) (lf 7305793435686459179020) (lf 253979)) (node (lf 8389107765) (lf 1135017065582231619) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930377) (lf 9297942726354516951070) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727597867061) (lf 882790748243132424) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88859811120685952352403462) (lf 13423108168) (lf 135249997512726) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 1144037459110920259) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843297) (lf 9297969756748374245422) (lf 1843297) (lf 1843297)) (node (lf 9372063017957162926262) (lf 1044920335231418382) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 1130534361507938372) (lf 11208302727)) (node (lf 7583834157) (lf 1144001175226966046) (lf 7583834157) (lf 7583834157)) (node (lf 1712209) (lf 136351522422836) (lf 1712209) (lf 1712209)) (node (lf 16577781927) (lf 7822284278442500816950) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3293509) (lf 5239505895649074839560) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1144013272338382900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 138555109113976) (lf 1761367) (lf 1761367)) (node (lf 69826438291503) (lf 123151745400908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10551816850382935736334) (lf 3211639) (lf 8560262104693537964044) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 136352529055820) (lf 12953575599) (lf 12953575599)) (node (lf 2056413) (lf 1134993975838097438) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 1130481581190922252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15637733513) (lf 14362894422) (lf 114360350015526) (lf 15637733513)) (node (lf 57729796874309) (lf 95667980976156) (lf 57729796874309) (lf 57729796874309)) (node (lf 827459) (lf 8855337970971087274030) (lf 827459) (lf 827459)) (node (lf 13872496543862660726840) (lf 882790749048438804) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 1204359) (lf 1007731) (lf 882795697320525860) (lf 1204359)) (node (lf 1417261) (lf 878288799225069596) (lf 7969885260326791331908) (lf 1417261)) (node (lf 119311039013061) (lf 10603823134) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990819) (lf 9371954891426951331886) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3440927) (lf 13288128539) (lf 13624270987)) (node (lf 64324987297813) (lf 810743593928343587) (lf 64324987297813) (lf 64324987297813)) (node (lf 16107839688) (lf 131954281152576) (lf 16107839688) (lf 16107839688)) (node (lf 136904835899593) (lf 8855446061760190873654) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954848892909928580) (lf 3424597) (lf 7969930263337716285448) (lf 954848892909928580)) (node (lf 136902151184565) (lf 1135014320695902262) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798002144061571270) (lf 954848888547278876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7584211049) (lf 1144030862041055310) (lf 7584211049) (lf 7584211049))) (node (node (lf 303139) (lf 3441023) (lf 118756785979406) (lf 303139)) (node (lf 1630403) (lf 139651063988302) (lf 1630403) (lf 1630403)) (node (lf 8389369933) (lf 8264952087519248678956) (lf 8389369933) (lf 8389369933)) (node (lf 69826975162455) (lf 1130533258238197772) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 4630618117) (lf 14093884496544902529118) (lf 1130533259983028262) (lf 4630618117)) (node (lf 129753983254668) (lf 1116999920441557020) (lf 8707800060372300988486) (lf 129753983254668)) (node (lf 5302231115) (lf 117659287601196) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 9150449850652492824628) (lf 15638241477) (lf 15638241477))) (node (node (lf 2080497675) (lf 3326251) (lf 16846028880) (lf 2080497675)) (node (lf 828761849185206420) (lf 1080959579020197934) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327403610181) (lf 16643981388) (lf 64327403610181) (lf 64327403610181)) (node (lf 68726792478797) (lf 1144019866924728384) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615985488007) (lf 3375457) (lf 7674512144379207122956) (lf 100615985488007)) (node (lf 1466539) (lf 1080969471201927232) (lf 1466539) (lf 1466539)) (node (lf 66526963769417) (lf 774706002561171486) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577896691) (lf 9372026971011221946454) (lf 16577896691) (lf 16577896691))) (node (node (lf 15369347237) (lf 11677491246) (lf 7305649325995941199894) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 1117010366271782998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523604055) (lf 9150548925446248644652) (lf 8523604055) (lf 8523604055)) (node (lf 136905775440055) (lf 1130494775464869902) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 891820488761327684) (lf 1006706695)) (node (lf 1071961176664260774) (lf 107212987531294) (lf 134154378182736) (lf 1071961176664260774)) (node (lf 61028331806791) (lf 136351119769646) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927719) (lf 8265105214304626065460) (lf 7449927719) (lf 7449927719))) (node (node (lf 122889) (lf 3506491) (lf 1130534364192292972) (lf 122889)) (node (lf 101717107957927) (lf 107214463942708) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 123159664394326) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080994218402152620) (lf 1144024264971239496) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1269899) (lf 3309929) (lf 8707745985290935238668) (lf 1269899)) (node (lf 1564735) (lf 1144024269602144328) (lf 1564735) (lf 1564735)) (node (lf 1117015867454570696) (lf 819741998834958366) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434676557187077582389300) (lf 936833943771676680) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282290311) (lf 1335372) (lf 7969885242734605287460) (lf 12282290311)) (node (lf 1646665) (lf 1144046255204073539) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348688) (lf 8264961095818015064110) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393817) (lf 1071941932995690510) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 13154607172) (lf 13355835527)) (node (lf 1466419) (lf 810742495423397932) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 109963377180726) (lf 5436465229) (lf 5436465229)) (node (lf 66528037642313) (lf 900819986267308086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3260743) (lf 7674485120582419595272) (lf 1220629)) (node (lf 9076653869361651826838) (lf 878307492667850806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 774704902915325980) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192090799) (lf 139646433083468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86441664369572064459407374) (lf 3342711) (lf 129751768203276) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 139648916504652) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 9150548917749667250206) (lf 2056415) (lf 2056415)) (node (lf 139104664330421) (lf 738675560435449868) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15637880969) (lf 15033983072) (lf 135251071254566) (lf 15637880969)) (node (lf 57729259970569) (lf 109961632350236) (lf 57729259970569) (lf 57729259970569)) (node (lf 942187) (lf 95662746730542) (lf 942187) (lf 942187)) (node (lf 136905775554745) (lf 1130537656821645332) (lf 136905775554745) (lf 136905775554745)))))) (node (node (node (node (node (lf 155655) (lf 136905641238713) (lf 1130511268676403222) (lf 155655)) (node (lf 127555698213000) (lf 16643981347) (lf 8560226100085774745656) (lf 127555698213000)) (node (lf 99135754527527676485877828) (lf 123155772080156) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 1080959575597367342) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3277079) (lf 972886377069330459) (lf 1122313)) (node (lf 16308936883) (lf 900827139401121836) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 13282196226605860044872) (lf 100060793241654) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10182981059645083369476) (lf 3391821) (lf 7674512142180183867400) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 100060793167926) (lf 66524816023607) (lf 66524816023607)) (node (lf 103366625961301253300994070) (lf 7084369465202851627036) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203773452463) (lf 1080981565829988428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8191210140077751713934) (lf 3219847) (lf 90169483231246) (lf 8191210140077751713934)) (node (lf 1581121) (lf 117658683621454) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 9372080983420424912926) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 882790748511567884) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1597579) (lf 2056427) (lf 1130537657895387172) (lf 1597579)) (node (lf 7315234829) (lf 878301993364799516) (lf 8707800059272789360708) (lf 7315234829)) (node (lf 128106595131529) (lf 131951999451166) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852597349) (lf 7084369478396991160372) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167751181) (lf 3195173) (lf 972891876976427088) (lf 5167751181)) (node (lf 93091568025198314593222676) (lf 900815593925050414) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 13422411848) (lf 14430150867) (lf 14430150867)) (node (lf 16712016073) (lf 9150485886046581620800) (lf 16712016073) (lf 16712016073))) (node (node (lf 47830836371475) (lf 3424599) (lf 127552476479496) (lf 47830836371475)) (node (lf 499763) (lf 107215269232704) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1144000075715411996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107217) (lf 1135043453861691470) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368227) (lf 10940022812) (lf 7674674278363839266836) (lf 1368227)) (node (lf 55531042086981) (lf 1080980466318344259) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 8264961094718503436332) (lf 15101304989) (lf 15101304989)) (node (lf 113039213253971786519461942) (lf 1107970729880502284) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 10000343173) (lf 140204310388959) (lf 16845684774) (lf 10000343173)) (node (lf 3154436111) (lf 774708756708950046) (lf 134153707094086) (lf 3154436111)) (node (lf 42336231399437) (lf 139649520484396) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547845) (lf 7896107282434980642868) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3244337) (lf 1130538760896692312) (lf 96217938911371)) (node (lf 1499191) (lf 1135002771931029550) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 15033172046) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68726792233005) (lf 9150593972437638709312) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191810515078) (lf 3514795) (lf 7305658327697637818380) (lf 963857191810515078)) (node (lf 2056347) (lf 109964249628744) (lf 2056347) (lf 2056347)) (node (lf 136903762043093) (lf 6715398556030482104350) (lf 136903762043093) (lf 136903762043093)) (node (lf 16309182643) (lf 129752774959212) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229502117) (lf 12215148598) (lf 107762206408726) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1135024766928781398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321431) (lf 9150666019036560490540) (lf 15101321431) (lf 15101321431)) (node (lf 140204310323383) (lf 891790796242771982) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 972885282054144068) (lf 2617368583)) (node (lf 4362461229) (lf 963877533244899358) (lf 135254426697816) (lf 4362461229)) (node (lf 61028197523471) (lf 109963242962996) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577798375) (lf 9371954894725486215220) (lf 16577798375) (lf 16577798375))) (node (node (lf 663561) (lf 3440961) (lf 1130538762373087342) (lf 663561)) (node (lf 135802102669479) (lf 963869282075697204) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 131956428636256) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826572574799) (lf 9371909869724328706120) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10478164998020038606860) (lf 3244399) (lf 8707754992490189996044) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 117653516156995) (lf 4228309039) (lf 4228309039)) (node (lf 778323) (lf 86866653708318) (lf 778323) (lf 778323)) (node (lf 139104664576213) (lf 1062934733338279944) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 127005338427527) (lf 639043) (lf 118758262374436) (lf 127005338427527)) (node (lf 48933703852103) (lf 1144050653250650179) (lf 48933703852103) (lf 48933703852103)) (node (lf 15101321425) (lf 864786791067549742) (lf 15101321425) (lf 15101321425)) (node (lf 66528306077785) (lf 9530466318) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1121531563521933496) (lf 1130531059885998102) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 16912769148) (lf 118759604551736) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 139648446742556) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 9150539919346505515054) (lf 1990887) (lf 1990887))) (node (node (lf 109960357789828) (lf 3391773) (lf 1130531063107223622) (lf 109960357789828)) (node (lf 8929043885775664726162) (lf 107213927071788) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 139650191573046) (lf 6510223437) (lf 6510223437)) (node (lf 16175145191) (lf 1008906378532208694) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670547) (lf 3539277) (lf 91268592222216) (lf 117108525670547)) (node (lf 106115288719541) (lf 963870381587324982) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 864776895462899740) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374702) (lf 1080987063388209228) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 15101075613) (lf 3441021) (lf 101164599672846) (lf 15101075613)) (node (lf 12953567416) (lf 131948912164931) (lf 12953567416) (lf 12953567416)) (node (lf 6510321749) (lf 783720898397323308) (lf 6510321749) (lf 6510321749)) (node (lf 66528440377431) (lf 936833944040112140) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 1089541) (lf 14020088513050675216444) (lf 891803996086911014) (lf 1089541)) (node (lf 130303739125925) (lf 107212853313564) (lf 118760409858116) (lf 130303739125925)) (node (lf 128107668906121) (lf 95669054717996) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 7896026217641687826484) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907278172292) (lf 3326245) (lf 1071971070926241872) (lf 774704907278172292)) (node (lf 99517816152213) (lf 95662746656814) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 138551887888456) (lf 14430134419) (lf 14430134419)) (node (lf 16040960235) (lf 1080969471202000960) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256632915856606773254) (lf 3359067) (lf 7231763265011608305676) (lf 10256632915856606773254)) (node (lf 1007679) (lf 954870336271843392) (lf 1007679) (lf 1007679)) (node (lf 66526426882133) (lf 9150593952646429409308) (lf 66526426882133) (lf 66526426882133)) (node (lf 132507124990184) (lf 9298276022413756923988) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10773132750418740527108) (lf 10603749406) (lf 7674737328758622568468) (lf 10773132750418740527108)) (node (lf 97926681079912863791333380) (lf 1117009268907638868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1135030266232471708) (lf 9150485875051465343020) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140204444672243) (lf 16845471756) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 11074117765) (lf 1148555359906676926) (lf 1130522266074546232) (lf 11074117765)) (node (lf 7449468943) (lf 878300893987373086) (lf 8707908152260916215888) (lf 7449468943)) (node (lf 59928820162573) (lf 109962840309806) (lf 59928820162573) (lf 59928820162573)) (node (lf 1892455) (lf 1008905279020564532) (lf 1892455) (lf 1892455))) (node (node (lf 95667109314694) (lf 3408183) (lf 16846094424) (lf 95667109314694)) (node (lf 30239992635415) (lf 819754099167117364) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 17046683726) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104127639725) (lf 9372062987713613070400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7896026205551422750854) (lf 3228003) (lf 91268860657676) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1080973874818842696) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 8264925058224903012382) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415253) (lf 698140414741495816) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10847144912193109418018) (lf 12886237248) (lf 118757322850326) (lf 10847144912193109418018)) (node (lf 127007083520135) (lf 1135030262339436640) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 810743595673223214) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968363702) (lf 1130517865209397262) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 1062957274601717828) (lf 4765048839)) (node (lf 7583834159) (lf 1116999920575774750) (lf 135256305746036) (lf 7583834159)) (node (lf 100949364644900102929465358) (lf 117659824472116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911047) (lf 7379562420672666271798) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3178821) (lf 16846323828) (lf 10134659219)) (node (lf 135801968418967) (lf 1116991674574110772) (lf 135801968418967) (lf 135801968418967)) (node (lf 9002984002601856041108) (lf 136355548954736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438324271) (lf 9372081006510169096264) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14832345229) (lf 3277173) (lf 8707800028486463782924) (lf 14832345229)) (node (lf 8523341871) (lf 131948912148547) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 1008893184392675358) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 9127813128) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15637733541) (lf 14228676692) (lf 108862791794726) (lf 15637733541)) (node (lf 48933166964745) (lf 1144052856904466556) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101272273) (lf 9298023799943902789678) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543863466164312) (lf 747682760227078164) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 1335429) (lf 1121530463204868280) (lf 1130538756467507222) (lf 1335429)) (node (lf 11745452171) (lf 17046683715) (lf 134152767569976) (lf 11745452171)) (node (lf 128107668906183) (lf 100066161770526) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925315) (lf 8855446057362144362542) (lf 1925315) (lf 1925315))) (node (node (lf 11476770955) (lf 3522845) (lf 1130534361642156102) (lf 11476770955)) (node (lf 31339638464533) (lf 1135014320024813612) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 116561118134336) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905372803301) (lf 9150548930943806783542) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117110136348821) (lf 3539279) (lf 107761266884616) (lf 117110136348821)) (node (lf 136902151184567) (lf 1116992774085738550) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311441649815) (lf 9150449837458353291292) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946281) (lf 1144046255204073548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15033958558) (lf 3359103) (lf 8707800029585975410702) (lf 15033958558)) (node (lf 614467) (lf 138546787237955) (lf 614467) (lf 614467)) (node (lf 6241820749) (lf 7379508371979579588652) (lf 6241820749) (lf 6241820749)) (node (lf 66528440148023) (lf 1044920335097200652) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4630585349) (lf 139105000128732) (lf 1130522264866586662) (lf 4630585349)) (node (lf 129753983303844) (lf 1080949679992627228) (lf 134153572876356) (lf 129753983303844)) (node (lf 8560262138234951729288) (lf 11543347244) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 864790089602433076) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3309863) (lf 13959299099) (lf 774704907278172292)) (node (lf 134702591025317) (lf 1008901984982138926) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 14362001484) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040943787) (lf 1008911876090347584) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777044239291965446) (lf 3490139) (lf 8707502790911056789516) (lf 10256777044239291965446)) (node (lf 1564843) (lf 1008911876090257472) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 9372062967922403770396) (lf 53332287332425) (lf 53332287332425)) (node (lf 132506990739664) (lf 9150593984532266614870) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 88255274414894044026257412) (lf 13087637548) (lf 127553281785876) (lf 88255274414894044026257412)) (node (lf 1026937276696404162) (lf 1144030862041055299) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523620447) (lf 9298113870836938735660) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672215) (lf 1130485979371716622) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 1130537659237564472) (lf 13221798021)) (node (lf 131403384971407) (lf 878307491057238046) (lf 129756331606096) (lf 131403384971407)) (node (lf 100344827885064449117683724) (lf 117659421818926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047274535) (lf 1080962874132250676) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739465) (lf 3277113) (lf 1130538761970434152) (lf 1006739465)) (node (lf 93696104730989123407855654) (lf 900818892459933748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319253) (lf 136353669906516) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104127590573) (lf 954873077803106376) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286299) (lf 3178857) (lf 7674728317161321299980) (lf 1286299)) (node (lf 4094009373) (lf 1135017070347386952) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627905638600) (lf 9371729702649489375262) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 66528305913909) (lf 1130511267736879112) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282355879) (lf 13422362691) (lf 91270471270436) (lf 12282355879)) (node (lf 1035937878814244998) (lf 1117024662070427760) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12986944728738600517712) (lf 7084369475098456277038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9372058511608756486326) (lf 1130531059349127182) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 1130537660042870852) (lf 13355786375)) (node (lf 925741) (lf 1144021518340046878) (lf 925741) (lf 925741)) (node (lf 44535523156041) (lf 138550545711156) (lf 44535523156041) (lf 44535523156041)) (node (lf 15503777959) (lf 8265006136212335362102) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3342661) (lf 7674476113383164837896) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1144013269854871604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 139654620758136) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826438094895) (lf 131948912164940) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10551960965571011592206) (lf 3252619) (lf 8707836057283482812428) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 138549404860492) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 1144001175227056158) (lf 1810587) (lf 1810587)) (node (lf 136905641074869) (lf 698139315498287116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12416491657) (lf 15033172003) (lf 118758396592166) (lf 12416491657)) (node (lf 44535120437257) (lf 98966515908636) (lf 44535120437257) (lf 44535120437257)) (node (lf 827427) (lf 9150485876150976970798) (lf 827427) (lf 827427)) (node (lf 13872496542763149099064) (lf 1130511268542185492) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1335431) (lf 1007723) (lf 891802896575283236) (lf 1335431)) (node (lf 3020251173) (lf 774708756574732316) (lf 9076689904751377694788) (lf 3020251173)) (node (lf 128107132035269) (lf 10603839518) (lf 128107132035269) (lf 128107132035269)) (node (lf 1597603) (lf 9150666020136072118318) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3473695) (lf 13288824902) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 810743601377476654) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16107962577) (lf 136352327729216) (lf 16107962577) (lf 16107962577)) (node (lf 16712016101) (lf 9298167919530025418806) (lf 16712016101) (lf 16712016101))) (node (node (lf 954862087519248530) (lf 3473749) (lf 8560226073697495678984) (lf 954862087519248530)) (node (lf 16711622837) (lf 1144014371850010678) (lf 16711622837) (lf 16711622837)) (node (lf 8191327264458147414166) (lf 963856087936237596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584211025) (lf 1008923970718318670) (lf 7584211025) (lf 7584211025))) (node (node (lf 319523) (lf 3473791) (lf 127552879132686) (lf 319523)) (node (lf 1663171) (lf 963886879429279828) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 8855247897879028072492) (lf 6241755165) (lf 6241755165)) (node (lf 69826975162423) (lf 1071941932861472780) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483200005) (lf 14093884496544902529086) (lf 1071947981182058534) (lf 2483200005)) (node (lf 1433647) (lf 1134992876326379548) (lf 8781587036667273412678) (lf 1433647)) (node (lf 15772246155) (lf 123156845821996) (lf 15772246155) (lf 15772246155)) (node (lf 15638241445) (lf 9298023803242437673012) (lf 15638241445) (lf 15638241445))) (node (node (lf 3154370575) (lf 3391789) (lf 1044953871208480856) (lf 3154370575)) (node (lf 1098979476296319140) (lf 1080959575597277230) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972254741) (lf 16912449612) (lf 48933972254741) (lf 48933972254741)) (node (lf 68726792478765) (lf 9150539929242110165056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118208171532423) (lf 3408225) (lf 6125057699778824273932) (lf 118208171532423)) (node (lf 1466523) (lf 1116998268757762112) (lf 1466523) (lf 1466523)) (node (lf 12691900407449987498068) (lf 7895981169550786134046) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16443662547) (lf 9372062999808240975958) (lf 16443662547) (lf 16443662547))) (node (node (lf 12148056197) (lf 13087653934) (lf 7969732112650693017622) (lf 12148056197)) (node (lf 1026937276495052932) (lf 1117010363385823299) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6376054815) (lf 9371909854331165917228) (lf 6376054815) (lf 6376054815)) (node (lf 136905775308983) (lf 828747553117241358) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1130512371275055172) (lf 1543577607)) (node (lf 1071952929991475342) (lf 86866653634590) (lf 135253889826896) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 138550143057966) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798663) (lf 9150548929844295155764) (lf 7986798663) (lf 7986798663))) (node (node (lf 663567) (lf 3522875) (lf 1130537662727225452) (lf 663567)) (node (lf 135802102669491) (lf 954862087988478004) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 131955757547606) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135039063399415980) (lf 7896161336625625464904) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1286173) (lf 3342697) (lf 107761535320076) (lf 1286173)) (node (lf 4362592311) (lf 5235114051) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454554312) (lf 7896026205547059920926) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434528969722038816768052) (lf 972862740790706184) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15503646887) (lf 622659) (lf 9076689887159191650340) (lf 15503646887)) (node (lf 44535120453701) (lf 1135043456478969976) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 8855256906177794457646) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440393785) (lf 1130534357884059662) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 13154345028) (lf 11208417415)) (node (lf 3691421747) (lf 878300894926897196) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 12214435894) (lf 5436465225) (lf 5436465225)) (node (lf 108807751488355205487820872) (lf 7896107283534492270646) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 29139004465157) (lf 3293511) (lf 7969633025762309292040) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 900819991971561526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426781003847) (lf 8264925057125391384604) (lf 65426781003847) (lf 65426781003847)) (node (lf 140203907735783) (lf 1008922871206674508) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546511) (lf 3424633) (lf 134149814779916) (lf 10671546511)) (node (lf 17114325175) (lf 139646433067075) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 9298122870339612098590) (lf 1826971) (lf 1826971)) (node (lf 134705544077493) (lf 747682759690207244) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101166211170440) (lf 16107044899) (lf 7305793459875714990136) (lf 101166211170440)) (node (lf 57730333810761) (lf 10469605404) (lf 57730333810761) (lf 57730333810761)) (node (lf 942147) (lf 954858784151928878) (lf 942147) (lf 942147)) (node (lf 136905775456473) (lf 1130538756333289492) (lf 136905775456473) (lf 136905775456473)))))))
set_option maxRecDepth 524288 in
private def p39612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fa609a93e7916a4f964b4888687af01f41eb4119837e046416253e3883e18f4354414d8aea15bc1bf884c8293053400e81488f171ee49a0478581de046a371c78b0c0e1e1236fc6e30c0a1b7a460c96b11813b063aa87571d814f869f08cc908fa32ea9f0c491090a32ca9efc6550d094f7632581c889ab13542c553db812a02ba9ecc73d0f054f5e39e93d58c8e1e0a9e9c13901ea0b0c19142e385c60b7c1a453d1814e45ba9e7cc19182a0c0c60b53cd86f60bd29e4c48527914f2e903920b0e2e48229e4c0c30dd6466277ac485092a124477a53c791c2257a0d9c19d007608a40d953c581de04829e1c11705811f5604a80b28fa31f4430787d4a783069c0f4c67503d14efe1ba92eea77b033c109809504754eee3609256a773268c46fc33311da237a468c98111a14ede3cb8793191d4ed611b823d042602c29d9c7cf0f9a0bcc28f53b1898231b29d7c60f0f114eb604a80b0a75705740ab80b0a75312a43a4496d930e25b29d3c09501994e960d4821300594e8e16581d2a74308fc386539f803e18829cec663078f0e541e3539b872a01bc1e45399915625be4b4896ea72f0a0c1a45395834e19c431053938e2221b29c8c1f70469229e453898710dd231e4bb88c6a71f1a0c0e8938d8e22255a9c5c98511894e2647c898510d94cf600e933ca70f084412d5385a0ae0a5c7fe5383898e263c48ec98112394e061cd84251317012c1de47438c4220943a1858a90c3262c430893f0bb525fe4c787f110c7218c4bf537f8b2620aa1d7c393075d4df6452937b930a23e29bcc19d036520b640c882ca6ef01cc0475375840208240ec808e8e7f209439f5373872618a41fa83aea6e34a5c386473f8e7e162a9b7c2970c5600fc0da536d8c520fe4342536b833e01ac16481d126d30c2c458898511a54d9e3be8836a6cb10f42c88454817317441c2884e816b02d400980b8a6c7208c2e687c910994d860aa836d018a05ea9afc37910461ebc42647798ef21d9c310535d90361e4c41e535b86b21b1c4185359928a251c474483990460de42e4884d0cda169441c86af0245116e2e4935488af115c2b2845aa6af20842d4876f10754d564118379109d4d4e28492d511394d46373925a8247208441b88390e7a1904310411f823e0054091485780aa0ee242ac00f10ae21529a7c6b508810f6e04083daa69b208c3d7884d0af21d229a5c5dd10864d264cb893c87b70e7428d867307b54d1e31e83b6a68b1c743288686a68718ac0d95315873a4c529a0c37f10952206270855890bb22b4081885d1101138e28a83d889a7134c271858aa67f05fc0a3933d8046033299dc28b06914ce614182f6a66b05fc99a80caa66f4c7446a53358046051a999c98512ad4cc6077814a90a3208c42848d792d2235a1eac39d07a94cbe1cd81a500ae00b2996c643076d4cae2069316a653084411a487d930e21f2993cfdf1fba162a992d31d12b14c8e3258057077523d649d88f4a64305fc0a2931f8046032a98ec987114d4c6e0bf80d087ab145c20883d4a633104c98bc669261d4c5628b841107b14c4e077928b80a60aec09048af82fe4a2a42fc85f115d027e0ae809e925b25a44965311873a0f52987c39d07ad4c3633b825ca6030e74980530b856219243a08788a5ef06ec0164899a5ee2262984c6e504c14c1e235930590ca227a435c86b113120ae40c882aa51703340118144922b4a2c48a5303904607a4338867510a14c0633b83d6a5ff069c0f452fd81de051297dcc1903162fea97cc15f0331244648892f7933224f297ac115021e00b2979c7450fa54bc630a8782a5df084413052ed873a0f6a975c18d031e2fc2974d2d70bb94b9e1ce867707b54b960d3867703d14b8e10886d504714b864cc891090ff25a443f496192ee258296fc73d0f014b76410883891e3261c47852db927a248e4cc8922a5b3223c49f486590ca245245fc98d117d21ae435893d0bb94b5e943893e9253251c49452d590c6249a969cc2d25a3328c0c48c0ea59f23d449d88aca59b232c4c08890a5970c8435388149097208c42552c98012000431483af0d0a4b1e478898712b14b160ac815d01994b0e3aa8355105d4b064658981131d4afe108825ca57b180c3e752bb8c1e185438452b98c06181438452b7846a0d240d6827d05414ad64338992a5670284958c6bb254d4abe33687cea5370d5c94d52ad932e2622955c81b0b821b9c41e52a586a64a92633c75518cd099619e8264a55306a40d58348a54f084411c528f90324a3a952c8190b421d5441752a3a5260e2a45dc8e5111f2634447485390a622ec10752a1837208d2464c98d11914a7e1cf83a10b154a7629784a509954a6e2d086c310614a66141929784220d2294ac1530b420592949d28711c94a4613f82d8a51f1684417527f8c8e0ef2475c8a50e232614458470f8e1e183438840d3818249fa068c0d10036034a434c86911d54a3640d85c11085252e429894b0c014a2e4b5899e918726644615289894e13b2943c98d13154a1603880cca4ff206c93f528391c64a064cc8898a4ff170c0aa86e706e2210c0bd927d934222864a388a0932f26644cb527b932e266447152798b6a16e46b9486790ce225293bc48124eb16d42ee527382a616541a681648bc305542dc836302f1177e2f085610bbd49c635c83430b15) (ReplayFast.packedGroup 6 0x6740db41af833a06ba0dac19d0369059e0a9816682d3054c0b4416182a605820b1c15302c50eae1c983aa875b0e4c1d643b387260eca0bec15502f905e60aa817882ef05540bb41d5833e07520e6c19f03990f261ca83c883a3067c0e841cf833e073a41fc81b107d211640d88449083206c420483d903620f24a2c819253524ee40c92c2905f20644174831903220c2421c81b108523b61fc9406914723b4451489791da225a43cc8ed10f1236e4a388da921b251c4a248e1928e2432107c8e1041d21d6470887490b724ec42d48ff927623fa444c93b1111242e4b5890a90ef25ac43b49039302240a465c981119522f64c688bc90b3263442c4907931a241a46ec99911b923364cc88cc927325a44bc460192aa180249bc9530c0124d64a886009267253c300456d927215b2498c9330ad924be49a856c91bb24bc2b648db926e15b245ec9310ad90cce46e833290b3236c199420f917a083a007c859001d216e42d800ea96b198c037845f078d51c60349470a85301bca14544387de510a1ebc39d07ad4f760d293dca75320949d441b38c6206ca9cec06f27394d3e1cf934ea6c3170c9b048578736215a1eac08107a94cb61cd932ca68f0e6c9a3531581024c5207dc15b01f51d264128748843706a410d484990462122426c8231099213e411884e88830e7c220417182ae05c20e4c1a503910ee61cd83b8877f0e6c1df46b9904e1ae241bc821106d20d6410883487b30e741ec428f83560a3a258c3a10961061e0ac81869077208441d54b386b64a3a1ddc39b07750ede1cd83b692cb19cc4b2536386fe4d8a05cc82301714b9604192e4a6470e6c9915415867a0cdc17b43c58caa0e54a0a83c4a963129c28e54af8e2a1c22a20c3f92881524e17493ec83a7195c0cf949303a54fbe207930ea7cf01ac0cf945527ce4fbaa56c673261d52ae03b930ea80f0104a0354a982d6046c01180aea94f01dca52c66f261d0bf620c839d0a2a0bf2999c173032d22c632a88b126664f7aa51c64328b94a661bd9298912b2254199894711b952861488120a86305fc06548b991c222e247cc381032d22c60cf8395116223e40e994310791527e16e8348a93b09b462e488b8e76140c169888aa937004c067538f833e092438e938ea71b4e3434154998f2a3202a4bc66d0d5e1882a20c04126da4b1ca03488b826a1ea4a20888aa92b1f8c9d19493a71a1a1299fc073267d5246a098682a91f24fc48dc98d1235501e1c98629280d523601b8088a90b0e54a4244e58cea0b9c9f644d589ca13521d8c3930761156e404855aa917067c0e9545f833e195ca2f5423833e51c4129942283d301fc0d382f303d1522631387e727bd521e0198088a90b13ec1e45411833e5042493c5050ada249c4c08932a90701f497654818c52194438e8682a8ff1ac42c5547d84620d22973c08325cd4f1e9e38874a7e71c84341498781024fca268c4d10b1525961ce80810a360f624a6c6f90c0225944c3894ca7d701ac9f5546980c219843ef9468a69716dc9a5547b8a6e335aa3cc387032125de16593692745259e4bb8966a8ef089c317845128ad4fa603180ed05a6140c9f494288ab713742ad48d98c7a23624b8c8b90ebe23844b8547582fe051aa13c04b011d236626f9426910f266446c833290e3221c4b48870a8e71cf43e6546589f65192a38c65b08ce0f1aa37c6150e1951961ca866328ca51b61649428a8d7011c0475469a7461cec3d49441117113ce270855e89df13bc2b884f2a8b301bca2c54678f7e148a1dec39b07795196a0d83c8a8c716042bd851ca8c311441138c36a7174e2c4584985808a023a441c985110517de2fb85f328bf0b240e9545d873601441dd545b857213843c342ab85560d22a2cd42128364e8e0cf93a2a8af1aac364545581da04d29f9c669073a105c9f9545382fe0332a28c39505a65004a14941ba83623faa27c17f274d51364378088a89708fc06744e3873a199c20b84e2a89305ac02680b0a88f061406654458f5e1882a21c06328410bc63a0834885db0bb41788348a88323844be543f930e25343004973930a25caa1ec003026950ee0cf8061274719849d154398d5e1b72a1bc393006e0ec2a1ac6af0e1950ce39286650e1950c627a942f858e052aa13c39b284d503ea0786d8a85b223c44d47ab84320d223d3c7ab0bf21e9aa15c0372819509e02a9426a853067c33181d2a84f108c1de5425847e0352a11c8ff28360742a10c3950cbe13e41e4495f92be22e29fbc2c90fd20a6c9b493f6a83f0044010864709ba0ef2a0ec16b0331506e49d88b6a833189434254178cda1f5c289c6150e25143e289850f0b1550563429413a6f6255aa08c24903a1503e30a8780a81b0e4c31984bd0761262e3e787050c4114961ce840f1315148e29185790a494c060419300a817129c29054098e7a191c3105407897e0ec29c0c64709ba4e0293fc39b24fd5016026816b27594f9616993f692bf23844af868091fb0e541e4813127ca23f2a01c4fb1955500632f850307914ffe9ef806327fb25749fdc08910e724ec43942fd8ce601dc1ec42fb85f60cd417e53f9808a1f529b7c19d26dd4fde0cf93eea7eb067c16581d3271a1a1a9f9c51707b14fc600a801102894fbe32b806b03a54fb639e87fd0fa50f4e1ce83d2a7d7067c07682c903a6)) (q (ReplayFast.packedGroup 6 0x551436e55ef8b3a20c29dcc81b0f2a09fc9dc8840aaaf1d14aab55ed92fe52ca984c0bb261157ae3dc884cabd3163c29c85d6abcf1924322883aaaeb16dcaba55e58d8e578e2ce883292ab16744aa55e18662087c15055df8d460822aeec0fd0991116621e8458abb71dc441b55d98c8250e2aebc0a104ba098c10593f9045606b410155d58dca210aae9c6d30d9a1882ad6c5bd2b5957461b28840ab5f1704ad755cf8cf61cbaae6c3550eb620ba4c1c90d1305572e108838304c157262e183712b5d571e3748842ab8b0a0c16055c383ba0bd2ae0c5c52aed56fe2d28836ab7b238422955bb887a114aadcc1cb05ad563e1aa958f105d56de468889cab6b1694ad255b38c8e0eeaad8c9971085248644b8920ab5f1b9c42155ad8f262102ad5c6bb106147460dc82be9dc3129c28f4e4d8e960b02722ce4d1c8a49bc3c987951cfd39367418e4d1dca3b843ca812b0eae4742ad4c43d08dd569e03d802c9c8b1d4c3aa8e44ab4b1b5496e55a3932624342eb55a1a60a11baa6ac66d29a9567e29985deab3b0dc4420959ba4fa05eaaccc67307a5565e2e0843d2b11565635d8238ab271bdc421417d8b8604ac1e1930702f956463ca87a11e75563e96082a2ab1b266cac5d28712755626421891508dd561e19e8236ab0b0cdc11b55838b321d4c41755818b8255daabfd32322b955f6956882eaaf7247426344cf899e162aabcc7a1108155de1b595758f2a2102ab9c27f110d0a5614a822aaadf55bc22a416986a2165c054810102d155c60b4956f9216224a494c929134155b633994aa91c323844c9556b8882162aab4c99112161162ab3c4e10dc55596092878d05f1558e0eb825aaac30204988555f90ee227aaaec06107de198c9c4c08927120f22aadc637007552f620d94bca66f548414c9336a9ef03bc02694f6aab3198c0e8555781e20a3aaaad5330691554e3ec85f2a9db01eca76531f89c24a2a0a7c17f00f24c7c0a7547580f251d2aa8c7230d05553e1c285d11099553603e94a4aa9705fc0a754c5898a5312aa4c865125d551e325841d28b9551630a8786a8df183ca3745118c961442a50c6372941550e1a495418e820a3aa9fccc908f2339aa9ec9250a0954ee02883b8a987102ca6155398c5600eaa9bc64b00ae0efaa9ac099269d54ce35b821aaa6318543028786aa5f18ac328871d2a0a00eaa96c51708165002288c0570779142e288850b0b1554ae204945caa4f0ad408d53fda7fa1a0aa48c6292a4d1c6e328871b08ba5242a29c07928a554a631e841f28b949fe02a927eaa4f0ec41d78597094a549622c890b125d546631e9518a8231974a08532b81064caaa90c2992a41548e0409316882719a420955218c6a06d2a8fc28305f14cde99b830aaa3b01e4a25551b897e53f2a18c0792861104e20983d6aa3310341dd55178e460fa4341551589ea17bc2ae551391062292a48d491078d00ee01d822326f15446020829703690c3646b830caa1f01ac164948aaa1b145ca5f550b80860f8c0da932527bd54262b78520aa0b4c744ac868291ef010c31b9505052e217e47b885f0369541e03786632821541625f83b0aa0701cc213808eaa0305ac0c954ff8092023aa7ec63726f24b3c1d854fb80ee4c5aa7cc071011d53de2708120a943010c1d881b509665282a66c657299953d60309486a85f1c44a259429004650baa79c66300de092422e9406a897198c037871128960742a76c259238319c497f51bfa37e13ec8e044db86fa0be2268c4db09a152160369484a37b53b48c346b384621acc8de54f186e60e3aa77c5db117a24faa76c0df23c553ae0b582c4a9d3086431054e781f600b2a72c4e7077d538e30686d8a9c31adc8dec09704351a2634491bca9bf33bc2998cdea81319b4a0454dd89d204829b9c44b26e5536e1bf8348a9b3057ca6bc5d50325535695d87d6a9a7190c36c54d18cde4bb2a2fc06b28bd533e15c84e8a99b18a4391868312ae1c44a4a54cb859a13f464254c98c521fb40e94111822203eaa63c6270fd21a12a36c03d28d9531631983b0a987137c1de54c1848e07428f2c04b0c7a0eea8e0c50323c946fe8df84f9238151ce14280faa3bf199c3fc94728d1313ec27e91de8d0f228c2b645f38d1217cc34348558122215233fc9570cfd49fe273927ea97f01dc98853f58fc64fd2a5ec07727fd52ee2e88186a97351dc314804112b223c41d854b78a6632aaa54c655078d525603382472913195c0e854778c521a0aa0dd41b285151b62269372a8d3205c39e8814a80f501c9ce54658c4e1fa4344545b8c860eeaa28c69f0ffe20143a48620a8470eec2785409a5761f32a03c90111720742007c87f001d500633b83d8a7ff19a41ec53d381de4f4a4c5c66d13154ece33a93b291fb01b447e53f58cae4fd29f9c3f127fd4e3e02694a8a6cf195c9c753658c4a4fca9aec65729294d6e32d942292ef01844bb534380de5192990c07926414cd603c9334915f01e44575303834e4c0a938c82724e14bee1f69488a5870b2ca34529b8e3251da2fbc06b0bed26661cd9408931b2024a2d498180de51424bcc395280125ae037946c92d306749a1495590324d6a4a9c82126cd20e641c845a92a316f49ae494f88f24d924a3d2eb25f505960a9816482eb05540ba417b82aa05ea419c819106506c60ce81b0836f) (q (ReplayFast.packedGroup 6 0x20dc36f496389f255721d9c3b321c11b2620894a48767287c1a182390766258c7d58cfd1b32012c53e94610d92419c54480e520c12a26216841520d6363482e4a7d9f56089c544804b044e1b248338a7d294a41746c6906b0e5212726c6c6310e4219541f68d8c9b33258c7d580d9258a3d2a6c6d505036533f61a18239143e258c7b68fab19fa36260ab8159158133f6025822714f92b062f7819294fb2a3461b4a238c762014354496381c23eaa463c15d02b222a612c80d48e73258c47a83ae8d931b2402b804b1ea11b267aa804920390ece1a1833907664b14130465b8b72586a1d9c3b301b205740ac80d51fc90ece46383430472287c1d98ac1204215dc2bf85890b0a49c40178f7d1e9218c49bc88a50e22196c7bf80612821196e35587191efa18c4017937911522584364931d12b22294441819d002e006419f8cfd1f2e19ac0f992ff1f0629f47c38a8d0726196c4a587390c4218ec34d8fa3057e0a646cf465b8cb63e2c2098a2294fb3e0c7be819d002e006419f80550c7a3ddc15e8621052e1ce453e8d891296196437a8fa70f86368267ec6510d060f741fe83f1080a3e1c7c58f9300aa54b4a0092e51eee3de427a82c700be5152463c3430472287c1d98ac1204233f47be86310e3200bc0ab815926f222a44638a471ee6093ca3c827a99fb287c025834304720ecc560902102ba056467e81b31152258494d80d901963f0a67ec04b02ba056480e84511b1a093c0658fb895834084560804b1ed216242bf85770b0a05740ac80dd01aa4c9a560cf9f20e62a262288c3687670d0c11c815b02ba4cbc1d9907328c23e7a1d9ca1f068608e4029804902ba056c997802f037e59441d980e11ea90ece113815708a218bc94d8d8d19fa36644b1824911ea0ebc1d981011fde3d340f783fd1ff5288e06e8f72943f0d0c11c815b0672057450f8fd9034a06b4997802d073a2a24511822727fa3e7c7c38f8b1efe595c12e871904923e5c56081fb0d4a3d241f28aa894470d0c0ab83391f36436c7b3825d2076092455680a914453d9e0f68f6695130d0c11c8fd902ba056c0d2802d02ae2a2451090d1068608e40ae815b1fb2069401681ad143e0ce49fe825d20dd3f6650f83430472056c19c815d20422a247ec825d034e00b47d581572cb143460528f9a9fb340840ae81592caa41bc86d824f01963f62837d65502ba056406a815b02ba40fc0d3802d07364342810d0212ca63e6a810c223044e408281fd06f049e091c81f506f8b1215fc2bb85851f7609249934a4782ba056406a4a1f943e0d0c11c965b02b605745238225044e3df40d2802d044e3dfc1a18339258a096c7b9906f048e1b1c556506f9efe0d0c19c857704b63dcc12392dd1591291e1a182392cb6287c83792c5148d42461b1838a9513056c0ae8a89151600b2546ca8d089e112c7c34a8d9f1e11448304a478686056c19c815d02b2096cb2a90d1005a2a345239091151143460ac8a8f15162924848c0c51f8611447b9506f868608e40ae815b073600b40ac8a47151a0ce496296412caa03147f24a7ba58a096a50fc15b02ba3e6c53d802d034a40841118f9b068608e450f4f47881e10341014a1f82ae287c0528a8894f70d0c11c965b20763e6c372815d02b20e6c1ce906f212200f4331806f14f64084111863726f23d1c4524a7b94f643440fd8f6781c23d9a7a3c7112982509253dd03b073a42440378663073641bc01e8f47068605440ab833907c618a4b2f88f511fe0ec41d7946d078e0f242cb8447094a16ec45e891308de02ec123825b144602a453d565f80de198c0ae8159116e5254a12c1d1284a3f62b2dc15b02ba069c01690e12cb64ff2b2ed50512d1596e1128a8b1f560e6c228907ca7fb0e741cd815727fa089c5459659814a28829fecf871f163df431781ed03de3d247cb803707fa018c390865527f9595e7cf8f9b0c4a0d0c11c815b067205747bf825d049259541128f7d034a4cbc0168f87073a3e2c03783e326cd59560ad815d14f629e40165653844a3df2b28c0491e9205740ac80dd019a3dcab27c08b03ba081a4a9c5a912a559360ec81db25d9592e0548166ac93190c32084e8ac8f173c3df81410a4159162d6883725ba1d84b1848e791a2239ab21c8270d6a162ab20c1a9034e096ab1fc13b027e00b2b1ec5b71036054c2ca88bcac77148c29384a70abd58e6253854509d558de15d856aac6b085c13056338b221162b18c6d10d961882b17c7690ef61882b16c5b72aea4d242ed562b8c1e180c3c356298b2a48eaabac36b2ae9589e2ca923b25b2176ab12c4830b6a588e2ca923b2c434b642ee561f8182120c0bd88990bbd21e643c8948ac3b1a341e584308af716042bd8520ac3705ecb0cc8990bb548ee1ab80a302cd447e912911f07ca48eaa1cc7272871449e1fb83f5224d585e9159117080648c2b0ac5ab2c271dbc41b561183ae097ab07d5350b1558362d692dc8ad719240e444438ad6110c264560b8f6e098e2e6884c84bf098c19b825eac13129446e560783ae0bea740c7032bfd38a67408e4b060e38a2740c30906063a02b02c1d72c07505412e56018b9257fe1c1884eabfb242c44f55fb8b4a4b72afcc593127557de2c38348abeb0dc42e28842abe717349aa4e4d81fa3932af8c35702d21d6c44b89952bc9551641b92dd0c82) (ReplayFast.packedGroup 6 0x18c7ac857f14f602240a8886d26f63e9a2bfc011076601342bf4f5981ba3efa0a8c15127f622b2463c0dd1f9122a602e85890cd6438431c86af0e4a231a2c4c58921c2017431c8f5f002249c406e8fba8b13161400883b300a2017487081cb00c2162481d88a91eb249c481f8f6710da1c44a0881d10cc642527b3c02f01113d6639586390d5e3d62454c011076601442c285892076072c02790e100ba18e404388a908661abc392866520de1b622c4c58521c2017431c86c90b1222a47afc6af0e4a3d6633288c7918e1b627a2c663280d231e3578017003215dc81287089153072c008927101ba3f247e694f31fb9162621485888d9300441d9805107ba162436483e507ee420a364d05d07d641822c4c72b0939161602e80112632039c85c41518c6e544202ec08721c22b0402e83dd294605441f883fd1fb241749d580111f3e3e8c53d4465834a013c016405d80ba054656081592756004406e93a71fa90176560808721c2055c0ae805d073a039c232802f006e00d40198f5902a202dc454906a88cb039c02e8ac108ca16142c486c90b0a0e747ac88c700a229ea2c4cac100ba11942c2839d0b123d640288f448b132b0402e80e708ca1614870815b02ba3d1499788a923c642bc819862b0b113d169628a7b81ba3f0a454c6432a55119656084650b0b00449d544658b0a039c02e84650d931b249628fee8d9343841a1833914f63dfa232c5850c524b1406e8fbb08ca162603093668b0b039c02e839d15823d6402785850106021c1a1815706720564962826125ca082418a81908b0b0e747ac804f009a020c463857f1fde055c36480b5043a03747dc951b1fa115fe06e8fb088cb16242bf85770b0a4ff20a8d01d1fea191411981c9056a081a02ecac102a2017401793aa80bb055c0ae80b108ca013c008821d00ba4c744b480dd1ecd0176a26815d02b2018c030805d205e22a47e4446582ae02d20a8cac10b1215fc2bb858501ba039c7af8151264e419c9d541518caa055c38e8151275602d40178051009e087480e862b2cb9054632a8063014205440ac8037290225644ab88f126f60f1c1e4846508c64eaca488011274e3d127afc157212a4eac7af80b5005e013c82e821d203e52049928968a0d708cc8f1506780224b12812c1230afe0ce44264fb58c520eba7d3cfb928e240927c5c40928b53e0e20493229eff1abc33787270e193df697488309ef342aca12908c9eef19b43864f698a3e500a7b1c6471ed13d7e02893aa9ebb0d0c0ab815d016202d402782369eb3056c0ae81a7010600b27aac5c502f53d4e31286829ea315fc19c884e9e9f16841ad88309e974a0c1c54f498b4220c2722c897132a20c2007c00f020d36363db851c958336345608d8981b203747a44ac19b1a0ecc0088e451e923dcc7a8807d00f601e47c58f7f1ef22b047c18d891f260fbc9a14ac182ae05647a58f4f15823e4a7a7c4fb2ab93d2e0ad815700663df4a938f769c8b36341d9805b02ae0ce40ac80e501c23d747a5807d00f601e47ac8f531e9e198c0c881930bde0e3c7af84fb1eaa240445c8e449eab3d4c3318343067205641e483dd07da0f840688f631eaa097431e87290cca0c843544e4582b2074411f80d09b1b0ecc039807700e23914a2a8d891b1a3e2c06c8fc89c8b3de406c8fb49b1b0ecc0388e4502ae05640c8833909f60e3c1d980730afe161403b851f1b1939167d38f929b1b0ce41d98071068601d412d8c5704d24e4461e4a1f943e35340618d6c943f02fc62b43b3a8c2366450f842b0766586c046834302ae0ce42bb858502b206440c98497071e07dc6c68321063608d42758e449a931c745a74a47808618dca96955a943f51841d983431b3258dc0248235143e50e40ad8157067205646c4819103260e3c0fe81f1062a09740a28a47207e35246274e45aa8a1b7a6a4c3b31b325184b0d90670afe161483586730a4252fa50fc3b31b325184b0d9637008e012400b80190686056c0ab857f067215dc19f858502b2181c3018641058613c450f87272c62213c844930f1b1206441c781f1062a0c84962825d207e05143e78df71a9237ec2918e44a1130ecc31c860302ae05640c9906ba8c20ecc6cc961b261e17bc8334a1f876619041a18d992c6e012411a8577143d419e83390bf07c60fe48445067a0ba41ac1f69066a17f42fc846565188ce2ac2b1bc08f1b31586e321804b08420eea85fc3e1217d54b696783aea99f0fa41fa905ca8f3103caa654338d5e50caa2ad4552171518685c92c528ab515406f8f72a8ab039485c542587be41aa938c343067249c2837c5770d5241bc0ff53fda58a4c9a986c761106d3da620e8f68a5e31b9c993527184ba291a86dc15702b2064a868d2f10db541ce18982c091d723ac0e8506f900e20da81dd03b07de0f94833503ba0ba0fec8444f7d806a00c47be502180a658da7fdc6650e113e7e1ee94a51ff610141fe83f11f3d3fee7ac83e31ea93fbe06e8fcc9fb33f641fe840320c13f667ae83f51ea93e9e06c8fd09f470d0c19c815d02b2035498683d69f3f419c364905c9f37190ca1c4f6989ba0eda7b3d2c51f713d4607380e11f1d3d3603793669b43018c1e44d9f8d5e4e526c6c15b02ae15dc2c2811d299e046a67ec6530fc21a12567c643083a0eea544c063011129f61658ace943f)))) (q (q (ReplayFast.packedGroup 6 0x40742c293d2ac1f05bcb075697870a1744b4b56a984e630fab27c78105812aee0cb968902b20dfc141882325520d241098199050609b455d86a50372593c15e96a7821a044c01656a599d20c1c64356a38d7620b2b42d41d2d0a33b2b50c59d0d8e595aa0ed41d2d295a7e3578236ad3b0cf41578234ad370afc16081c702da4a7c3105699822e0662981c1e9260601ec7fa569783720804104808b26055a5613682791c2d5a4ea76930300fe061ab48c27919cd5a3e19e834329d15a3666e812b18495a2e19e82bead0f031c0164db59b6a03046a0565b850e1d22a0ecced18e22664a0e8dc0a69b0a1c3b2934ca83b5074b2d5665850a00b25e5c27917953bfe2ce85991dfd507638282112cca1b6432081c7058a507411a49999332326a722c3590b423914ad3566d8e960b0ab2cc7c72cb153a695494e9069126666768c712cda2664b43968984da09cc6c9567986c259e2b43cced18e259b4b42d353032d26664cc8c9a9c0306e4101499993323802b40c6a10e6959e61af8ddc93332664b2d53d3804e033a4ccd681032e1bfc38187270e4a1aec02e8823070a553c95496791fea0ba41ed81e90372080c0458999086214649f693d30295266617486cd07362664ae993d30f82052ab3cc6bb00ba0e14aa786ff0e061c94369967929da06e4101808b019e026c04a92a0ad070a1c1a456818dfe1c9c39286bb00ba208c0cb83852a9e4aa43d788032ba659fe1cd839d086159f605f817a9a5734ac8198efeaaf355e41614e01863e3802b3dc34925520854310567990460a0c3e18349042608542c280ce9adf35bc70280c11a9d59de0e3823caceb2e340618aba9adf02fc0618d6e9c0359d4b3b8301062206e411e80a104da0d3c6ee8e0106be16741c588e5111e4a1c82e9061105e33fc706874b022e5782b3bc26d1c3159d61c1870304224afc0f58236ace701441df56718046052ab37c0711fe959b664d966d0d760d3c180827906223a741af838b11ca4a1c418859d1e1d59b6b328dc0acd7026c10d56698182170c0bd4dc184f209cc6e05667aa9e3ddc05c42a9846e0aa41a4566584da09e470b81b92a4d598e2e8838510a1598608b8170acbf1c1c310565d855208eab2dc0b9032d59663e18620acaf029c22cc47d08b159561af92a2aca721a41c5464da96603f43a584ee876b0ed4326564b8b7e05eab1bc88f206558ce381872eac3f0df41a455ef8372423415e55e5825616fc0bc55e18372423416155cd8d8257baae3c217217d569e2d0923a928b25142d092b52475567631087b303ca0bdaac3c1c10c4155e619e823a8f7b0abc11d47b38f661ef43105563a3a20cd49cf555d83820802aacc16b0579136e14184daaa8b06e4104552d838e549e1088236aa371bf4380862082fb0da40be534b90364d2a40fc3e3103d3f4601f8fd08e370fa438d4f538cae3d4a221c5650885545e2da961e95130fbc544551186a25782a85c6372a1553f632a9516a99b0fd4a6654c987f25322839c77720e50ede32383b69eff0dbcae34f798c4e3dfa7b6c6351ed93d167a28f78a9f711e4b1954f58b8a5672a72c40529e9533e02194fca96f14f4a5b54c180ce5302107c1a1041d214e0d08852a98b0d5ca26540f8b8a503aa03c36b280d41761ad905ca98701bcaac54bf8b325732a15c3fb285552ee02094c4a9430d64af2549780aa530a4bcc06d12f13fbe3228fee9f9b0acc7e64fbf8c8e3efaa48c5ad106d479621391e4a803020ca0053dd80ae4f72a44c37926aa525c426546187061c1c0ed92bea8ab164424685dca89b167cb255445a646528c11a542580e2080a08ac11502e141ce141811720e5503e1b888409c9b0d6c2d0888f250e059472694b2a79b075c9e654078b7a55e2a01c5c906fe21329fec59b24754fee2e29281132e05e41668840a067167c81953a18b6e176a9cfd38d0c4220941439296a723084441183830e064a5c1429082a71b076c38092be8a1316e4299812b0a1217842b19618a6b716cc2ca85daa6a71c0c05c53319f2a3e4c2c54091a6a605e2007c0910072003a967c5b9103617749a5893d0dca4a049df80bb02f54a0e2ed9271a692210285fc37b2ac542ae3b88834a11b0cf4844c1b9046d420e12e8261012a569a837c31f20d706e4833d58723a141861a79582a0bb16840b3503f86f2324281dc5d5032d40ce0528166a05f0e0c381884aa04b170c426884906ba1b94ad0817aa03f1ed4a22501d870a174405c884d0dfe51127fac38529753fbe027823303913f763208d9e903f00dc314865501124fcc437886d11e24dec1d8852f1b41207640e881f12953f661958329125d3f5601a862b27e53f46260829d020d3f3607895409f930184a444fc391e24c74a504fbf80aa53927ddc42729f53ee6021863707611196039933082bb056c0ae84649f4f1abc7d1c66f0e113e7e320940e9eff194c3ed86849edb0a740da471b80de1c6a7b3c011261d3d7e9c681d09eb31f9c342457f8c6e15fa7a2d4cf21060f8c8304a7b80de3d122bfc0430afd231e037935a9153198c037871127420742364c0430c6e4de202ec05d0d920ecc9d580451ed91b2600893ab1581162603d93a680bb2b0402e93aa8b0b00849cf457f875e4b3c9bc4151883e516a02ec0110766013c028802f00ba43842c2858911521b2483381f3118e) (q (ReplayFast.packedGroup 6 0x944443572d8a8e4a22b95d29329655b5e14196d6ae53079c61f57258b9e05040c357218ce61f3ab8ac36706de3a82b7dc6750f9d3b1e43389a095772aecad34ead8d461cda73bc8972df5364e70d8cff1576364a5e5c5830aea13aa47cc88d04fb0dbc940967c83cf09f4b9094912e42055ca80827d2e2a079c47c947c83cf09f40dc97152a4e1b3c36a8211046a2084b90815725321dec3b487712a0239dc0cb838125522f2c0f34e7796722cd47638ead1d8a39dc310849128c2076c76482010f2a1a5433384a124bd5c56b9296952e295c9e2e8929eae4b09f4b9097238daa5832b90d50103315c7e45d838aae3b01349da571b8f2e1294048c5bf01215c5eb678198ad1311f4acb55898b8256229e9c07100ea096a0f3c8210b5a4f4c36782112e1e59e4b2596892c5e079c12d53d3ae2e4f4cb8cc33d056208dab8bc23d057605c2b61c8212a9e02e42e8866d2d855c5664d950186360e3c0dc831b066a0cdc1bb9500ab0b1b54ac2838ea8fb20842d694912c1a0ae4156947d02e15c4e1df953700a208d2b88c375071d5c3e0e296d8ae1b184430b8708adbf0714b6f570b86f20e3ab84c01900560472b5cc78d024a5ae2b83c6d50e5d058e0528162ae0b0d6c81956f38dca57d275bc35b252909f613e8c9b2de60e34b798377066e0cd475b5703895a1ec43b2965a9d6f06e4a804d659aca3b140698eb6ae030f8c88c53fb86e24feab7fc31b071d5bf614182f4ade709f4b798c9aacdf01ccb3755e182d65782b79c31b2de55ac61ad85a12d615bee4ca8832adf33dc4b7bc0dd1fd15bd60588234ade709f41c78c9aa3071e5c8c156f18312301a7f2c68f0c4136266c48fe4addf0d242c3809eaddb1ba467356eb9336501ab65d6cb22a55ba633387ceadcf004c0654d619ac231641b396e69ac335846ee56e799ce3094a968cecad6f12c42c54e9d8b7e0dc4a03812b2d6d358674e8d611d425b961b6952cadc70dbcad642af855e0d22b70c1c502260af2b44c0ad2d115b7e0228234a7f7084412d92bf01761b949fd8f54adbb071c83356db802a052ab52c1e504b95a260b580ab2cca0af2a80c2bd2a024a82ae1c209040201d49e051c180ea4702ab1c047058954b6374967d27f749f4afa5391827a570a13ec38704f94dd63dc954e84fb09f4b484f11897a480213ec27d19d53bfe1c0929696271b4ca96427dacc208440cc815705220d3c0dc96d5254208dc05686d30d9a3c4418f86a32d0e4dd40d381db04fa0d9477f8989132a21a41c593911626558a9c8c365042206e411b86cd0da64fec4fe8c2507024e7a77fc1b91dfe045cb444f11acc208440dc82370d765b541a796a527220d941c588e311ca265c94388310ac216744208e8b0f2a3c429c8d6612daa5a940cc8211254202b40dc823702ae0a4413e944527220d7c1a792a32db54e465898b1127223a82b6dc2370d763bfc41685ab022e1d2c27884ef094e157277fc2370d763bfc41856d9815a08d2b6bc14105f159861368c58929716acb30479b8b3a113c418467f8f361e7c4a5867eadab0dec10881b90622075c11b92bf0e4a0802b36c0fd2cd94c0e2e8838526055b4e1a7882eada31f2442856cf8ee252429e9c15727a60d22b66c7330d4a126a41fc6d521550946128883eaac7574c3b29562ad97035c88956c9837208f280ec0b90df64072791c47d1e455b1e2488f04ad8b4fe4103542da85a40cab61d29f02455b060df82bcad270e0c383825d0cea598a981d3032d26598ab5fc34d20655af6372878d2cc5564e2e0959291d701ac47556bb86c659a2085d6531345041624583a508ad000e085800302095ae6a0796b7a4fa05e2ab2d40f2aca05e2b5ac6a30e5d5ace0d59664ad370d94b4d5309abea4c247aa56b190624ad482e56af866a0af2b56c827042a0d22b55c1c70eea0afab3ec5c52cf95a8e3728730ad3726244ca93fb2ca55a260dc96889b27364cad38cfead2f11fc1e1846aad130af4162908d0e965a8ab43c6a303720802198c20b046d0946198825105ad5a161b6817aacf3056c1429296aceb16841ad8abb02c9592e0649686a9d747d48e682c9241950763e482f891c3255447096a0a69b02fc1b6964aa3a301ec0674abba56a52ca4ccd3b500224ef213ec19719da31c44cc941d2d0a2aecb44934d03320e140ac88232552174413e8349042a4f4cb3a966323a25a5ca7551d18e7a4742b3ac6ff070a208c0ac834927a6085495485d12a9e474439e94eba9d655663699676a9d75a6c31087810b564a7a9e9c22d2ab109f6b529679069e0cf41c588e5250e09f411a82af02e21634aca883084fb0d3cb3c96a504fa53acb31878d0716238c4668285050e0cf40b780ad015605acb5582d9024a3fd4b3a86d327a55aae1368ddcaceb0e140ac88232552174494f802d2cc622bc03e96752d2f1a34b4b56758fa6574c2c286b90b02147c2a287812bc153ae37f86fb050e0cf41c2815910464aa4a7596ab0b0a18840139675019e463aa75c33d0dfe1bec143838502b2208c95485d102de4a7c31095d327a7071c11b534d870a056441192a90ba24d3405c81990df61bfca75969b0eea407401593d2a9d70e149a6815910464aa419e828527a61dd40e394eb2d554f4eaa787b701721bfc37d83850ba216149e9814b030d5aae36981c704754f4e05c86ff0df6) (ReplayFast.packedGroup 6 0x75c1bd92be82170d940855781ae52039407390faaea7466c06e912296db2db40ff5729a2e603848914133826606629f4d123236647d492f924127d24732b29c553011d5056412828d06914c2630d802b051d3d0601180150161399601180b0826704cc0c94e63a502265c9844133980e079c63883532f6e079c10f81331cc605641ba821110420d2473297ad2f623d02732c3752f621b547324f41911a265c6438cc706d61704bc088410f2a3d02732d527106a4b740de87412f41398e1ba81e7282a3994727835b2f065c144cb8897132a3d2435d92a72a4e5ec40dd8e551cc64eb4ac097991c615056a0a9652addb1704663565386a65edab09d05d19d550561ba888d132e5ec466385c1282a321c1b588410f2a33a2a0ac37503ae0c54a0a9729257d34ae1a595b884a30d4cbc78d2a826f16f4ba9413384a2064a003c137000e04ca966c6a50e5d4a5694a94b301fa5e7277ac3552b993b16bc792b5297d34c635393169a5356dcb294d21834a069c1004d09ad2a09c4762425184a2066267fc317071d267e2d4961284a3079c63883772f625eb4b8a825119fe34c46848d2901861bdc2e08845133e21946908e05887a11f42374251843e5eb41bb82512f6233b46c98e050daa4b7441a85a90e964b32702c70f1dea127c702925aa59b0d4c6438cb919a609fc8198e1782024b32702d6ed1c2e1b9c702425183ce094463857bb819e061abbec04501615b3632b948a84a3301cbd68377071e0c84180815306a633b46748c8718b209fc1288989254a33aa128c81b0f2a0942adcc365289b0c241c553b991c6265cad64e678f2a399a10fc21f187d3eb635287369d1f0804bbe8206843f087c0cc4e6786d60c1413f81550b8a503ca7a93b9133a02ec10588d12b72096a153c6e504b9087e10f8c06853f1cf43e7421f8326028c1ab829f2e66079cb419353016a087c7278e672f665eb4a26859f1cc638c444688930f2a0dac4cb890b1caa170422c88450d761b94b66872e843f4d4c10f8ced06d65ed210fc0a31f5a5eb41ab80a32f6e2244465889312162234b8883012f76028c1ab8153054e3a3c13f821e9d1f3a2c747859f08b10a9e35d8225106a1d2c15357bb820232e46698cc70b3e16a4bdcc4590d764b72bdbd03319715ed6bd68c86af670dd4bd8c321071d5ebe3b6883aada30dfcb6857ad86e65eae18a838eaf531d5c15157a78cd21882bd2c011019d5c961be9724af47040466957a18b521e1ab8ad7151bba0dac70e579f84fe321ab01c37b03ae0c54bcf88a11342503cafa878d0dca580abcfc31506e217147aa817901760494bc2d785217d5e763a5972caf271b943975785867a4f3214fc29f032556de1ad95b6853f0a7c0cc4d038692026e12b809a853f340c675421f853e087c443577d809215aaa0ac1d7282a581c0bf90be9a07340c1bb838eae531b943c6883c9b2733a41828c869a07079c681977d1a060c8461f82691b25434632090d09a070c8418a8c3f1a064d4cb944d0383ce5e4c6818e671cc638c4ad3978511195e4e60397932b4d5e6e9528ce885d70bac12d579986e65c949df8e5d0dca2542bcbd281132e559419e9308af2b0844959899b11364c22bc9cce92f23225c4ca92a49b2738643aa8d92af1f0d4c2cd810102c95e36472978b86be0e2a959c35b0b42223c94392b2a6130dc49845789ae0a4ad4ae655e586d25792bc3c98912755e164cb95811ca95e0e1ad85a1111a2624959d05d256620c2bc0c36b2b5d56de4479287252a0a6ca5942d9825616fc16c95b702f15dfe0f38c70aefb37441348d9caef718ec3c152cda59a0a8a3b9c7730c4139de2d0835b1cee4172bbcc025002e02c2bbbc3a1073613a2b2fc7052cbd5b6ebb896db01655dd64cb95d0aee718ac0da4f23a74e01f403884349e1f0b0402982be9deb3bd47918f0eaee3006c00880b2aedf1f4490c40af804e0064057576d8b8a0dc40bc576b8efa16a441d4f5586e23d529f8d3f126ed5bce059817083cf079c18d96f2a50b085c942576983965d9e37280bb04bd37066e08c9aaecb190436d57638cea1f4abb0c795018253d2b79d6f303cf079cbafcc3f04e6326a085c10b10855d760d481a704b9566eafa83710b8a566a2c4c2610b120972b20c0cd2c815d6e03893a6aeb3191436d575783b6097abaac6e510795d4e3d08844aea30a0c3ba87652b391eae41387aaae53301c4a28ce6ade75c44b94413d932e5bcc40d836902aa4a044cb8f5505a202ec443820b04c104e609e813900595d3e1b4966885a30dac2e2940f05a205e2b41c27719cd54ce41296829a5f013402782c49a1334bc68487951a61026e04d9532ae9b4aa4ba5c5ad02ae5834b6186af01715d260c48c9aae8f59bc0475733ae66316295ec73d257a1e02a0ec38502825072ba2c4a709e213b42a294a2ae8724a428256c182265b025b6c6a7011d2da65b48b6d00594f0e3bb93c2ae771ddc2d5973aae635cc462c55658b8a0dc494089972ac957f6afe8458abd70dfcaf55741857a1924160573f86fa0bda9c8c37d27215cf614193c2ac3f0a0cb0f5587822e4f0c16282872b0d5cee08b972cae732284199573793422112b9ac201041201d497f573384d230fab98cced19d2321c6128795017e53d2b97c38f06ee064ab7ec1412df95ca662c82692e5109461b38997119a))) (q (ReplayFast.packedGroup 6 0x6b41bf97ab1b814c2641180d107065904425825726120d22b46d68d190d4c26984979aaf97583c11a5425a84a0332be4d7c527b217343e286050e1a4d52a44c823253e52229c9cfc927265392be3c6490f055f1639e87830c064fb2453c089114e4de2be1c31506360a3ab73c0712dce023abdfc6931029555617783489b832cd40cb4d0980460a24aaa4b358266079c0d681892a9e02e4336838502ae208c6e092a92f862cd41918d0904221c141a497bf05de1d149848ff5131653b40de863904012cd60998189035a208c1c281571b82342410890bf06920a246738279166a5b660dd96d8af8706b441183850266055c6e092a903ce06242e880b92a9e4dd43d78d0904220d24bad930901f2597cb079694af8316ac2754dc1826606246e0574d870a055c411974c96730e149ba960b02950bbe1778b38ad975b2c8c757a580265e92bdec01300220332065c023003a032abd1d33d051d5e5e36b876d10695da6b258f76967303d4bad4b3596722cd4b25575b8e8a0a3ab98c305242d5c5613f82d986d20b62b29c5c10186594ab41c5a925b959f62d484e8abc719043c441158b5602b408a413786d604daaebc36f2cf94f069828e049d43173ca054e9f86f65e5a745c7bf028d395613f8e0c9c9f0d2c1514e1d80a608d26e2c2892eb506b6b4881ac9acb0d3c4184d618f1a20323a1c7b1095a14723a0c7b10f76574a16ad7711309090612082d4848719cc3a141ad9ac2326c0f38c7102665eb40d6818904865244b0686410d761b546e29711060220840ab837525521b2c3a585ad184a05546b28c8704fe33b44fe8ce9187e206c3ca83511c3a22fc46488590546082c07e834902e21d04310951b0d1e076caeb4e1d8b8a266c44d88cf108a3d54bb482d69b8b079c6388e4f1caa371413f881b02aa5c54b418c59187e15ac44d4dc59b8a09a470e4e559b4e09a46ee4e4f9a9e09a46a042438266079c1218c712f5a06b40c48375184a33b46758c8719d20d547334d6586d20dc47504243848604ca2b5c20d06a22162121d7ad035a0624b9841adaf5a079cbd983210d4606b42d694912c1a1b542b581712042082410095c3008e470403a82428ad71a8c7f7977104120804ae180452382090e40a808f08561cd20d6cced2f5a5ecc3518321035a203c3c6881b03125c540f38c250b8a5a0c44d88a1134221146388c871d3e09fc0aa8859048631620d6c56b06421a8c0c497ad2f66079c3a58d6527821aec61285c52d06226c44f88c9250e2194745860f2e6a3fbc0d681710b1a578c6e88e4f017e3954b29c6f71c09578e67582a586aa20ca0d6c1ad0e960a92745c1e72f5a5ecc19086a32f620cdc3a586bb1aca1e242d59653035a3fbc0b882a581fa31c474582a51d3f0d546754e8b864e09fc74f95e31d15594e11a82090402570c05680752ca620529e0d7150e5e1cdc76497a3184915ae676832103125eb4bd997150d46079c61285c52d0622844d0856b101e1e3442286e50e5e5edcae181c9002201249e08206af6f180c32297348ad75eb4bd983210d46079c6b2856b0dc2185430687892e6a16ac7f7902102e15a0eb8a967d18b115ae351872f2f5a5ecc190971503ce35942b585ab2d0515aebd697b306421a8c6b287370e5e062461281e72f46183cb9a90210ad6013c0b857a38dca17140f387891ade3d5445089a1108a1e3440a855309355a0e3c48ec98c1e144a6b2c6030c925cd26b0cd611d925a0c6b2575b86324f32b41c1332c1a52442d6882103ce5a0c36797ad2f4637ae320815706ea08449548deb06921d047e6862102e2076c7f792bf04b61994bad57a3af46339abd4c3511ccd5e8e1388c5899ff0dcc67f57498ba6162a764d7490265358609997491ac235966b28ec8ad7307d440a55cd86f6075c1b885c5279a5ae417b4d61ad0633ac0f38d6106ea339c6388ced06aa08446128e631312573465c4d61af5a3582b41d683187d5e6e3a0965ead8707ac11a48e784fe0d7cbc588e705ad50b6a169668ac83009400f9640ad2b06f411a4deba6120d22684d6951a1237aa95bc1bd04793f960de82009c2f1a6c7f24e0d86a6385cbc74d93804a007c06548cb813a1102150c3852d850946aa0821f804600740674133833204cc10f81e704a208441bc882303265eb40ac92a906924c2410896930172553c38287450c420a3c0de8023002a5bd2128c1931b2604cc10f8c0703ce31c41bc838f06025eb498197b12f3616a40f3835304a25e8c44888cb05425edc70c8ddd1c1a09fcbd442a186a60de41c783012f5a5ec4bcd85a92a9e1b5495b883504261d2c39e82a10f0e06b434d823d2efa080abdbc27119cd5e6e1bc96c39046056495492dd0d9e5b0a9ebd3d709d9364e099821f2f5a301c6c98192ac271aec11e557386ce55ca150d79f05414ade2e893550df6553c37f83791046056495483492f7e4c2436992b69b27079c63897a12c26364c67552c18e821e0a95bc5d12a9e1d14a444d9398b2208c1bc81591b264adc105881906a6054c643836704fe237cbdb52b786a633a43aa979b25824adab09c0a12f7a584abdfd2a9069208dc9848745037a1882bc4c35b2f115ef644b97b7932a5e6ebcd8ceaaf430de4bd847478e8e12bc1474133826633b2bcac3752f295e763519706af33075c1bd93faaeb708d4bad8202af07) (q (ReplayFast.packedGroup 6 0x4834b0d95292426454c0d988a50e225304a7c918e884f2004788939b22263eec90187ff241e109c02581f523d201bc3319503238a521448088b9011e01c40e88247231d540e78888012736444c025950281c7021c8a996cb01c6104c906539b9e22200407091532a52039c9064f1190021fe490b87ff241e1f649008f11306660fc889942b11e624b407080dd01ce454c8c7920d012a104c901939b28a647129cdc4fb0a814a6e331939a8e73114401e8739253560fec1987f910021ffc9078f11240207ec35191d9299e087411282232426454c36f9491016960ce40092010ffe483c33383dd306560f691583e1248160ee900923723b6471c8f682c905320c2ac1cc75f0bf2543ac1bc2250d914e669cc81b4b06b010c0db531980ee4c62788cf11242d55562db95552ba160ce1f083fb222652ac90158318b4613a2c17d1ef07c247b2c16c5a309d215e42f84ed38926123c769582b86d660a62db97fab04f0cdc1c75825a3c20f848ed5823a2ee17bc8b7565d8b4e05c2944c5a30a864a22b24c33d2cb951feb2486d9104e51fac10c5b7069e0d942ee893d127e25244cb928710d25744417838b0f1a1d2c1808812b03f0d3c9d09283127e25249438869303b5b4c3ef838a92ff25fcb6944458a721d4c2ce8819094a16ccaf4893d127e246c94384c7105e20ac194844511b9606e3b8883ab0330e0c4255817870e5992c0ac5df26b256e2c09c3712b5960461a5944cb01f0314ad0580d8b6614cc2ed568786de4a0a0b1c59f02c5565618f9686903f018c40f4a89806a2a22ac9c36f2b253db601f8f6c86870d0caca805c916301bc45852cf86e24b3aa17c079285d420ebae9082a8a31a4ca28488b80de222a284c7970a113df62c98f7cad675a9cb5982c2b017324429b8c96b0130dac6eb571f869a5c7aa0ac15b28295b7631d96dcab6316dcad885daafff145cbff547b86ca0d841af8de28a7b14f4a3d580786b220bac02c35d06915c7eb8f81669abf55d46af58038b6e16e42d98d809e0302fc7805801a56a2552b42c0bf2d0943de06e80d901be43da87ac0e701ca43d2bffc08107b15ff633b8620aaf313b4275877f28b943fe1b8934aa1f343e487f80e1226952deabc83b8a32b52dc8ca50f981b2037487c5555aaaa2682bfdd2710bb956c6ad8893caff3176c96d8506afef16dcae857f58046005405957ef834a5fbabf9c5ad107513661b2934a822312ac0884287850e1362b0fc1592c3d5fc61d0861b0c221f3c29357ef835208da6ffc5910b1e37fabf6c5930b1e2ed2bf5cd2f0fa9386eb5396b31c355fa635d805c90e321c40984f619f2a03847b057e780f6081abf2c48f2fc7124c65257e18c7618fc15f57df8b1e58b2beec6291e995f6e64b852b19315f6666c852b19c534762ca85910b1e3472abcc0572af15f5e2c8858f16c95f562c8962c973f5f542998539173d5f565d5852b17795f4eb17883aa50716dc94156b7850a0d0414396b6afa35acc16082bf034a5a9abe7c1252c315f360d297cc94f309cc1368a7882230a1408853a98efe0afa3b5c5930b2a164469244d98ed64ea2267c4d9099d5f360d381fe951b2a3487056738c8659cabe5c30107155f262288daaa5d316e497457c5913205e2b0cc5b92c3205e2bd5c2c9266d59c6b3885330a723342a6dc8230506536abcdc5b30bb55d060bf80faaaf3014402a9578ace333842958cd6accb17540cc564f82ae576695496650691555648685dca96f037406f911ca913183c3018780a61330a429c8c20a54741841a792a2a3a716e41b191838bba22640bd4f499e9605ea780c36d0cb5292652e8a4912aa29ca718c5930b22163c7804e1b82e200b42b880fa9c33325c29c8c9e9bd7310c2998c3c9bbb52dc670853119593746160873d2e82593a6e1c90d0bbd37061368db984e630ba6dac5b30a09369e00d96708ee7186c30887d28ec71d8c3b94d9d8c3618243c34d6f82b255540c34d4fa9225764b064d418b521de441b4b3586b6223c943905d1e920284b0948478eae383216ec27f0ad506b61a482dd04b504ce6e0979b166a04cc0ab81ad10460de41c797a106020c6c6b785ad292258343208847109a212c98485cd0d5e0524b468ce704ee09c46a08deb1b6a369c6dc91831b8535066ee8e131a9e1e5c70c4847826635bca48960d0c8216b40d68379071e0c6c180882302ae4aa4bcd8b350f1a1cf4673948904ee09c442385cd09ca353c6a0825e9a9f37446a78ddd2e2a384a6b7c1ad06f204cc1c7831b2f425e6c59a815710463674426884b0b9a0524b468d6f19ce09dc6748ceb23aa386c3aa91d31c6230fc8c2821101ba096c0f8910a9c634cf412b95429c3738c43cb8e5c9adf2cd4bcd81ad06f2367442685cd2d1a05240688d6f230936760d6837902660e3c18d83012f425e6c59a8157104633a470d8ce704ee33acbe28d411b3a518410895cb0692211c3a297c90fa536766da97ab1b395f261c781570692096cbe181eb095e5f2c61f4d418f1a0de4411933d2eb60d2412b821126aa369c6ce8d410b9a09fc16c8db8af8b386c09981ad06f20e3cbcd831b10460de40ab97a10dc65f1439e87830b56129c2e686050b165f241a4821708815f26be180230881386e59a81ad2f425e6c1bc838f063633a40688d6f2f92339c1388dd11c365eae3aa91a2af37) (ReplayFast.packedGroup 6 0x89432a9505103d33ee24b871519f6453489b9141150a4c8c314915c99f71c543128cfb228e44c4542c067150933ee31284970e2a195467d912d00921a0c4ab937b0bde4ddc89a9485225533ee312871500d2453c542c24711a9207624b94a7016a1c9c38a81ed103a45a48a18655016a11d4315868312b24c7440f822522f9207e6d58cfb1b5a06c49bc86c9087a167c1a9803f2ae2115240ec81d07da45a240ec5ef22f1142e2f7916289ab2a1405a87290e4e125c23a86e50e2a13542858de50bde02d440f80dd0caa018c1ca9823229618947a988d512ae09a49bd8dad103a4a6a40fc063103e3e1c6d58cfb1b5a10f42cf84552bf6243c6d88f93912e5c127c3c2691f0e45348a28225264644fa7c3c8d50c4a45f26f2c729016a45ea285c3f11f75135605a8729092e379487c866f294a0f4c00d80110b8e4d3c7c38f991f2e142c8ba83fb09aa456a285c5e90a153e1e1fe84051f2617a42a183b91f123e1c2854f938b8e45647ca8f9309ab0ee41dd84d50c8e4a2287cd1650bde10148b14de5950a02d43948727092e1c546f24fd1921e225ca624de581ba37948b3954d226d379606e8de52a9a44e26f2c0dd228e459489880610c4a235411f826904da03440c68da8950b02d424b930122d2125c3938729016a1c548bd83f10caa018c1ca808708ea1b9406e8a851fa21894341895726f652a46d0881d04e608941348de50bde43e4896881f264644ba6f2c49704b203440c68de49fa3021cc11881f2afe0822542d17d01ba0fc432a8063072a1b94312868312ae4deca548da1103a07ac7e8481d8b761a0c4ab8a851b5633ec40e843d0b3e38140a98913111e241c45e816308aa1294a5c4fd184e60894134912d29da096418a8de49f770fbc2f791749edf0c74b884f6b891a1b047be4f678c520f8c9ef4f5f8cca19c4101475f897a18cc3af496f8cae1a1246ac6571ebd234e2e2836f26c21bdc450973685d70cf417548cf86ca164cc0f48a78dd24d2a429c495017e17e22fec3590d863df22fcc5b90b26460a2fbc0c10906474a29fc5a52bb51266183978a884f0de4426430d81da010408142db844a229a140d2972d5a1c32005c0e310021fe43ff87d907ba1a8c00582db05020c340fd81f523ea47b48fd91f723ae12f4c1780432a4252f445584f5125a1262186c7ff00160c34200d18f304a446a186c3dd00160a043ff939b0826540c980910e85031f643ff87f91002038c00582db061a100416d922b07ba0a048c98247084e037488b4427a46e07ec8ed82990a7e109c98c9220884f198c9b59377238d0a0691b83dd082648848c781fb084e0a6429f937705020b248e3453fa46e011c27782c5276246b2200c7ff0d46002c1ee840112ca127478844018fb21ffc3fc80e30d46002c40082db061a0f841fd83dd0bee12f420081fb2736442c88d8413059201ac8808247039a22d4496959909ea126629f85d5093117de3ec87ff0ff2038c005880105b60c341f083fb248e497498c912888031f643ff87f901c6002c40082db061a0f8425e8401084e472414c85f688031f643ff87f901c6002c40082db061a12f431983fb0802010c14c95210bee229445591cd0e2225bc209875f230a17e4a60440187ba199ca55910c861b0f749179265249a0c348c791253066490a186c1fb23ce010ca9088a50e220c344b292430cc6530ca60823f26364672186d7ab239d0b6e1ee847527363c440fd81f5297a259427a82db061a48bc93291e7239e010c164806b2a4222943889411039a498c123954d23390c361f9923723b660ec8e388d3059201ac441943d266d0b6e8f683f323ed002e3ff800b05b6100418691f6880317f41f38401307e07d48f744019f761004995910e8bfb47d4186c1f5265660fa16dc7ff00160b6c8f2983e85b71ffc3fc800b061a0b6c1ee85fd2646479a2fec7ff0ff2002c18682db07ba17f4200932323c517f67dd87ff0ff2002c18682db07ba4c8c88645f785920c2c46985fd0e2217da186d26524ba10047dd912885b7038c3ff800b07ba259418682c90d3e1f6414c863505b60ef4259830b0bfb2354469896d0e2260e2186d1cd239e10047dd910a85b700bc99b400b87ba0b6c00583dd0cce3d9a16dc69f0775002e8f287ff0ff21f6434f80e3001620041ee932303fd0a069b49428801754a41ee81f503de4784c20800b00aa0eea005d83d05020b6c88490fb00723db499b88ab00160c3216dc03523b25482140d1c52249002e1af88ab12de21fc452863503961e348ec8f6b1ede442487d838909823f44111875f001603b414085fd22160b6c0f488cf047e214c42c51d9915a21cc54491d8b083499489483ef248d60fec1f984124860fac926584187de1004920583fa24a448c1f3911aa3c344348f383ef23c13c46788924124420fcc921583d852e0a648dc58338826540e06e9502b04b48841fd9242aa0746741fd9192a7374e6c88b912507e6448a9cdd39b08020fec915539ba45e0fdc926521381ba46728ecc0e122d147160709178a31f463c89283e5245d463e1f083ef222d444e9c5827a9e233c4491783df24993c461e083e73079109ec1291e681c7109c78888010ffe483c34f918f00a2012c88983ef01c6480a8c7d18f222610041f7920d240654ac071518f87ba3eec0fd81f5240647648f483e70cc6))))) (q (q (q (ReplayFast.packedGroup 6 0xd0419d81f700020bd46f2937b00922094411900300d23d94818948500da25e481b83c9078e411427a87d70cda20748208fbd08ba01c481a842b011d01a600081ed200607dc815834106760bd46f2865d12b624b44b980490afa160c0348673208a150481b85212995150603b8419011d01a62a08077073a209c41281a51b561884816864920861fa40349045059a1cec3d484f509fa0f6420c903680d3209441187d705fa13d40344541873a209c4128823034a193c3298dab0c42411481686490fae1f3c17e904309ea1f64034d037097a1502000c1ed03ee19744ac88f10002193c32b88ed1ec900066f28711104a208c0008069292a0744a45823f058e3e047c586730a37146c3eb4f8ba6f61c44a08948b058e074411f94950b0e20942be85751046160c7c587d70cda4c849934f8b89ea0f249908fca9f030b1c0fb8f8126423f027c0cde50e224e8c9908fe280d300040f681f71bca4dec19d834100d240c41e484f51f163eec17b8f809f77209c1a2833b104619b47c3cf870e253e2e40e933f1f793e060f684651fe240c40fb8de50cba2564478937b00924114a1090371b4e1494212842b205a40d4020946d26e63e0481e823301651496024937680d307b40fb902b0cba256c496895911e2012419d834100d20bdc82287e311da180c7dd8ff11f1640b420785250966558427a85170a8240da7c5d4411f1640da7ddc07308ca0f2c04748ed86820cec0f681f700d20bdc1ce8049104e20942ba8583034a36ac310902d0c92070482194bb1fe21194077851729b901a61ce88270b0e0d1c2be8575034a19cc17e8965048636ac81b84150c8a19248169035207a0eac821400183da07dc6f2865d12b223c438888270b0e20941a3857d0aea208c0d280011f7601a41ce867305fa146c1218dab0fae192416388ed206e40b4a06904291db52540e7823f266a3f4c7e2940d1fc101a67dd800103da07dc6f2865d12b223c43888827104601a4037910d11da41b41248db1212d41b60e782c7264123b61a288250676208c11f825d039e19b41638dab0fae417c28c86290762422c25988ed281a3fe4989909880d307b40fb8fbb000219744ac88f1068a0cec836825d0cda36ac8168fb50cda36ac816903100d23ef40398827104a208c0d2817f274e03343848f81004e546c2288645207941b6818806926363ef27ddc1ed03ee37943888fbb20da443481880691f794436a4a806f1f9541b61a0833b20d9442e825806f20553eee87c8fbaa213097499050f986820cec0f681f720db0bdc4574fbb9f7607b40fb8de50e22012483694951fc60b2c7e0506d9f7a037c81a841526ed3eee1a0833b03da07dc17b80011bca1c44413834510463eec12d906d21f2525412490531fbd43e641388231f7a093c8299040a0db073c6ec8fbd082a037c81a4fbb873a0d0419d81ed03ee0bdc6f2865d12b223c43888827068a20940d28fbb039e4c8412e866f2a9a51e43108415205a191481a93732079414e33787129f7708fc1a0833b03da07dc17b93209f2f1f8c3f0904e9f171064a864f87a67e096a6f2c1fb03da07dc4ab865d21b136c633687129b57209c41281a50736192c31043ab8c5a12f422583aa94f708fc389465d8092209c2c38825068e15f42ba81a50cba0e7453d864b04861884327866f1b564d94a638db10fda1f8c863938121d536c62f993450e4643747c590b09b5741646d58f79209e4e0482b4a7b904e208c53d902b2092195ca40947720aa1c547d14a7b873a209c2c38825068e15f42ba81a514f6090c310864f0cde36c483a90790fc64d126d8c62929021a143f190e69b5b4374a40907094f719143248a7b0cae40f4821872128c929ee9b294c721bd197602488271046197453d8f651b6208fc82d8de5205a36b4a3b866d295d379685194c3116e23fc94d84f5210201bc411862928ee3d9c9ae87150fb250248794db19eca208c6f290491b6251da7b2c6550cae40c26f2c82710463794336870b0e2a51dc8404de5a1e6208c3f185f31b631c543874dada06240b482287e31ecd29ee0248827104a06941cd864b0c42193c3368a7b205641149b287e3207a17ccb0d8723206929ee53d8dab26ca1fb42f987231b5a5164849961b210936b6936961b216936ae82c8cfd0fc218942f9872319f529ee53d806f1b56413c82c93811ef2415a6d5d3651b562a14863872327e929ee825908b298e4e0484c465d94f6412c81890970cba4d14a4094c70fda417c84c9381211529ee8748655268a1c74a4086830c461894313908114f653cc67d87ed150a36ae21283ba99f7414cb0d904c950b4304b0d90a894f740ac82187ed270240da40fc24914f520769bd8711292a4104a3890308a17423c83683e51ec91356314862720ed0ee639480b522f6135405a83b921f5133603788d4877302d439384970e2a529c40e83b900e2509c266881f22ce45348ae86550c52142a40fc0b5099a18948b4914f0caa142e341895700e2512c009808e899b01c4a1384cc8773207424b94a7016a1c9c1dc881e899b142c1f183ed0999142e8aa83f90a150ee6a53916907c60fb41dc84cd8bde45621dcc04b07760ee430285a31f5e3eac8bc85e3284e13342c5801b0881207e05a849708ea1c5467d862b1b56195c5428683226e2564112931d103d36ae315914d228e) (q (ReplayFast.packedGroup 6 0x1f641d892c712dd2c6603094111632372407390b09b932c645a68dab02a22094410866d01c23bb46e48ecb1ef239bc7b08fef1f223d4c7d24f61904a208485690df1ea71c8caa997c69cdf192c4138821056e06e437090de9b932d340a8865700c2522ca4a8b191b5619b47378fc9047e3bb49f280e1058e208c4ab937b253613d43cb87a10e1e3d4c18f81b9063637241338ece9ea705440fc8f61029e3d4c7ba4f619ef63d4e7f787369ddb039c85a4e6f9b5619bc073908496330184a088b4d292a36ac7e4823f0cae39bc4ab80e11ea619bc3368b191f96426c7c693e5012a50c48044b199b562d3432b949500c25044737895712ba21cc0708f530cda4deca4582c71f9208fc0a88001068a208c94d870f0e4e2c647b0841d2a8e3ea411c87970f424f7418f8eec9ec352548638f611fa64f9404a951d20192c6694d84f50cae5214a729443202e3ffc58c8fe29ea74dec3258fdf1f42551ca9580952186425ca25948500f2404a737c061282236ac325805707362d340a881f90002209c2c38825068e15f42ba8821034a3b2c737866d0486437484b8acf21861b8497d8e0121ca1ff4be34e6f9b563d4c3378e6e9ea736ac7c186789d971c847a94e6f9b563f2411f88230cf21c3c38a87271ea6438a71ac827068a0cec411866f2a9a096c3894c7daa8e2b3c11c4b4d82a207e486c4151800205441034b1980f203bcaa54b01904a208c3e687cf09ea0b1c7cb41519f16416c000833b06822c0434986670d2a199417b8151071e150231fc79321e515066568c7d060e3242292ce291cde38d41828ea682a30d0419d82f7034a18fc7b2857d0b06149428881512062426c2a084f50a3a4b0c765415187de0fac02b83450682433c85e88d909ba0544a9482c104724f72580c1a50c7e3d947c5905b104e20946d5862121460cec1a0908107ca2d3417b90f316321a9c58082cb208d2c661a0833b05ee208c58c90469f472d4c3ca8b0096330b2c5908b190f263e5a5a6d08107ca15d42c18fa30ff21ffc35384e9169a433c25e90ee9f4742041f2882510461f343e784f5058e411c7cbd41b25353e2e0008f709f0314643e64f65904e20941ce97a69d97137484c4e9990421f643ed8f9720ae1374a444de59bf61b9c6fa4de380c237864ae88731259371e22883ae99f7209c4118fa292e7422c83490c30cde36aa496c3fd291923b628a87d691170fc41fe905e903b1f5c83c465d8c4a1c5c3404541868a0cec12e88232062425c16582491bc2376c3c98de28a4b428c1d5d08107ca3dc2000c1ed03ee00041ee83ab0a4a222cab6854107ba012440e864b077515061ee804906820bf44b9864b1b5614449c084df058207242a0904b20623794804454185fa25cc26f93811eca0d0419d82f507ba0d1441183e90a8223b43ec87d109ea24b467d86bb0cb924b63f490431ffa4fac80a48ed8cda24b47b28dc70e22255c4764dc786820b047658dc71fe2410c14d8c74925b0d043368f6506760bd43dd892d12ae1c4474c8ecba056415488594109d33411c6e3c06f12d650448094973a1460f8c840497189c21e02496c82510461f443eb87d90cda23b628d8680911714941d5800107ba07dc0f681fb0afa160c6e38f650a4e23b4445892d12e2428c1ee83e3200e40b4824945f0592140c3f185ef116a4fac2ab89391fee1ea4270873b20ed25c684d83e320f1222e2be85830a4e14449c084b309be222c82c9045202e3ffc9fb90ea91170d041608f6506760bd44b8902b200a412c7f9905701da1f6c44549719eca25c480190311fe2410c1668503053638ba4b8c7e3059625cc80a8feb2012189c14d873b12e250a24b9c7e328be22d449c89730a06379684c93f71ff125ce165882127d63a6471787a90ea23ff2476c57d0b06149c7b2834106760bd41ee881d11da422c288904b2062402484d8973059213f49f58e971ff2139c4094dc780ee00041ee94fe950b416c53dc7e321e5257e28d895e92e71f843f6905892bf371c70f82671d9514962928000925b24b41f483f520bd24b684283e320c523b61f683e9206e413c8638a8500de1f8c9d186250e42257a40ec81d07c60fb4834481da1160fe482f452587ba149232ed45d04711506312862709aa42ccb0d90de8a371c7487443ab83f64362034c8271046414a000c1fb000201a41d5908e80d300040fd8de50e2207dc82881ed207201a4807937b104601bc33194c328524a6ca0894c1047e0b1c7c084f5282e43521d5c00103f6379438881f720a207b481c8069201e209441183ab1fae091c03394c1039a4e8c32782c70a36435a1d5c1fb03da07dc0008de50e22414481c8069201e0f6c87c4069904e208c035950f0592504432781cd14f64352000cde526f61c440fb81ed104e0cec41183410cba2564478800105ea01a432b9495103a1504412857d1046160c8028fb7201a01c447690170756402428f806f0fae504433690128757209c2c383470afa15d40d2839d0ce6090c6d586450c92401c80890150756402c20a83d691db40342be85830f1a0b2ca2c8521039e402412494d120252076a4a8657103a40147db88ed202e0b2ca1481cf2012092420c954d202523b641182fd201201bca61929b282208fc27a94172025207632b882710461506035950f27ca0744a08905520b208fc6d8406983da) (ReplayFast.packedGroup 6 0x5aca7345f38fd217cc4ac895d11e221cca5d864b1fd64e3c7bd464b80be24b228dc64b0a36077e38a88271046077a325c0e101ba3e64a278fd68a37038406e851b1f221f547e7451ba62a192c28d8f85289e3f02325cfa5289e3f8228dc7e90be62564478942b1f2a1f547e941df8e421c7438490dc829f053c7c5803100ae069482f80830a2206f40e1839d0682160c07080dd1f123f149ed809502d600b4a2980fa829f0f1c7c5803100ae15f41a08583034a192c6d5851103b6077c0f08675210a00cc28e80e101ba3e347e59405012a053c07d932e8a23209c412839d2ff90f1e0738f8a8747164cc104031800200c47b8403380ae07ac1a0841d0a22137426f82c11ea500c6018805703de4362018c057104e209432a83f107460e6c3258dab272a19d41e3803114f6209c41094190be61c549a286d921b900c602b83a31b5619d40f081df03b60fc432a806312ae4dec6d084f512ba21cc07380312886521c0708fff1f520374a028fe28063018c044803100661f9c06e851a8fcf1f9c7d489791ef51f9e3f38979218e551c85a47e7a01a551c805451b9b4e052c06780ef1f650f1e02b83a31b5619d441388250c960e6c9ca83f10caa018c0f5905520b21c7474c85f312ae4dec1e3944308ba413c826954701c23e121d1c05703d60e8c82d44d581c203747c287d51f810e8e28d83a321de18a401b8063104a2084324892d27e621bc3ec88f10f0212cc15a43a38a3641dc1f8865500c613541d18da089ab240447f887512ba0224070936500663e248388ff705763fba1d1c4f50a3641dc02b83f10caa018c26a90070e9a41e43f1944320d203847c483a312ba21cc04480331fee0aeca7b43a3904e20849b285f320e21c541d1474d904a208c33a82f30fad135627a8825104613ec4bc906920f21fec26a451b87e2195402b81eb104a208c28d9049298e255c9bd8da109ea03847c480dd1f8a01ec9d3809502fe033c80381d703b625e440e451b80ae07ac1f880631bc2146a32bc8251046135228dc655298e416a26ac6750f99015e02b9046833f20944118803033d07e641288232e41015e00080571ee1067e33985150f9905463f3936c80af2d340a88b19116623c40cf851b169a2c64388895700ae0fc40cf8ecb01c2195c413882109aa1a0c38a81f91ef23e941d190de83f32d3458c871112ae015c1f886570d061c549ef87d900c205440cf93671d9622dc07088ff253613d441181f90e9a1f4433683111b5a3fbc7d0474d904e20849368fa9074708ccbac41f9904e208c3848b0121cd067e0a88b4d163222dc439871112ae015c1f8819f11fe4a6c27a80e11d9607e497d8fa51cde257a0fccb4d0b0e15f42ba8583074607e43a690c11fde4cc20fcc7d91b560f045a6815103f2208c18881b91cde1f4431387db0cf253f49368f9b21691d367a9874d29fa189c7d2895f9fde437a3a6d0ad1fde3e421d1cb4d02a24f7c2f986270e4643147378f532165067e325882510420adc3c48de309ce2afc867405796321c444ab88b710e622cc4788b4d0cae0544412882100ae067c3a683a30c96257c15b87892f8e139c3ec8abf215225cc2019344957f5394800495f9b56192c1cd88270b0e0d1c2be8575034a37243138eed213243142018723048617cc3f090ea833f067c3a6c51b09aa01843a6892d20ee1f9c834474d8cae25bc340840507fa1c744b9451b904a208415b86490f1212cc84082b58c520ff4a1b419f88ea2094410819f1dda0adcbe387d90a3617cc1ee9322833f195c4128821033e0adcbe387d90a361a020cfc6571f064c8c84c908b07ba3d6202bcb190e22255c4598b4d0cae05440fc83010aea06942948de319f60e6c02b864b1b563d846e48f53083a31f4567954706220c7c15a831b02e2387c3908681033e38d433690990fb6426a0cfc7210cae067c1a2833b1042208c12e872f12be09243558abf1c4634047108ddf287e1e543a695ec9c3f209c1a28587068e15f419d857521be424c71a824304ba4374397926d0e3a09243ed8e1e9ec31894313909921be038420594a31f4937266e484032aa137264138587068e15f42ba90852166090c33790b521621f6c38e868099f705446f18b190e22255c45988f1169a135467d8dc908060ff48314dc98cae1a0c6e4872320c5372632b86830e2a018441180371f6a124484293671d9642c47d390ac99f705446f18b190e22255c45988f1169a195c413882119f60f7420880e11d963e34849864504661b8267dc4d521020ff4a1b868509661f642f7855e963301845a6815103f22c641ee8403080a0ff41f88dc91bc63dd40df81c1063e06e418d8cfb20be50447b04cfb80c23edca4a941119f53ede1cd80611f9208fc0d28acf2a8e50444af8e3501c23e324afc8270b0e0d1c2be857521ca425c397824312be1f6c8734f75a92a504467d8f5320be3d8671a90749ea731f49ee4cfba1624214aa68fce98fb015c1a28c7c8a371c5428d8cfb21453bb631390b31f0642626f1c82510420adc40497c69b9350444b94b19969a054458c8de3210200dc6e44de3969a2c647768de300c22d3458c80e112ae5044a4a8fc9047e41d47e28f89012a3d4c9f2900700f201a4a25905e9ea741d441388231b6241e2776c4d50cae1a0c1388fc89b9318a44128821056e19243c497c70966))) (q (ReplayFast.packedGroup 6 0x29ee53d8bef157e2e027d4cfab07360e747e084310bda3ed420086170c22182400c80271f8a3dd46e48821068a000438486d9046e02cc7e58fd31f4e3ea27e9c0012046434c86e952f1f393f2e0c6818b145228e413a8a209f8b008400c93ab07653eae1cd839d1f8210c421b8021004e057cbbe8fab10420ecc7ba4fab87360e747e08431086e009c0af977d09722dec0528fab1f5e3dd27e0c40113b13eee5ab84b9145519367dd839d253e172c92d864d24893eee1ce8159215e193484a4f9982b23e627dbc27916893ed61ce839b092e10c27d9c0c117213ea623a8bdb1f422dea7d3cfa716e21b1c5494fa78d821b0c5454fa5804e0084066839f07423e8452e8b61170203049784fa18d822e645f78a73087a1b9c1b880c12b113e6e1ba93869f33172c2c54f8d84523e327cac021004e511a200c01907ba008404784009f1b11445454dc39b86264a7c5c02b00320e6c1d08f8b02413e163b78f849f1713a42d5811a9f0b0e6c1d0967c897b12f44f7440187360e742004f75873e0e847ba4f838e0629cc9b08ac88c9b2d745a58a5b08be1174acd44b9897219346d6cdad073a0e7c1d08f8315da17942f583df213e428c2c54f839b5a0e747c28f8321960f8484f4f859b5a0e7486783e121453e0e1ce839f07360e847888f758bda179c2c54dad873a0e6c6d684751e223d6e1cd85e50bd6420483e929e8c9b12e41ce839b1eb619342948f108c9b12e41ce8f750c9a0fdc1ef911b07ba3882326cf750c9a27f27bdc3fd2e0119362ef893f0c9a27827bacf5b073648ac1ce839b244212e41ee839b07d6388488b43f387e60f8488c4f61b00253127adc4b907ba126a765cba52e0938860108019011d387e49f85de9bbf06840d1885890a70db44294dc78b4256f47a744b9897211244fe4d8d896e2372224ce2108922bb62f785e50bd642e485e929e8893276457684491c42057c00c80270162377c70f8dc71b19387e2f6924c9bbf00640af8027016211246ef8e1f1b8e226c8bc80a5219e432c94f8dc90b962e045b08a5d1bc703047aa4ddf8032057c01389d901622bb47108d8d96ca3634052849722e53636bc48ba8971b0e741cd84970d4a10c2576c9d915da153c6ef4aed93fa12e64f08449097224fc326c88f250e41742288f4e897338842d08eca88933d847108dad13b20d6c2d0802b004200641cd802709721124326893f15da2e345b4843d20662e96052956e8893112425c8f611c4236b44ec835b0b422e945b28d8d0bba58dc49f4aed9b1a1772224c4b309723d847108dad13b216840af8153105220642d78aed1b1a177449e893f111e4a1c75b905d296611247a744b99c4216840a988190ade16c457685dd127a24fc44792871d6e4174a598f4f1bc6112625c88dd089227826f1c39b0b6238842d0856f15da177449f888f20ba27647b0864d014a2d92576cf611c4236b44ec839b07423d6c5768ec5174a378cbbb4d8d873a0e842d985b50b6e2e2c6c68b9c8c9b154c3264d8d8a9a36327b0ce2107363d849154ecb9d9617727b0c39b1c4236b44fe89d91ec214a421585df222e24fc44780e120b93d867b0815f00320e6c01380b116ea02948af4f61873638846d689fd0b42057c00c80271ec2193449f80b10bba457c2da80a516c13d861cd922f1eb314e44f74dad9eb217b46d64f59873648aa776c90b08a538864ec8e211dda38d47ac8f5b8aaa27f27accf5913de3bb471a854f13f93d6641486090c3612cc3c08a0d07361d4c91b4f57844e2a2a7a9c54f16c9388671089e09ddb3bac23a839d073610c476e86a11dd93c4e1b2838a9ddb377c789801902be009c058835b1dda2dd4ac1899310ce039482e4eed87363bb2789c01902be009c058839b16ca3bb60528e2122bd3bae71a89fc9dbb28144f0847b13d12bb60f38aec9d9716d44f44e99941a14cc4fa4e6f93de14e45064e3593c211e44f44e239c462d842468b909c4711e42408b708c9b223c943864d1d6d3886226844b2d61387e44792871d6e1314a594ddf87360e842d18ddf1bc713ac6f0c74b01fa59d26efc39b074260c26e4c8230b924a7a6e3c4bd097e59d26d6c39b20fa42042f3929e8c63201c3c142db8c620b6a170c2e1293d36ae301860d0db934060b59449016a008c10e811d0966533a3afc2cb0492073a31ac63500864e643af4c7d80be31f267dc62b0d0531f601a8088969b59cc7df817096330d64361859310610c2e3f2830a948f1134523403d8c5e00f2567c7e9266d0ec602183b0957f1b0487147eda0b61fb486c4a7b8dce43a24b9c45f08ba3f7a4afc48f1e2523b6874845d2145222e2a29536903b11847e54069847e01a23f3d3011c690546a0692c702a117ce41383450676208c384870f0ce2096a28dc36f0b264a0a26ac44d16c100f601e8dc688c71a84b3f43c788c623720efd2db0bb1070e41288230cea0b9c3e7414fa1b21f6c877405780ae1bac37b8eea80af3b743748ed88067222c7ad83e31ead00c641288230ce623b2000c057029e0f74980814f0062015c0f780011eb6423c201840507fa4214845803320bd053e01890a3029e0f1c7c5805703d607bc1a08583034a0e7433b80830a22191432481bd0386070428d81df01c203747cc87e71fad077e1ce81df01c2037440e85f309a920761a085831f4a3f843f3d3db012a) (q (ReplayFast.packedGroup 6 0xa3c1a4838d0042184497f801916da5cd27ccc6110c1200841cd83a11b3a13ac7cc838f06e64bfcb9a81ff085e1aa27ccc02b0c360e34be183489ee758342d681710466055c4c6838d28f92636b57838e89e73e54b0686170c121b74a48839d073605ac279898d1ee6127c7d084309ee70e741cd849f08652636304802b0c3613844c6928b1ee513ce7ca9491005600642798aa904e22d3a7cad4912c1a1b542d68f9902e240843088f952e220e3c1b98fdf0d4a5cd27f5c17b2cd23f8e05f8ab09fbf00ac00c8fdf09e7100427084f32d9e04827efca8704d22aa27cad4912c1a1b542d68f9902e22cbc0ab8821071a5eb4304861b131a100430b839d0736009c7e68349043627643528431086e50e47ca81f104bd3f5e41197269f971b5441a4921af1e24842654fbb8abe1002681c28f1a053ede2d495a49f6b4ab4afa4fb38e0609827d5c6d52a4d3ea6015801902353e96949909096a70d945a94f998032009cb9180b29c3f0e6c1d097c097a70c3ca784bb587360e843be8b578b5213c2511ca2304092d4e1a593b92b710b6613f83050f2e0b62597c82102ae16b494f48bb91760592559cab304da2cba578d22b08a245ca574c283061e0b02571ca2f1482185c30480190736009c05b86e1144225543638993246645f4486844d0bbd28ae1b982f491df12e45bd86170c1200641cd8027016e1b8454b80a9298a457c8be888f0896387a3a7c31f03720b12378c9e10c6702a44db44c594562d1c0548a8683ab075494f88370987055c25ec9ab0972284a1c8cbb5097228d20eac4bd07364204000882110460d04308802b0032186c0ea84b3098a400408e8121057e0e4418f87cd0ab243cc261875317de1e4c5e344c39046186c30887cd21e60e74851802b00422f0428190190316051a1c8c1d5096600ac00c839b2102131480081211f4a13d4000834103aa12cc015801907364204262900102420afc7cc84bd0c660e7485188210de20f742618be30e9e23bc879865f072223ec94d8da1208e07c47b843918736420400090290086067441086170c120e4498e943f036e1afc10e86e121c523be41186110c360c443e744c38a9200041a084b3005600641cd9081098a400409082bf098614a441088230c22186c3a98bd317de23bc3c687cf061e2d0c56cc365250523be410882317de00041a082bf21e61e541888b1c8de320847d48b570ea62d4a0eac4bd0736420431981d51f321bc41ee8fa88de30e6c84080012052010c47741d595c60e6c84080012052010c3198341074213c40ea8291057e045c37883dd11df217c1d846f190423eec1ce90a3073642041f183ab03fa43620eac1d50de215147d48ad88de3208c57c8af10c22186c3e6863f15d107560009029033a0e6c8408633073a428c41186170c220e4401580210c360a6482d8fab07ba15141d887cd11de23d4879871126f6197c39d8979126e40640a582e5058e411c03781d5273a08fc378871321d13eae4108fa916ae1d545a94ae395c6154c4ec8fa9873a428c1cd80210032023c1d54fa580020d047d24ae380020d047cc8ae31f4b0c7c15f4f99800240a4015801905220a740909000897b0e6c84083a109d212f48674f75873e0e8487690ef0b15366670292e111193626092878d0a452e4649f9287297d2e3624785dc955b0c741c7457fa692175a19ccfc1171a0ce2216cb47169e185c304839f07422d5c36c86c121c2438c2c543398afe3ea4556842d06712afe2d28821073e0e847cc4339867215fc0108abf1b3220847ba4abf904200649d58f74955b12742bfc6170c220ce42f687090b4a10042f885cb1f2a15fc5a78b4b16ba2d1c52d86e708f62afa2bfc3390b4a17c47ca85c70c2e18442f687091f5218241ce839b08662ab40c794912c1a477c36e81fd03ea07ec10e825f237a28144f485ed08020e746c48fa50afe11ec5c8923f24964964a2c91f29f4b0e6c91a86e70dd62b32556c019004e02c41ce839b08660ce42d285f10b963ea430b8609155a1b740c88fa183fa07ec7b9d82704693626242920b17231b9c7db4aadabf60ce22f6c5a5089317242f84339803217b453d802708023ea455683390b9217c405886170c121b642d1802b073611245cc8a4116f62ed424280a522ae45ac25f811d227911265c88d89089228ba6c4c48527752e4600c8027016228cc5b086c1014a12448b7433994f6172441186170c2200847ba8339258a213c38686110c122e4435497b304f22c8a5c8c019004e10b40588d88955b17b453d840117b6112451c4a7b82ae169c6e4464d9702255454d45ed8c2e184438484010bda2e4453d8b4b16ba2d1c7dd86e708f6169c858864c94f72e442008fa90bda0e741cd84330bda185c308870914f62dec5cc8bef08f64d4253dc5ed0892185c30486d90c221c240fa8aad031629ec5224aad8042009c066825f155a2e7453096e515612ab60138021019a4f242428aad1f42495a5c8c4010bda00840138b9116e22f6c2248a390316033453580c108fa466a55fc0c1233129ee519848526a117b630b86090db217b42f384750c2e18443848021003229ec7ba815902ae4b1487093ab157e2dc45358a39014a3ecc7b94abf82b23e9253dca7b16c22e4455f8b9894f7185c3088709073a00840138a7b17b6112485190e91472119c0c580cd1fd1) (ReplayFast.packedGroup 6 0x9cb069011016e29140e48a9b015245f4112914297b73ff4b068f9895072a0c4e94a978dca13623f1c0af08ea035437287e31507278450c8a358b221362514cb45148a062453b48f786d64d2a3f1c0af01aa185c30887132f66274a378c0af01aa185c30887128c3f0c8418d8d9c8723175424d40af9dba0e4430f970d11ee02bcafd8a96815f02bc37881968fb71f8c3ed926b0fbe48423edc7db0fd248623f1d21724de1f8c93446f1872202bc30f970d11ee14a42e88a2913fa1bc459784d1093e495a378d00d0b1a1bc2514d70d0c3e23dc55f8a968de3177c49f888f145228d4510834d0de2059a51aca35298a09d45b84a3584ea28e2514ca291506531459343918c3e0e42216c05d253d0e4630b86090db902be2168f830c3e5c3447b86170c120e4405786dd2bf502be81580af2e1a27f476988f70c3e3e0c216839106f2185c304839d0ba2553c36e97090ab220d427a93630a3236740c3849f239653b48d8923d23e20c6c33193eb241123be2da85d8815f23dc30f8f8313fa02bc294839b0bbe24fc44788ef1516127c57848efac5228e43628a2e872314a454b89fd1da628d41c885df201624fc447928711de12e43a9980714412a5e41185c90bd6185c30486db253e134487048ef952e4ff452044d19f4e2f6c54b86c516f510b6816970d104623dc21684d10b525fa496e442da05a3e0c30f970d11ee14a43088609073a0e6c47789fd0b4615442a7842d1b921aa42f78f44a05b5c342e885c920573e0c0c950238c2e182436e8a131f4e495a7c1c6170c3e182436e960d1f053f16015861b2f85187e7e2861f2e1a0de430b86110e1a208c0ab901584220d24015861b2029405e45488a5306d297652e8a728c3f5c347e28a7b032e5c347e2861f0c2e1844304974b0db21c34b8685d102ae208c1d0960f254d3f1647b8aed2e1a185c308870d033208441c188230056186c7e28349202b5f0c1c7500985520e3a571c001046d23be4778ae296af0e741cd922b24820f8c929450ba24e585a268c39f07360e8426884cf16ad00ce019850aa00b177c2ee85390b7229ba5a1cb4309b22fba7ebc5b70b7229da5e3c93d127e265c9438a492bea19345f74ac980020d1411b4a5d978e4d3456448f78672127c19c89fd0802185c308839d07361c34b868fc1086610c40fd81fd1c46478c7eb900514ba40340b691b3249a48ac47b920ca00b0e0c1c74fd786720e0c1c7819894bb0ce40cb4a1d9f3216dc9a585dd064a0dc449f8a1d2c6e29727d9c33913fa10045ae8b4f14b62d1c1b8848d26953e2e2d597769da75e844e982791da53e0e50989e113d223844db4ed381aa28125e0c6bb2c192ebe0608b989717127c9264a358b2a163c51a4b85892a3b4a59cc3f122292c263ff954e81ab03547c5838716712ace21e850129dd14262ec80db9216250a06ad00901aa2cbc2e694910b5a3a64b0686d50d762cbc2d880db02e202844f085910bb627a449f890729f5036e74c85d502d64084440917923ce088c4db40d593c23ff47c5900902ae208c55980d50b564a7c2d885cd01b611e42ee8509127a405c94087032009142623c882302ae4a7c2d88f8b0a12177206dcf8b1612402206acf8b2012055c41180d5253e173406d8b0997322e545308b8b06c62c24c0640db904640240ab80d5253e17342d88f8b08f210f42ee80db0a1324f4811850925023e0a06dcbe3175e29bc5e0881902aa129429594ee81ab15bc7fb8021004e3a0406a86090c361e047c5900902de3ecc5cc8b95170a2ac43a9836122fe2c248d180db0bb93ece2b78ff71d02402423c90150bba22648024ab39ffa3e2c8048157070e3f5c9a980b90b561b947d985b508f210f42ee893d127e4b84943846f141a2acc83080c315913eee1ee8fba9f672e545cc8b850a7241844c9890d091e177a584c34f127e2524943886920c25b4c49d849907162e143a58add16120c04b9e4b1d87063eca284c82302ae4a7c2e68fd708f216d47c585dd127a4a04491902314e62f1c8e993610a1202ec56496111639408e2da84790bba24fc943839b07424184b69893b0e9617dc5318a4f022e13c280bc4790b6a2f8c53791d30bba02ec062893f15864a1c4aa95cb152940562d584790b6a3e2c2ee893f250e284c83089eea0274d641c550119f961b54b418d9ca01f11e42ee500d82b23f5a805ca3d09722f8a804d8171f1528ce51984b91731401e1c2960aa00b2e5453793611585400e18e970a9fff10d42ab4ff990ca250c2ec4fdfab1624fa7d4c36d137d3e2e71a8f8b13a52ce62ea81970056008401385d126a60e1459c97ba9f431a940474f8b86f2208c2ea802b0c365e84b8597ad2f86436c1a487730e061dcc372831b0c12186c2ea8fdf0f0600ac0108027019e3ea40c481451fee3ff47d085291ff23e2c70f4ffd8b2616445bd477386f24d5442585cd0ee53fe61ce83a10a5259c42e6851e9fef16d42dc8a609f43176449e92e11f42298452e8a4d1fe3030c7024fa98c12186c3c190db07363ea40c98fd72a9e3fd43b9851909de16ba7efd0db0c2e009c7ca81931fae4d4c2d4821b1b3a3f2a7d0c5b913c226fc4f49361087a031423c95a09f3316542c88a2e9ee713840b846b3871a0d22279cf952c1a52442d681571042185c304802b0c361b7427981710d6608cc7b98f9919fe)))) (q (q (ReplayFast.packedGroup 6 0x1844bd684c300425c4497f8e2103fd02de00c8027016e13148b945e38c2e18242f185eb0db9178e11384c300660e741cd923d24aa489c92783e30bd63522268cb47150e006401380b327a1089e31285e30e42189426180330d761344396861f0bc6182400c839b004e2dc45498973044e478c0e4976b17520e94059915689a318942f584d08c4b1aec01987330d76130c21689fd0c22182426886a9133e3b4cbd997b12fae20d41bb88051f66100402b8aa88bc7130c2f5803324a20e6c2f192248c3f2a1c5a386c5169d178e26886bb0c12006438c8b71169e2a4c1d282251752478cbb581c88987185c304839d00320e6c01383dd0bc6196c36e861f086a130c8f181ed016620745108625244a18bc8b64a21806645c41138a208c4b189400c802701660e7438b8b711526029c8b08f4d22912076019839d073648f492a9227249e5f748f844c38c2e182432d86dd0bc6130c40e4a2180660e6c9148019004e2a2c22880b322e125ce11287211525207632d85e32045187e32d85e32046178c32d861f07360e7421981fb23c6185c30486dd098700641cd80272c1a495c05b8af1098645ca30fc6170c12196c36e85e300420064013842f0166408c41a92dd0b52187cb8880cf0e7345cc89180d72335196e35285ea815f009c01080cf00660e74920925b015e466a317c62f0e71193632d85db06e224fc5f792870c9917ae01987348bc710b4775445d9042207430b86090db6178c22e8401006617ac2688fd2903b00cc2f188210c2e1824370872e8c670dbc37b80c32b11178e410857d067615d4304861b03aa0e3c18d863089ab0894871445d88ba178c01986171042182437084d50e5e0d142be833b104610b4019839d08520e3c405855d2f5a07cc88497f08bd7006401380b28bc7185c41086090dc2134487144d59042185c304839d0dc21354268909300660d1419d826121ba3f6c233824f1561135630b88210c121b8422e842d00661cbc214849a88df2184418445d80660e74410842d13fa185c30480190736009c37080b308de424c86e9071215a3e7422e84d488df006401380b3000220841cd846f0906478c8318f8d1f21130e1148a8a88df2e645b086c7151d10b619c85eb0672179423795fb0d762084216446f867217bc019818d031e0ce401080270bca0334261929f146611bc4b990b108ce3f3a237c033073a425c40e9084815f119c7f18a60806711bc4fe85e3031e00cc517846f13fa178c2d3815714424a7c3198829067218241ce861b0736075484090a3217a0f7c51a8b22806728bc23789fd0bc6169c0ab8a21253e02bc24b8033164528be23789fd0bc6062c5178a210c6620a423789fd0bc6169c53d83390c12186c6d68b5d03aa28d62a785550f0128be1b28633144211bc4fe85e30b4e0ce43728dad15da3d6c0ea874b146a26244cb8a2f2bea152452d4a35869e0ce441696d3089616647a98b46944311bc4fe85e5067100ce057839d004200641cd8729011e00ca319ca1308de27f42f183390bd3179459741d583aa3dd22f1ca670bd2178c25c45e988de27f42f783388bc7178c533846f13fa0ce430b860900320e6c01385eb0bca02c453986e1151a4a7c319839b146a3e742258f888bc7299c23789fd0672006401385e30bd617940588a731482185c304839b0dc2288454686c7014e3e7494f45e388de27f419c80af0032009c2f485e3016229cc51080a7077129ce01083b3253e0d14000823494cf11bc4fe83390bca17ac05780210032009c41095b5253e295e05b83b2945f57d442185bd14cd12e651784b916f5294e55f8190946b0ce42f783391f1e3e442f58a298bca4a7a237c46f146928760158019004e16b4b679723133e0484b7946f1a78259a2237c6f11c6a0e742379241073648ac85e85d521b602bc38a8019004e08fc50e8189016245cc514971114a6495c3928b5724a6131431484cd086a07c48fa4a53a2e60e6c5788f5694530dd480a4a1d815e0dd42378e35217a175486d8a290b6e03543728a1d1f2a3ff4b8885dd1f8a4a5c5e34a3593a638d451486e5146a2782522c48f09262d1a51ec3212e5d25c64b882bc945302bc3f1c0d5143111be05780d508de1f8c513c5b517391f8e05780d508de289c5a287e30e4e2f6c23a86e5145224fc4a4888f250e21a451e8a4506c60d841af8a77159a2c840ac821115c64a62522cb45148a58345a1834f105e0e2c3a58a4f860241aa522ca45069a059c05096c8947b2e043268a9b17de5314b068a44945311d42ee446f815e1c9c5ed84750dca43fc2db881b144e02bc3938bdb08ea1b9426c934b0bba2c9c52b832d06d624f449f8afd132e4b8441e8b2b087a11bc23488bd017613fcb928b32944f1f8c057872717b611d406a86e517a628642db934b0bba0c941b8836b127e294c582888f031240cc51347e3815e1c9c5ed847501aa1f8c5418387147a2fa457c8d9d17de12e449d92e9145128f654187e3015e1c9c5ed84750dca16dc9a585dd06e224fc4478a4f16ea29bc0c48a3d201653148088a94949f11d4057872717b616dc2ee893f250e1b949a5837115063b74b06818914e624ec5274edd8dca11d4057872717b64d2c2db85dd127a265c41e89510f1a0dac50e8dc9873a0e844e589f50b9e05042934a83815e11d406a86e5150536765c086090032) (q (ReplayFast.packedGroup 6 0x5ba2185c1cb219e416c00090290afa0cec1a0858321e60bdc28e82cb08ca400414b830a889701bc33181cb104e0d1419d88230cda073c163844b1f2e13d47c3444b8cda0f9c1f683e1217a4364840872900164f8a0e7c66d104a208c95787d709ea0f241f6800b21b101a603490a30cc650a4a6194c1058e08fc9908fe880d32594879866105961d7c0e7806921d108a684090e3000240a41a28faf047608a4be4442d890649d2200c17109d613b402895b2878f006411c8237012a4bda1d9c33d05790e76bed8c9a873700643228d9e82bb00640ae83b28673121c23c84951db10c9e193833922d6112c8ac4339889e11449114327a49245dc226922c844f0c9c1c541d581fa49ca01dd59324fa4d82019c34d093100862de881b094a163c2eb893d132e248c420883d0a0a0cb41e3401980660e7401089fd067200640ab85a71b5a2bb401d8b4b0bca23b494f403b804227f400c81570672169c2f483390a9e1554304861b0f0228a42be81d4803300844fe833915da00844fe801914a628cc23e84b8804317844d5803b0a5200847c58e6f044e0e6c50e84bc8737089c01d8e6f1da6286422e852914265fb4353839d073610c423a9820804300ec2948021080239bc08b8e1e88031d2c1138ed30ee21ddc5098a192fda16dcb698993121a185a010c74b0c12186c010842d165e10043c4442d80421d2c01d85d5003210044f7852b0c4a27d2010c03b0c12186c74c878300422cbc2d885cf0b9a089c01d8529073a28644e289b10696424421688e28803089c01d852908023b4c7c28a19142627642db85932da6264c13c890d140a177423a8462807700644e985e1135600ec3f184bd84f2281201dc03b097a1934beb93a08c9b16dc49e9281132e5744aba864d1362378c4f444bd8076233c509803b0fb212f401086e10bbe120c32d46e186ca00cc49e8949132e21a4aba838b04e609b41a58a7f15425e0c569465b95ba0d2c71a98148c4b173c0cb403b8032274c312865b17d200ec53783632a2e2e5232dced3143118963128273136d1896506827904da196c31289bf00665e0c1b2893f12924a1c4348a131396164c1a796d310620e2c3a586bb060641bc4e2465b8bc200cc32d979d1471196eb918a048c4b3ff49d045e18baa006497c44f3892a177a25ec117176910b694089970bc23624ae842278032274a06ac5c9109102be1a68f12807700cc05c40218032274c50683091389006621689fd0042006406a8e23044e00ecbd9849f015d00ee06a803b085a27f45eb8a6f17d22dd41b8952d0b224b3c5614227885a27f401080191da62dd42c88226804300cc32d80211431009e1928166804310b44fe85b701aa00ec0198a0513c2515449e899725c23dfc4df93bf017627a43738e048033006425e8189085a27f42c9858d02ae1f6406a803b006600840138e23019a4efc3128823253e173474c85df127a4a042798a5c8c4b00cc01d8027004200640c480cd277e1b8225ec0190312089e06a803b085a27f40198021004e388c0668ff7277e089c53582711499089e2ee893d25023ea47f540198c4a00644f484bd085a27f47cc842d13fa089c06a8e230bba24f44cb92ab1431189601986250cb717449aa401980661e341cf80190cb61b8606a86e087430dcc1d046e1940a28644d896e5137d196e3c680332cc628643ca864d80661e34b318a190f26372225ec0d51409006631281590076084401993bf06ea5e0c25e80190c5f20841a44625885a064a30fc49500570dbc45340198056006430d828f275a4a82308c375257d174e29c962c81ab00ec2e9842d13fa035401986a3147a1cd4b83818908ea18447eb861f0bb9174e2e984bd0ba6184421689fd01aa06247eb86170c3f24f49408997007600cc0108027019a4efc30f8b9d159a4d8453b461f8c3e2984aeb8ab08c3f378cac98a4c8c2f38d42ee4611885a3ff44fe45e38b6e2e322e9c03b085a00647ca86d5106a40449da82b72e5d00ee21689fd007626dc4d5962513d111762948fc087430c3ca8f403b8c22185c30486e108ba0e84216803b0066187c24d43a1885a27f422e80d507425fb401d84750312174c49f92871492178c5ca8a9516ea23845f145e3844e5fb47ac864d0bc62ebc1ac89552b062d922e9c5dd200a16e4531445d885a127c01d43a18c22055c22e85ab253e006401380b30312252c21689fd0076127c06a86170c121b84019861b07360e8424d85d30a8a13a43c1861f8d421cba308c03b085a3e5424f45eb8642577a2f1c0c1151d13463508814898b4d24af444c3927614ccad1439f86f2212a113c5b7144d02de1f29240807710b44fe84c3148a0e6c11380b7244e0e7491e85e3098600cc308861b007607f4190831522421dcc3e783e516ba3e8c936403b8736089c05b9227073a48f42f184c3007607d41cf403b844e02dc1cd9227098a478c31b803324aa0e7491e91f100de1344124941111664c7401d916f27f2465c12f965089a307fc262c227016e0e7491e839b244e178c26181fb073f44841f284d0816f178c261842d0c2e182400c86e10dba3e5405b84010d460e7c26281c912a6157a1cfc42d13fa185c30486dd01aa184430d86e10bc65eb435187cf09863e5405b8401044e017422e839d005600641cf81fd03e60c6c7dd855d023616a428793e8898b) (ReplayFast.packedGroup 6 0x1a7c3fc800b0c4243bc15f829915ad050e018814321e61ffc1f341438032416c000902900d23dc401a88270682160c0a1880521de548445287112876411c0d394508287006482d844b0062020c0348001104e20941a08463057e392c7198aef05960b3482390190cd65ffc31090a30c7a0eaa041d05b0fb2020c1f390f30fbe1f948778463219d020e3ec905b000220944108823068243643f687e9150a433c87787cf257a180c1f040318106050c8519401006243640d987ed150a145486741b380d23dc401890d90106069c0a190a30a220004814905b006a0b1c56790ef0c8e42041fe864121c619dc0d9901900be0b6a0d9c9652ffe205465640318106069c0a190a30a2219dc018905b000240a40348f71006a0cec1a0863b0c7a43bc8409521115a23d4a1590cf09c65ffc17c41438032020c0d3806920b600048148827068a20941a0814321b219ac310863b0c7a18e4bf090ef0756438c11b8299044a365a0a1c3c10106416c000902900d23dc401a88250afa0cec41183410b060fc4315814320320be463e8fd510de1f6498e93b3061606d20a1c001205201a47b8808305e62a147ea4083858e416c000902900d23dc401a833b10460d0482382f705ea25948519429116622dc98e88732a422a2487790cf061614640da91df0c564362018d05b000240a40348f71006a0cec411834100620b1c04181b3208e0bd40a18081214650a445988b7263a21cca908a8921de433c8ef830b2ee643620d9c1dd0061020e19d834105ee01fc17c4031a0b601a47b88827104a15f42c18031010601fc8519019036643cc29382cd0a0639fc0f083ab07e2161431e90d88367020c8518f71000240a44138825104619d42c287cf0d3e1f647ea90d88063006402d801f20b6209c2c383470afa15d482381b321e60ad48518081006207e41219019219e1a7c40b864705924364a649080856b06cc879904720b6209c4118663056a22dca61950f047e406403c8fe904a636c487442b5a08e198c0d990f320b6000481480691ee200d4412882310e623d454490cf056a43bca9088a50e22530ca87901900f214647f487d704a619b487442b59042208c3fd92bd283e0f9c2599081056a43620d9d04700b6416c000902900d23dc401a882710464e8c45988b7263a23fca9090ef05fa01e40408fe9214606cc46394b521d242f410287291ff50bf682d8001205201a47b88035208e016c9d188b3263a548487788b711fe21cc80c8c7d0366428c03e96f683673dc4a2183ab283e433a034d05b068a15f419d83410b0601a4038807500ee01cc7f4825b208e428c80c82f5048e0b2422e90f30a4e140c6ed4069a0b60cec1a080690366112c17e84b90ffe07d417b44b9a0b601a40d9844b05fa07d4412833b10460d0417b82f50cce3e02231c001104a20841a0846288970004814882510420a4414c90ef100a5dea17ec1b300d20004412882106820bf422584638c7625c4bbd444b87ce43cc82d8001068243bc15f81f5208e1f7c1658e3287cf209441196e885fb06cc034800120b60d0440282bf00321ffc87988270682160c0fa945114fa411a0d9d05b00d206cc18582fc87c34f6427082bc86170004814882105220a6414b90ef20021fecab342fda1b201a40d982fd2146195400090290c5620841f0830b2702420402183e3036a22b498e88f512b20ec4341936509661c547cf90e28617436403481b305fa428c32a905b00020d0487782bf0fd20c2c72583e921790f8686c806903660bf48518655000240a482d83410fb21fec185950b057e42f4840872307d2012c724945b0e6d06ce86c8069000240a482d833b068243cc54281b3101e4e0484083e707c20be4225950b214619dcbff444b800240a414882972002011c27093c487c34e04840800120520d1441288210896400402384e107c20a443c481210c8203bc8718237203208941668c3287c300041f0902888970004814829707c3542c98090a283670004100801921b243cc3298a8506760e3c82d88252602428c18590bd03661c8c1f48df71dd23a9c13387370e6a36bc3698d9e86170004814862b06164c744ac86811ece1c84840961b21c50c2e000902926de51ac80041b380324364000905b06760e3c4128341217a1c8c1f48ee91d4e1cdc39a81d71c523f7415f406980d2411c9808019034e433c000902920b60cec1c78827068a20942be88230b06428c0d9830b07c2147433a93b305e618840fa87d9102e190432390d921c608dc84082252a16368c1818da887c3433c85181b30616416c3a690f30fca13e4b5c8ee28617428c867857d0b063da480c41b38032069c413882507da0f8486c90810cd618f43104069a19e416c03490190616428c4b5934311664c740d9430b8032406482d82c906760d040e582f5104e209418581f90ce6112c005869f15fe1882225c1cb07cf0004100430b839600042be85830a424ffc10040698396433c000905b06760e3c1a08069116a24e4185896521e60bdc3f286610596080400c8827104a4ffc33484f50f521cec877863b0c422c5c57d86a304f22c52185d05b219e01a445b88ff116a235c459931d03960cec1a290a30616112c874825d036651c498d8fe88367000481483e707da0f8485e90d9210254a4b0d8faf0366438a22ec001104a208c6ec95c30016))) (q (ReplayFast.packedGroup 6 0x2c043ec896f03a6255c163937b039d00fe01890a30caa0004814862b0cf6002c1a288251042208c02588030386411c0408f7101060f8c1f49081217a4e04b0d90ef21c608dc390822501c64abc163942911661c4498e8957007e06c434090010eaa1d5c26f8db681c7000481490e3044a0d1411b9047067643a412e872f04923652041c00b0096200c0e19047000240a4315803121462c043368f4d21d10206005804b1006070c82380312146195400090290c5600d41f88b010c0619b4874871b217a0204a8a8da0810300048148827104223ec47f931d12ba25a467d821d0e2a1c5c36d90e2809700c48518655000240a4879804b1ee200d41f88081203225e447d88ff263a25744b4827719f5020601890a300963dc41f88001205200d487986550c5619ec1ca819d1042208c040904702864f7c67d87d9029e038c38a82c7010650a47cb90e3116622e43c9878f263a180477786bf12d1050e1f880630caa255c388937b1f923684a5484f5018650bc7f440e38062428c1f88001205200d432a862b1046038c0a88797028636849be937882a33e5c3c98e848287087433d814f0fb20fc40009029006a19543158395033a20843cb87911b4223ec47f931d287e25740da86bf19f60a44871871521a1038e41088231dde1e547414083800240a4413882510421904bb28781043a12cc26e94cf2101020601890a300160b9400c83f10caa0004814862b0cf6209404093df19f6053c38e872121d23f74871408187e2000481480e11f5e00d432a895912ae4c749bd89691b42087427a80699b4e5b6a025d0f3001601a40f880312146411c037807300160004814862b104e0d14025936721d202048408151217a26147d782350452556c39388a51b5622a2040c073000240a4315867b270243bc0a78f7911622564077931d007e4002025c03121460f8c025908080d343cc01890a3000240a41a2857d06760d042c190190a4e140c034904705fe260416983e307d2420485e961b046e438c1128da480d307c40054031803201a4879800b104e209419d83410062433c040808321b219a44c3863d203207cc310904705fe0b4c4e34083810200c4867806921e6002c00090290cf618ac329808301c6400401f931d12b2050c85e84031ee24e040a787230d01050e0058031219e020400090290c56038c800803f263a256403490f30fce43a43298001205218ac33d882710423d8c0a786810cba1c54a6990e281c702040188143219d020e00090290c56020401890cf00d243cc00580832032038c01f90010287137c42b40e3914a4c74388895927ca3de482390ef034e191c288403f800240a401f8825104206d47b6829121de20249ea40838062433c040806921e6002c00090292ffe145c301855b292e43bc8008f79264a3db2040c031219e01a4879908101c602047b88143010643640cf83d52031067e3258653000240a431b8043104221bc43988f1263a25741d881b51ef21a14259829121de1f64371414381023dc407390bc8103038c040814321b105460009029148e26147d7414380ee000481494a7130a43a4a978fae81c7420403490f3000240a41a2833b01c643641fe8f7100ee529c4c28faf295619dc823825d2ab6229406c87111fd24f94068817f2031038e84080811ee20fdc85e808388265bda040c1fd001500c603490f30afa0cec1a085830a5200c484080812032148427e9401208e0bfc1698e7f07f20fec86c94bd1ee10206018806921e60204a9190d88103000481490810c6e010c00588251042194c3f083f902a251049b690ef2002256415c80ef11e23f0c1d8804d0966578c114403180d2020c33b866921b200c404084051ee2012e0259376810301a404186770cd200c40409047033e050c7b84031a1e643643f090470a5215f419d83410b06406429082ff09fa0b4c74b93e700622032041c52900d243cc00090290afa160c04190d90c56038c67e89570e2206cc80c852127ca500482341b380d243cc04190d9000240a431580e319fa256498e808102863dc401a8969033e411c0d385110c8613520cfc001205243cc86c862b19fa256498e8035036a0a444ae887312ae1c44329852900160184a72948b20020b1c93f80550f0a4bf440681890645050e040942681c701a4879808321b21f84329800b080a0ffc7b890bd00ee5294b0d83d721d2438c7f4865d03e2255c823871104a6019c0e84083904e209431e8585261d01a6005830100d2436407183e70106002c412882106225dec8778caf18ce32b2041c00b00d243640cf90cf0ce652b4413882500ee16147b8863d07f64202034c67300d252ac7b8406992ca4064005819f219e0004814803500be1014044886d0e2201a43ec81c303f2411c16396cc80d3002c0cf90cf12ca40640009029006a101402f808910e62574315896f2602411a018d27f2001002e005806900020822005c0310106416c000902900d23dc41a08143219e002c87981b321de0afc40882990e76392c57789770c6a0fbc8239081214618f428841b38032002c87980691ee2050c8678001205200d441388250c7606cc3108f650cd6428c4b190468367002c87980691ee2416c0a190cf0062020c0009029034e411c165897715fe0a5c1fd900124fe4202005c0190062416c0009029104e20941a0866707ce) (q (ReplayFast.packedGroup 6 0x59a44f243f7834e005c00f81a516da34821f5c4972d010f7e0d381ab14550f6600f802526a6033a1dec5bd2ba22cd44cd40cd819a155400b801f011e202c309854b07b2154430583bd005204842f789c113aa0f7c08089a70aaa005c00f808f0b4a184c0d381a5292205c4401880914450f7e1ef83eb235e0fdc8d443eb87ca0fac8d543dfa20a440c1ef9106901703342a889ea819b0334b0a85a5002e00a4090818f02e2200c40089ce9007005c01295b5016503364e080170052046c401899f134e27ac08081731042007c012978f111a4a0406689e5035206ac06096691f626012401c9a70052005c08d89c12ef216943058017133e0efc4d689eb13ba172c08080a50be244ec0c683a5139e275424b880184f228023ffc4970be11a268df868923b91fee00b80290356069415f82bd0eee04723f6c15710424aa217ac613034e18740d582f505f60dfc3e647e98b2660323f3ca0913821d5450747d782ae1f5a3f1c5c91d011f860d381a91a421c9412e42f79d160bda3ebc37325511ee636587b9109e15bc96e47b9866e4b742b986b88f670a649a045e98f8a17a21cdc37b042209840ab834905120a2c1cd80ab015a00b223dc47b2b511e4638188508f1f19a4a41478983ae4ce23bcd0f721ea43f407091328ee7120c66447638baa1d8ca9f8cba8ec712042468cb2844b0984112825a8ebf4acc49f474d927a10b23a0c0ef08c61994218471b84c25d7416d470b8036004405846e182560c143cb836925211b6e297971a82f33d2c0bc46818b3e0294b8f467f9032166445e466b9b3240ca330c5bb08fe0f0c238465da97e4b5caf4463b8c764b7a32dcde30cab2264216465389762132326c5b308951916257813b0a4118fe3e287c101dd18f6ad6927b015d18d62dc96848c6316dc2c78861297d18a629584a50bb2523c265439b8422096c953839b046918962e484268c430d3445d80ae8c37223c94392948c2f5dd4446440d881a204a304c0db08a517a62e688488bc34a049b0455b8b92169442684bb109d1446c07936089c71d54184897e89ab166c0808920845f08bc1a444bf906e15bc2bb884d255208a2030c62900c224b49e3896e83a7183418982830c1e180c0e944bda61a5e5c96e86cf01dd12ee33692dd0d5e048a25cc7b9280511be03e931088c71abc33780ee864b17e41928f7c88bb1554350880c8897163c2ed400f82f63adc007905c88271a8c39a4405a41e499c16591f6880712942d9850687ff171ca5843f98b725f142ec43f181124f1c7bc43ef8fa6536c3e643e980a259cc1df86471075026635880990881006600c97d087cf0064b5943e3803259ea1f0c0192fa50f5600c8e1a878b0064bb443b1803257621d5c0192c9d0d1e00c8d4086770064b53430b80321d8a09cc01902710bf600c874085e70064ba842e98032597a172c0192b0d0b6e00c964a856b0064a74429d80325a3a14dc01920390a6600c9658852f0064841424380324e7a114c019203d089600c8d9e83f300647ee41f38032574a0e9c0192b39074600c951a839f00643d941c3803258fa0dac0192c8906ce00c963083630064b1741af80324bd20cfc0191315067600c93a482a300649ca414f80321de20a1c0191071048e00c812281df0064310402d803200b2071d30f0c1a1102041c05f01da21c463e40818b9a1edc424407980ee4fba037c5930b6e11ba02bc3032f15012e41388210c721b6201fc001007e406c813829b1fd900fe9c28299053a3fca01acd8f018234ea018c0571bca37ca005c04b007e436401890a3001600d403c90ce806b002c01890a3007e43640f990470cc600c4851806f009600fc86c800b000240a441181fd1ee20eac01a83eb0c7a236485e945d20023ebc1118081114a1c440e89411047e43a4394870e81030004814882510423db40d790ef052218c203cc3ef03fa3dc2025c03f21b2002c03c8019001600c4851803f21b2012c0778827104a208c04090e90cca020c31080e316b103be400880b21e613e486740e389ea209441187cd0c7e2d42041c665000240a4413863d0c721a6c840901721c5020600c86e5039600fc86c80312146209c1a288250676208c12e8249103e2a9c6fd86e71c2e37d2025c03f21b200c4851800b009643a40408901117207cca83904681034a6c03cc1f3208d012e01f90d90062428c0058665104e208c0f981fd208e3dc4331806f2536240445c81d1047e039c3858729217900fe01890a3072a002c0009029033a15f441185830c5600fc86783ed009643a403c90f30a3a13e43f08ee71dc60f1418c86e70dda19fc73f4079809643a401890a3007e433c00580790386411c01890a3009643a401f90cf07da0004814862b1e9901e61f68655000240a431587d90ffa1a14877895912ae4c749bd8f6d290a51c480090191fd203bc17480791162052c82384f503e236847b8404b8062428c01f90cf07da195400588250afa208c2c1804b208e19c404093b305ce07c43fe87d71ee243bc27a8da128264bea040c019104a209c01890a3007e433c0259047272a19c40d383ed0cf6002c180857d1042160c879851d09f21f847728ee3101a1dd43a587630c8e391c76f9081097612fcac7827f063239fa025c3ed000240a4315806f009643cc67e94132841012e037800120520fb432a862b0cda) (ReplayFast.packedGroup 6 0x7c0d2800f1f3608d49d381891021003e4e789b30c32182c0d3800f06020e240bc97ef0d761b640a38a0f005226249408997142a22dc06689ac801f06942b5815f001e3eac058400f8ad6057c1c3800f033115ae11f86190c26182c0d381a90c3a06ac0d28179134e055cbf786d90e2a15ac12e825b2c820ad4392800b2052436482383dd0c5605fc46a806b203115ae30c860b02f25fbc36c81470d760e044d6856b069e283a300c383069115ae0d39091083623945be8beb250e16746b240cd87021f82014c017003e00a40d581a5004a20b46b2874b0b26167415f8b69019a21c220dc8fb2121051641d814487bf0c0c13f8e4e85eb16dcb104147834e06a40a341799042207441d82f5103a06941ae83df02f20e341ba958508350f7e1ef83810ad6180459d826d157915ae40e86d52fdd0bd642882f50c360de42b5461b90a20f7a300c27904e22a8a2b5c7ed03250f7e17a819687b30d4c81942f587b21fb41ef856b2b6a0bd41bd8a7885eb15acada880307be0bd430087e314f11806309861d0f9e285447f89b313ba029c8c0456b90020f7a20dca01142a26eca9689ac87ef0d2c20d43df87b2063c4e743d9816256d440e419b86ca0d8456540b1802e0094058819a877b1c9c12f42f58a7e03320cdc1a9034a066c11a83de833706a40d28235028905e60ac8821103d051e1c188b082371d643a88600815f06ac0d282bc801f005c014800f0236150c08e80af0ad6152c2a1886d0c1618743c091b8815f003c08d85430a96182c30e87810052005c057412986fa5bf208dca0f028e003c4d3860b002e00a430e811b141e04a440589a6828f03343fd8129801e269c094878d028e03341898a0f138e0d7c066831306020d3400b802902f222ec08e874b033504a6094800f134e283c0a380cd06260c041a68017005205e408e819b0e9622ec87890f306ba4aa20cdc921019905e606685a10b8e0d3400f85a3094e1ddcb96861b0a4203f497e88e50c42401cbc58b1e828f269c0078a0f028e0d941b18129135a553c50a414786020d341c588bb11ca1d2c4478eb701fa4a244908860825304a418f80cc8253283c00789a70c16005c014861d0252046e3c1811b25122182094c301069a06ac0d281290f922144459838b117623943a5888f077904a618083f6815f0474490400f87b2269c50780af10a200a400f8147069a066c50489a513e226b41b185bf05ea1f9c84892a302f20a4447188e5024e04a4940888f001d0bd65048301060e0bd44e347e78b420d3449689950fce20ba496c34d10d242444d6486190c215acb3a49218356069416143d9870e0f640c849018586202415e43d9815e24042e495eb003e00a41ec814b1fe9240605783850c3a0e1c411860b0c2606ac0ac83e307bd1e2625284d48c7b0c443c440af815e033431e83010ff5202e0d581a5057e378415e463d815e269c50780cd07ef28541b2834d035606942d088bb2cda1882057c9a7015e282430e86130f9a069c1fb830110160bea1fbca1506ca0fdc31e8bc287ef28541b2834d035606942d083f7117618843a5875501fa0b0c57243f786ca18f2057c9a7069a06ac0d280af17d62c7c5f2892106be00cc45d88e50e961d544478af5077b3adc07e82c2815f0d941de80af11c6265c48095ad161a56045c343bd94120c040d2830716362c343c983bd07ed248658f830717c924065de9407162d23fe5048795138d23ee4719281132e22da478c30311df0d3cb2a882e91db0d3c1848fa51275236696b980c91af1aec6b248c78b265b4a45dd72b071521460ac88508db704ac36d48b79eaa5d9cafa444b8a72112a45ad2872bf122ce1b1835f14a122c6381825c9153171c2a185f090e7164c2ed4431886607f4218481d903a09cc4d9485190460e14954481d828a273a2b5c81d13d510be24188ee883749ecadc43f787ee34840a289d50d4a0f7a202c5ad02e10fdebe68017003e0f7404743df87be2cec13b8a80828b0fdc4288379142a15ac18d81a510a215ac0d582bd01fa0afc3a588a906ee0d74305861d028a1e0408b89ad0b8a10145ef9675147510163ca884113364a1c50789b3134e0d649474145af9a15ac43981a510a206ac15e82bf0c3a0de41b986130f9e22a41bb81a7002e007c014877d028a04740c7808f0d4a106c21781330a462e7c20248a990a20dcc4e3456b90a20ddc4d6856b10a20de450a43f786420fda2b5c851115221441b988b1138e0d744e0881b02aa15aa458c1a710a217144cd835d113605ec05d835d114e210a454c3751375229e1278249231515ae13f856b136521c64388ada90a32144bd896ff10421f9cb7f860b0c3a214441097b10f0643ba439c31b1a4121c63aa8b7290a306a40d58851069121b64308bdf15e61d5c5d8486190c22b7c3a98aee90c31d543ad8baa90af3e846904851802e007c012815714ad20ee0d481ab2fde5fa41a44839979a2bac3aa8bce903f0ddc954481d938204044d342f7862e0bda408c0170352069401296f49017069c00f80290356051cb9f814a87bf09cc13c8a90819b0fdc18083df019a0d3c40e8811212220441b1880a903b03341ef83f7069e0c040d2827313660c6440e89c6819b033450743df87ee0c844e742f7834e007c01481ab06e60bdc1ef481d966a5e32408c9ad0316269a405c8e32502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12445c748fb93be20640aa839307320e5c2ce88dd120a114c3608b3d031e23ec497c5a10b3a28b247dc81902aa0e641cb856d125e225c43288fb16be5c1451848fb872a0e5c060846a88bb1174490815513e6284447d8a0b12c627444b489ed122e25ae2e189e692d3171c1c9839706ce15ac23a818f1406277c4d489658d82371a4b1c393072a2574917924313da10241b3495d87260e643a98599270641824abd66913cd23ee47d8a170b8e24844ab85f1092e279c0698a0292af171440c815507320e5c2c685a70ada277c7c989a891f72484b058383137a23ec4f3445d92ae2844494845c9263112450b445d903216fc490815507320e541cb856d1262236c45192d51342264caf2850513921e344ae8a030d42117440a874b062e5b4c4e8495d8972285cae489e692af255c505492b87320e543cbc12b0a0e24ac45195e481231e5c1b4812b0121255e5088957125316744ef45618ac224a4c09495782aa16fc40c8399072a0e5c45e88db11ca24944c985050f1a1e4c50b862513a20d3c1b1981c9243055429485550a92153c4f98a0b13da16fc1fd89c91242284448bc599122d24862df8399072a255c28292d5133a2484c098a1692af1e343c99403142d24b63a98599098d24861bf855a922f0e4c1cc839710321d4cabd893091f723ec2e1815507320e5c40c88bd0b42167448b8497145a2dbc13c818f1649245e1cb815511f6170c1cc8819117a16742c680c5072a17c42e49361113e219423986f716fd23fe2e180c5072a0e5c23a846b122e228c9b048fb91364d82473c5cf1dc122ce45980c3017e35c2459ce0701823542458c16b1c3a0482454c2db030d229e3f08c4c90e305cc0af92d290db120c66648619296045c14183112d820af4000961f012e218409c811090c30a0c18896c1272200b242fc211051208dc953804f005918ce06081771132567a2b2c7e10aca18ca42bc7d710a34b641ec483b83a25ad241cc1f3047120b6af096c8903f16742f1481d872e0e6445e481186f658122b0c5630ac21e4c282480b887a05ec44d889f120e21dc432845501d20f942354803860e0c14632480198ea0c0c64f47ff809a399408e41478d2606e411b814720ce08543fdc76501dd025612c809523a11fb62c9958d2ae91d4602187508fcf0dcc9e6960703ae0cf43c6975504b91f961b2834f119e164c1c587e50fd655f4bfb47e186de120c37b934a8faf16442f144f989fa13e48e147b3a3ee0b4c8e74265866a09923c8c383257d186e24a9622839b091c03381cc801f003c30d4613801e184a058c00f0161033600780cc815f003c0574781801e1eca231c00f08c518fe007863e8e83003c3a044bb801e12ea25ec00f0979156e007855a8737003c1cd41d3801e074a1e3c00f078d0f9e00783e687c3003c1f043d5801e0f521e2c00f07890d1e00783468677003c19d430b801e0c2a09cc00f02710bf600782fc8353003c0d442e9801e0ba2172c00f05c90b6e00782da8537003c14d4299801e0a62121c00f048508a6007822883e7003c0f941d1801e07420e7c00f039d070e00781c2836b003c0da41b3801e06ca0d8c00f036106be00781ae833f003c0cf414f801e053a0a1c00f0285048e007812281df003c077402d801e00b23a8cfb90c6e217a178c2f1106d1c96252938282f310f40bc46db8d765a8a007c81d043a003a285c6bb2d610ff6b0b850b24a60ff4891456b8b4615aa329c5930859191624a85fc8c7355f4c094621870218ba30ec1bd2a4d186e2d581af2e59186639a86af0e6d184e06480c7005a04e46e2460b8d460126103804904010ade15b8fee8bc3172c0c8456b8a9e1ffa2a1c0150022052a201c37b067a0a2c11241ab869606aa0d4c31303510ffe2958402845f000411743fb86d21b6a1fac1591dfd0fce1fd83f287130fd47bd42eb866a0baa1b3c5a311510cfe2a183fe85ef173c32242f387061e4214ec6373069051619b814484df1054a5342439626090a0d6c37b0359092e0ab960e848b056c68441ab8606239a0d4c37b05e5069e99694b6834b0cfcb5b419b8c725eda0bcc5bb2d2d051e31c96dc828b0d1414e40af8b9a02ba066c5cd01630de43299354815f18fc426403fab3e4d24c09402586f2582a00fd0130bb5005e2f0893c801f26cc007801702f25fbc35d805d003e06a40d28235019a02bc0128ac5153e2b2c55583550b3a20c44c9890d031e178c55b4025828a1f5c30586bb00ba007c0d3861d004a063c0c494491b260bdc3c180b1007e29a441c80bf1fc102c6122824b1f7900fe305861d0f0602c401f8ada8163069c0588af5007f0c5401f41458d76017400f81a7031e06246c989bb028a2c7c5818b1106de02c20a2c367028a069c5f58b77179e02c62c880b0828b0d9c0d389dd13f228542ce80b0815f03344dd81a9034a08d40d38025031251246c980af071a051482382471fd10336bf786bb0352069411a80a10335007e0d481ab10460de41a4401793665fbc00789b3139e03341ae8147034a1aec0d38017003e1b541368ac515560d3c2ce8831132a21a41c5830110ae07fa0cdc9a72d62283a066c0cd028f26ec1378a00819b1aec36a80cd04da2aaa066c05d035206ac1a488230016066c1368ac5069e167441889950d4a21a4be58d208163123c014c8a72695003e4d981a70352) (ReplayFast.packedGroup 6 0x4bc3c682f8825f101c4fd8395073204bc17ccdb525aa2504bcd412f825e28441f482f9142d0fa620389fb0b6613d440d85611416101c4fd899f08fd0be620389fb0b660e641ca974d135e0be41bf879713910be620389fb10961b944f381dd080e27ec23c89de83bb0e541cb8ff908d104be09789c9080e27ec2d98399072a0fa4283812b059a26bc0c488a313a104be0ee8819080e27ec2d98399072e0b1c17c88fb1032101c4fd85ff001a00241cc85fb072e05cc09781891112176ca7789d112f624fc19488a30f4a4a1c3ef882e87d3101c1f489fa85f3101c29d89fa83bb206420389fb0b660e4c1cc83950ac21e8450589c903ba27b44d289c306260be409283ff124a246c26484c701fa1d2cae242f98506101c4fd82f906fa23644d741dd880e27ec2b08a0b103216cc1cc839520e6270c1aa890313a20d942ed88a300de56c449e893f0d76248c9438507105e04943a583010dca101c4fd85b311b226bc1be83950a0a58144de82f905f61034127826726020cf414481dd136a0f1c7e34505880e27ec2d9850491b30e641cb88d89207101c4fd88190b660e641cb818911f726bc46cc15529dd10361c983950aa6421c20690648b370e641cb85db0b3624f4195832911b9228e2c9834f0b3519fe2c988d9127517b61c98399072e41fc83d94ee8b370e641cb801f065a0cbca77448b87260e5c2c8848f091502c62d480b08a770e541cc85b32ff10fa696a89410bb501562d683e9080a01547df83bf0c865fca296c809106d14161cc839729dd122e284845488ff101c1c98399072a0e5ca77907b21924274205855688bb0e641ca8db525b61932203c53b031e101c24589a8880f11fc259840708ba14b2245c50508fe166c0a985ed0a76101c1c98399072e206c2b688dd112e2464bc784c9098e03f43a589f313862ba424545058a0a285a2f6c505080e17b42e285bf179117b6282853b031a101c53285bd14e9141629d818f0a09158633f832d12ad122e40d81530ac21e844e4447f8916274423f818f142e14160c68505135d15861cc839512f114160a18a11080e27cc40c81550c4a1e342e4845d07320e541cb85bf13ae26a42d0856d103a228c49295e50a0a2724af589a688ff122c4e8847f0bd914d60c48a6488ff14ec29a8a0b13da267c22e818d0ac216845aa8a7106e211fa2b0c153135e206c1cc83970b8a22f449445358a7623ec22e818d0a6a26bc1ca81530ac219fa47dc40713e514d629a89d68cff206c1cc8395072e16f43c989268cfb0e4c1cb80a50b3e11522f6c18f1351168e1c983991259101e203853b89162742203c18f13be25a40c684070b4614ec2f68a428a77167c4d5859f031a0e4c1cc8397014a1154487890b112e40cc7ec853b14e217145f645a3a6c624ba29dc18d028623ea203c18d12d2277c22e89a912ca101c5aa8a59028657ec5ad86bb1036171433f44078b3e06341c98399072e029422a8909121e242c481889720660f647ec8407004a168c4b186bb0b8a57ec5384407831a26bc2e2840717c2050c5f3440787260e5433e84070a7628444a989c28b470e5c2cf8393014a1154487889707b200942d1896392c62fb24b4c97313bd23eeafd86bb12e2206c47d867f0bdb17b41b8896892e30e4c1cb8a4317ba167cada84531fa22a622d1c81b02a623ec2d1492f88ba25c40a1892f130e2f644d58a36930f050c49787e3130e29c44d6836d158d261e1c98397130e3b2c50d4987935628c44c38a2493570e4c1cb8eca930f0da44c3492f925e28fc2cf8b78931700cc4e4496b81c245aa29dc53b13d9122e24589de9253226c4c5447f935a11fc5cb492189fa503a245c2791406248424585c91d0225fc4b589af13ce24a44de452d93ae27b429689f292d3261c518492988ee25a247dc5c511f5122e490845d091624a24c5c98b135d24a65ad8a5916920d94060847d1251122e490848b13560d944d7898713cd26b65388987172d26ae53a8b9b06c6261a4d3c535141526961c98399297e1d6c9c1498b9bc6279a4c3c0c1125125fe1b08363149525e640e953c92ef13842678099080924c63028440924325cc498892092e711744b8c48b13ad25be03b808e92d711744eb496587260e5c4b24969818a24a24b1c53f15ed1d5e0a087c91d4117862f085f089ab1d5c26a495787320e542de87932e8656b247fd08d07e9117622e88ff13be24c423e89e688bb1174490c18b135123fe4e8818d08bb11744d748fb8b82297a33fc1530b4517b60c6818f1435117622e89570bda23ec0a18b2911fe156c55245ed88ba19fc49085ed142d255e22e892111f617b423a8957018202fc557855b8706156a4abc3631252279a498c393072e5afc2cf8ba492530e541cb85c3260e05ea47dca170cff277c33f85c51eaa227c43289e70d0f0e541cb847d08d519fe06089e68b470e641cb859f014a5492260c117251112161a7909088bb25ac508845d10320554242889b12522072242c4c10909166613c8a0289830d8c4ab4485890a27440c789a912d60d6c2cc881902aa0e641cb867f11ba226c44689892d0a3adc91d905d137a13044da80a1256220ca242c9ed0b462484343896b090a24c2343c3710b8a274440c815507320e5c3434485892e1212343c18f1352279c2d086872cd1121647d896308fa12145b7496396be)) (q (ReplayFast.packedGroup 6 0x5cc3ee80090b2a057c2038395020e141c2f690cd2142102c0ca855f004a285a083c1730012057c2038195001b1f743cb87f7111100163cb8005001a1eb2002c005001b1a1c4cf8a0a800b00243cb85950a0e0cac2dc85db127e223c0b2891b127a248c34388290fba17fc1cc85fb072a13244958db50f4a25d443e896d000a5e3c4f6400580121e5c2ca85ff0726003400283990bea041c3ae84c6899300243cb8595072a13245df90ab0bda4284866840b26591a1e00487970b2a1f6448486870a0e101c2ac90cc921300243cb859511f6240c28348fb91f61e5a481c5a9072620dc83f84dd219921261ad8a10908f1e6c4ef47dd80121e5c2ca8399072e16dcb1e893f13ce403c4ef41df8f2e16cc00487970b2a0e641ca81df1b690f6e97683db00fa3fd2264cba109922b9a3a4c8212bb642ac3b885710ade1b4436584bf04520cd43a488490dfe06ca264c79700125e3c0808891123a13223d8c7bb0f6203ba304c21702710c1613f8305108d166637d87b8825f598c25385d11fea04bc29042f38f920bca229c7dd105d0026004879687ef173c0e18186801326a4004845307ee182450887ad111227b429b89d7121226bc0c489d112061662484c9ed0b1e16dc40d817302aa2074494490387260e540da805507964882304ca170012114c1fb860914211eb63d689ec8c13101c30486872e9a1fdc0cb46098b5a0334203974d032d14ee88a80dd23210fde1fb84532c2a2842206c393072e1644246860928a90fde2298a1114160024229890305f214ec29489c3121226bc0c489d106ca0fdc4d785b7108255d43c689c9081a3a82484c5b710360e641cb815513be164446e893d201e279a481ca0b11f714cc4f9453b9422282c29989f3142e14ec50185ab019a09e44e848a39fea239c03e809d05b6033a444c9ed0a72282a3fbca1713da00943d6c52b13e5114e22987ad142e26bc0c489d104da09e44de935314051eb62dc88190b2605541cb839911ba24f432989e68d0f1a1c5df853917411a1e299852b17591a0e1e688e688a700242d185b70b2620642948399072e177449e893f132e2374943832d065205544178841135e1f740c48a0b13a209e41d186a3140500264d480090f2e114c2c98399072e206c2db94ef065a56c437285db127a4b8428389af031227441368273137a26d41c092ef13ce277c05d868689c716ac25384e288a72844004879708a626a2264c3930732163c26444538b6e0e4c1cb85a313be16442eb893f120e2f0422945a3891e277a2b0c58b0a6b0264b0642f9894e16ac29a877d2ed6045c4a594a309e10026203800913f5020620285ad2e8a5fca004c00914160be4040453bac1a5244365814f09171bfc2f443e98b9a129c1c281c32cc6061c750812f8a4e1514aa64081825e26a4004808114220fa44d485ad091603340c48a750a0e0cbca8b8b9a8917122c4e845358b5a129c3be811709c71514276448b87d226a42458a1709c6166c2dc85b52e9a297a271c301060e27243e4837f03ba18f4a8f89af12fe5f3a245c4730b3616d45cd859b0b6a16e452f974d135111ce18489c287d304bc4f9408193e6285c3cb83e90f2e020423989af0b26122c49d8993121a06243298b288917138c0c48ad5165a252c59480a10b6a122c59244f38b6a2ca2271c5a3123a263cac18329122e16d40c48b2888e72cfc0c48a6c8103020450541dd870a1f24b6b40818f2e02040ee8301060e27243e4837f081a547c4e1440d828226ba0eec8a30b6a0774474890d0bbe0ffe2478b5e83bb0d3c2e6849907160d7442687c9160d02062c985ff0bf617d43aa84e3061224ec47787ad04f2263c4c9893910c624344ad87f70bbe124c3414009935204bc2038009142e0ffc27980811772009459b40819032164c0408b310a0e14d2040c59310320e641ca83970b9a1edc01281dd167a3a04040954f16522a943728a550b6a03140aa954908e50776012859310320e641cb81dd081a29520eec0250f6e164cb3186e503ba2ca2279cbc5004a2d021ffc4070ac22f445e287b711122f6424a84f3127a4b841ff8a712cc61b9429d8b9687ff101c5e8817307fd22263db85cd080e2f441ca83971d020204aa78b97158e25fc3728a710b6a0314239930502f51e5e20389fa83bb16d424081dc8ac31e5c1f4888914ca09e42b08bba91b316d45c448898f6e553c1c387a3880e065a3cbc407177217340998e8104da2ae22b0d35304da2ad229dc395072e16d4234450787320e5c206c1550b7253ba165c4af02760434a39400985962dfc1658b67133e5244b0685ad00aa0022165c5070b5a101cb069491133e1aec3a58b4d081a0b2cba6800914ca2ee42dc85ec85971034203839307320e5c5ea8bb717ba131c2468eed123d00263b086410fb217fc1c980090bf60e543db808108c607e490f921d23d61e8c296897d23fe22e4165948a8a0f101c1c98399072e5834b0a9491036a1aec02a840d0e961584263891f1216114c29d8bb90a0e2f522b0cba10a0e2eda29dc475090e11e45c4850716b61534b0e45078dfe0202282d0a10a2a43321f4c5b907d111fe2da846a881b101c2068ba30b2e2daa206c58f0b222d8a1ffc363172e120c4d643e982aa0e5c1cc88190b2622f449f8872825f26a420389fb025e0be62c889de825f101c4fd83950732) (q (ReplayFast.packedGroup 6 0x1122379c6f3193205ec65b875d031e30141ad87e319ca063461183710e991d7665b8c9902f6337c360818f180a02942ce8cc508b23e4c48746f3993205ec62b818f180a32dc379835b06da1d36a168cc48de7063461146db9d365d3c79046bf8d76116233ec0c10cd511262aa84488beb3d54aaf80e881cb039489c44738bde48ba0bdccdd08e605ec2fa8ce30b2632641a7827919be09b462b8cc50b6a120c329893d1292265c434867d0d0f09cc61e467d87020a149a98c6f19ca0d949a5838b10821b9418083030f1a581464245ff8de620f432f8468850b08441c08159162654ccb8781d104c21c6c0869679050a160cba045fbaa8a380418893028bf31b9408545f5833211ce2398cdc8bdb594c48a95928a0b16d4662447388e6338c0bd8505198a5894329875f187911ce671817b08e6315c2e89355031233143728c050b6a030c1ad866b196d0fbea9983ee8b470ddc556459bad5a35bc10f828e8adb10acba3447388e6338a283cf092c5a3a22239cc5708e63392282c189180911ce2c9847289e712542478f0689930d547b544c789061592230c24f01d105ee0bd819684fb00141ac83710b2617749a5893d127e4a044cb92871bc6503cc0388310e76196431686bf12990026187800882f7337413e817b08c2338c6118ce50b72164cbd08cdf19c212542ee893f250e24ec07f8c6e88c305ec6718c2318ae214c66f445fad160ecc3a5816b2c2620aa0bdc27d08be338c6118ce52e161c0c66285b90b265e84bd6831b19c23214637836902f624ea22fcce31846164c62b863525021d34662427d88c209f479c81e71cba35e422f8e1304220dd4782859d1cc6262449d97b11e6d117e22f8d788903353430f8d7a84fb118413e821106ea12046118e63127a207c3298ef289030dd41088d7f1e16398c49e87d688e71f84662446383724a840b5898c88c3118466e445f80763c7a13ecce31846315c13e845e88c311741ba8ce3184630f41ac845f2502265c09e88b703ae321222fc93d0ca6331222ecc3d04d2315a227c1f310bd103637b84792b2d03563da80d48483226c44e885911a20902203c43d26c2031437b95a081eb1b5c174407f81ea01fa1ffc59300de1b6cad842ebab064b5c225414b81ea3e6c175807f80fe052a1edc4790dee13621d0c4810dce13621ccc4810bf90e5e10883830e0640bc95f85890e8a19d40f992a6872b0db424080c50bf10e4e471893d13120e2c43987eb118d05ee4c48993250224340bd85dd0176118422f825f2c9a4912168c37110360554940899705a2221a004c2831c9a00220efc4d10d421cdca3487350cda07ca0eac283062257320b2c34f2aee49ec24c413584220dec94c93fb2a662b240f281f2824b175499940ff86365c42006c0050eaa01949529675132603b407f8867026a417442a88848013226c4cd940f2eda1e3409283a0800b07541c988fb03aa14a40b2800503be1d5c3cb8393001a00242ca89e70b6a0e542ee894910d2262c4e843958b461e5a0efc79703aa077c444439383be282a0eac1df03aa1e5c5c985b5072907560ea80090f2e16540a98399072e0e4c22794ee8727075400680090f2e16542da856d172e2ca41ad895d08ba2c1c24c830706be2394474971f250e24342ef879b16bd07563cb83ff07b60e4c00487970b2a176c2cd893f06020c1c239888f13920754ae243db801a1e5c279839582ca001400487970b2a054c1cc8395072e53bc05c954f214219b428283da872700344e8874b00121e5c2ca83990726101c2ed893f1236131c1cb815329de0cac4a48869065e059400283950066513420680b92a9e42849b1866d07b511760b280050f9205040978b82881b2c2c3be8ad083bf059400290070a0e00343cb85f50bf61e3422e81df165a1034598445d8f2e2c2c2068b0e83bf00241a684630bf61e3428384c90f2e5e2c18185ed081a2b845d981df0e922e9a0efc4630a0e1e5c2fd878d00120d34264978b060617b42068bb30f2e17ec3c685ed081a15b428381df16c51036295845c83bf1e5c246840d03be1aec29590ab15c117b62b684630f2e2f1457390ab0e921aec5dd840d16cd118e283879708c6002440c85ec8bf7553c00245f5a6ea00122f6c7970b2a054c1cc83970f5a53ba2b6c4630f2d141e283899f1421141e283800906b620643cb859502a60e641cb89f30b662374446893d1312417442385dc8a0f401c00244c980121e5c2ca815307320e5c4718507133e0014474890d200e1322283ca1110320ffc46e44c98f2e00243d6935b13e5118e2d988d8800b00144d7400d801a284400487970b2a054c40c89e70b6a207449f8652880f1e5c1ffc5b513cd003600487970b2a054c1cc8397001a05941ff8903016216c4a7743ff801a1e5c004840707fe177c4ef893f120e19f2203c165001a00243cb859502a6101c1cc8395072e53bc2f690cd2142102c2af80250aad0ffe3cb85b507fd00363ee8a17001a001405885d1135d113e40c8a10800b113c40c80051421113e0048005109200243cb85950b720e5c1cc8153103a24fc46d8993000a113c7a78b79201e2e5a227c0090f2e16542dc83970732054c2b6889702ce207449f85dd089e277a083c4bb08c61472002c005070e05cc3d14005800a041c2d48165019a27420b2c7dd142d041e00287970b72) (ReplayFast.packedGroup 6 0x3172150c3231c7a1b8c15049279d9a38c4b168e78923f0a4441486310dc60a8475f491784da318248ac93f250e229c1368c5f069e20bc418874b0d7641ba453c26d189116a671888fb114e32fc2d48c7e91b338c446c88fb84da315246cc8a7116f32cc3f08c50914f178c49f826d250e2226a5f8c5e910b229c64a486b8fae324a42dc483091e3aa21edce5b1baa0f6c72848079c4a131c79347f78906123c77c47a39ba6131c72c46db9c1e131c78c465d972217722f5d4bf25ae178a2d4c3030eb623ba283c1f3159113160ce834885c3123c2da88b7122257a215bce371b9a17b471c42a1856e39ec1508e40856f16dc15b8e711cea389c73c848f0cb90ade2db82a12aea38dc2628e3a85433b04b98422385be1a1cbd682a1056e175417085f90d0e56942d488d9003a23ec602850709e6123c11185d90b6e3cfc7958e9b060a3982283c5071e190ade2fc868706ee0e3c7e586d5003a4d4caa780b90cda524c37d93ed1fea0a64324899885430b7c34397ad0d0e0b8415085d5003a0adc279c31b2e5d117617192f2854317e42ea82e1054216a446c85590baa13cc5c542e185c20b7e2ea82de85c31a1c1bb97b085bf00740c942b7980a339448a893d0446265c78495751d11088e49e893f132e223c1ec891f1cc1025e17087a503a2097200ec2df0bf2088c34385ad25ba5244ad2891702ae2084bd6845d06ea5c4418d85eb2fea0adc1c68097003917ae34382230bf21174b88831b06ea5eb416f85ad2922569448b8157104210148108fcd0692085c00ec01d19c2308c6378c3d190a5ea4672445d8bf2088c2d695a508b90b7e11185f90d0e5b3c2d692dd031e17ac2028fef05bd17ae11185f90d0e52442d695a5031e408416fd7b305bd139ea4881b5100e1c0439a44dd81325d22240c1db0405007634385f92e2216b496e86cb2922245c817801d0cce048a1c6c38d0636550a218c299205d0076817870309ca1cd4a1283bc80230074008812085bf5eb44cf83210d4617acae182012382205439a842b0aad088e343818f09e617e434385ad25ba5eb40c78133125e088c202891705be12041ba84dd0862222226ec231125112060c7848085bf245c11185f9080a24bc343818f026616b496e8379093e139c7f791e32e160c04a4886410db61e8c16f85df13061d2c92685590aba1374259876707ba48ac17494cf073e09dc3c687f11e751e8ea4886410b5a055c41086cf28c208c417880ee8db7287c068919a89cf04cc4a9831b2e165c4449344318fee268448685df05bf537c13b8dea84471a1c49683750bf20e3c497818f2922220416f813302d6245c0ab88212f5a3f341a487ab0422085c810822309ce0d1c0d784f30db6377424f83cf0861088e3e888d923ce45e4933822310d51b6e2ef893d2502265c49987a30db51fde42d88850fee503a494d803125224f44cb89331cc63392442c85b04ee2214a0749339b02357c6be40f182ae084445880f10c5d24be34397b312590b7e343892d0bf224ac2fc85ad0d0e20dc1ba92dd0c82055c36e87050f560e7c15980f12a820b7cb88492b8b5a0dd40ab882104225c4431782f101e224aa3b6c5ad0ed9249ec018927125e4a0449e85dd0b1e3342240d80309e612044979281127a24a2497c63518ad24b648b80d1143e1a1c0c784f3093e466a495c1572f8618ba240cd690b221202494c9150bba164478649279af609c46a6491783121a1a46cd67119b913ce27996c71e691a1e2fc891711b256d434349258182170c6f186e7278101fe03f825a8f731b547e597970ec220ea3dac7030f723a042b7902f0f6a1ebc48c81b32f5d248ebcb8228923f397caba8e2e923308a4c0c4917922e1a1e3438c98922f066446c97230bf124563eb8cb6920702b40164481890236023c5d7970172240caa7476d92120e0c0ab88212d9e5244b0687610eda36ac17482b50f163f3414797f508092426bcb84bd261a0ba43da981892071ebc17448fb8b2a164468f48f98dae1b3c077410d862206e4141810d2c3d236e0ac831103720a0ca6d810d87664e44b708213021a00b246cccdf04f2326245bc5b501861bac23d4899a8c21c0c1c186a32c66212c3d781f2911335ec13b8d3e910b3cf4ac88e948fbf1684b5f8681112e1f7c4ca96d290d71fdc6df485b9e7a09dc6df485990b2385413b8d9090b309c41348dba85db0bb43a29762823718b408d481fae0a4b6440f44c5891e13120b3c35302cd215631a9281127a16e42c88b8c8e171c2c9d347eb921a10b208dc11b28ad1e6e2dc87ea8ebb1d743cd48499fbe10b2423c42d11325d3a40ec5930bba4b5c4aa47f79b7a1e546d246558caa18d23f5c5b51ad91f7647c97048f5b16e443586348f530c0440a46f18dca03042e186f08de70c6c0dc898c8bf3338c0bd86f30bf232da3d1cde3198917e63d18c230b3a0d3c1398c3d04da315c13c8cdf0fc633942e29799190a5a6c0b296d31aca33843a586bb20de1a8c637872f060617e23d1c7a319ca0d940c58c052d7e5e24340888d112e337c1808997132a52cc662874b0b8257443c687df19c21a8c40747a384da315c0c587e3180a5e2466f46f98df2259c3d147a5904a4cea3cbc7a912721e5a08dc9610f450016002811a8f470014499479b800a24da3cbc00512691d76002885a8e9b084c09c4449892e)))) (q (q (ReplayFast.packedGroup 6 0x16b441085cf02ae129c2c5949109c214d40b842b78b5a20840ab8141027604fc0c0850f056e0a8400984410c2a0a3cb5640618b5a00442ea81972b4a583424f86cf00c210642d4893507b6123c92645a99d42239c3398346883317542d695a5093e065c09d84190b510186b0686cf0dae16b4ad287d9133e12f43d8805505ee16a429183d1079619dc33482a1170a17ac89191f52456494c1fe80608b5304fc0bf886a8a4b16b441081570c5e08ec14786cf095a55aa20cc5d5032e060409f813b02820ade0ab8115033a0adc31743db9d6609e478b40e38b6e4a0c42089330fd6268203ccd311019004603c85910b2632fc2ea8197083201e42c88593197e004425385d5032e173c2d485d5032e173c1ed81872e4a055c00885ab094e20842c580790b225244071829f0c1a19cc22088e701563dca071c38106ba3a8429485452fc6177c4a48869192624a4c088c6880f3004408a85ab0baa065c2e7815701c6050409d813f030205fc0e1819d0156027c2c38d6f06920a3caa0860f00f112be25385d50a3a12bc2a297e480f3175403c44af894e14742a2937709be126cb659123245649041f2852480f3129c257851d09d24c3c03c862d88121de2257c54526ee126c3bc4419827605040ab8011022a04fc0ce818102fe070c055809f0b0e0d2415bd5412921038e2ea81970b9e038c0c3838106ba004425385b7056e151c290878d0c5a210215bc4af002217540cb85cf01c6061c1c0835d2e4a16dc20c885b056e177449e893f132e4a1c4ad87e11bda24ec6f74419894e1064290878d2fee18b64d0890d0fae22da257c011094e17540cb85cf095e16a62a393570a421b5c36787b0895f00442ea81970b9e038c0c3838106ba5c942db94910ece12bc42d85dd127a265c420895b0f1a1f847508ded1bae14a4b1644af894e247c20c97210a4110662db85290bb624f44a4899710d2255c3f08c5d30223122071c5d5032e060c00884a70b6e173c1ed80e30682239c293891f0a521e3415b85db2d0e24fc6f792871276151c6f643418b56129c0ab807d019e02742c588250002002c9de8545079607cca3f40e3822a16ac25385cf02ae084406480c705b606bca0a817101f60d04144858b08320264302860d01c6151c00788e70a4213ac200874b0f1a102441d84af10b6495c6498c9d0d823282257d7f713362684943890d2da61f5c2168efa81c7055c2d584a70682162c0d787cf2582149c27180e287b717540cb80110b56129c2e781571042162c04e84410d9e5832008c011051b163c2c88cb4845f02b40e1401180220a343ec85d5032e13d41ed8211045e05044578417024304ec0e18121015605c42b9809e845f13d414687d900220f6c2ea8197070224dc49e89970b9e061c2578015015a08440ab88b1254e08d40b8822f0ae216a43df975a8b53149c38d8520882f0844b6c43db926e24fc943893d132e16dc20b88d906ca5fdc2d483db10861964163834f1062231c136862d0d561cec54e879692c353ac63d471b8a9a249a257c5d5032e060c16d84af0b6e173c309871b12ca249c2a689610a41259629389618f1a21041b58c7a8e3712bc2e7891f2fee249c3c6871a926f1f5c2168cb2924f4c04aa692be923f149c4b2851e8833173c063896105b500462ea8197051a1064b91849f0022247c2e781870702221220cc0112e46175424f8419123f04ec09f886b854202b42f5877888331754b91849f00aa16b42e7818707021c3c25e87bb0d260fc420c85eb0542023c38dc54d05ed17ae0568561808e101220cc36507fa10641e58b850062136220cc523086a14a401895b087e30f440f086788543048401680ab080900460c182a1043e58341f88011293604821f8c6cf0b5a20842e78157080a02ac2208fef0462033c2c5862f00f601c4256828f063207fa150c1830b5a20842e78157042203c4b6c840505b612bc2b0428d8baa065c38d828d10d624fc943893d132e0a841be972502821b8c2ea85b710b60fc420b42a19c320c8c150891f124d105e2f582b7098e24dc75a43f184225b6416d941507e21e3441e86e52f065bec95f43f1895e173c17b85270abe104420c841708160f74891922b239a497492f925300be0fc2146c71b0baa065c14688848e3717540cb871b12ce25a22d4c5a9114d25a646c88a692cf17544ae819692cb14a43c68ad892bb5244a9885ad1042173c0ab895d12c7008c4b0c4af2ad52576a4885ad0b9e055cb0686d70d9e1e1c39f8441013225360098121080924c6220873e8e370a3437182112db21c6c496c48312591c6e10883810b6e173c2ea84d90bba1b9449e894925de5e0c4cb92e110d202ec0bf83232fee255c3c686590e3612bc17b85270abe0f041ee84110832102c20b846b2456448c92e92530fb610f496483f1806e0fc2146c2110702173c0ab88210b5a52444a6862f2a820a3401184af0f0e24c42c5495b9d7255d4739495792ae396402b8e9092af0d94c0895751c59015e1a58056920702ac481494d82ae08441bd87a52922583449cc6d70f0d24dea5f8eba926b33dc29c8cda9267332c29c8cc2925f0a24317465d9c6233e46608c7919b6123c32e45eb9c6237bc6e68de90bd6379a496c48f196524a662e84c71995174e7188cd9191a174c67a45e38b2616dc45b85e3127a09b44cb8c4b2aee) (q (ReplayFast.packedGroup 6 0x173c02c80110596044c036800b02ae07140c18205055e038c24f849b056608ec28f8583095a060415cc33d033a01c421b868d0d320f8a11dc11302ae01f41e5819d2a66027c0f9823a8567175424f9559077d0abe241848f10b61fdc14f8933119e3bea071ce310b9e0f6c85e924d1c3224d41b2851701c6587c3c6819d00fa148a102c1571042524416982b325161da43bd82b900fa01c403d83e30a46199c10241c58baa065c2e7805900220b2c08983db00da002cb928079034f14d426f40798baa065c2e78059030e0cdc00882cb00165244945823480db016400585d5032e004416585cf09ea5b3c03c81c50a9a1384155806d017605cc0af80078baa126cbf291b3000e4732018c70f0062496a036c3b7034d001e07697e50baa126c148922b063e4834186887b1106001c09882c7059a01b40e341c580f205c42b885d5032e004400580592d9e0b2c2e796470a3e14843c681c501760f040e382ab882e0f6a0e3ce310386245c14f8eb31d7a10b421e891108fd070e15581c2838b173c0b885710a421e3471882cb02be061c19a835d038a070c19341c5838a5b843fe82c280f301e4294854d0022016400585d5032e5b3c2e782cb02260f6c0b9815f0a1e38c414888852fca177c718891480f317540cb85cf00b20044b81815700f2060c0e3807d0a46147c3dd8583055e0cf41f1831f2d550abe2ea8011032e01e40c181570301071e2ea819700220b2c08980790306055c0ce8181846a027e00082ae80f3004408980590baa065c2e78187066e0b2c0c0809f07aa002c1df835d2d9e38c4b81815f038e0c9c2db8937038624f43c689970a46210c1e883cd00ee1b942c2807903e61ae2193c17304a7106496941c78b9e061c1ae8581038e147c1e6807700f1071e71885cf0baa16042bd851f0f1a0bf41e6849b03861064759980b064d070e2db9271126d027e04f857b087e1ec20c0c337038e08d202cc00b0baa065c00882cb028204fc0c0817f045e094c2d4855f05a6161c0b885730386071402c84170a6a245c14f8ebd1be2030c8cd40598856107402c45a984a617540cb822f02fe13862a685d509365f94257d19b08cf03648b94389a23e0e2459c921a84a717540cb822f0b5205c400882cb027e06040bf82d304a6050400584af08ce137e48b89351d7a13846f844679c6217542db89370a2e24f442d8e1909be265c8bc919d249a210c4ad846701ae126c9218415224916a62ea8011032e161e165813f030205fc1178157022606740e185872d3a0d2229bc50f0a6b38c444285178bc6174a155c36509bd094e2ea8011032e08bc165813f030205fc16982ab02e215cc0e181410016173c0b9815f095e094c287c91725a51386061919c895f0b2c1178573082e070a129ce31126e24f44cb85b70baa094c42d84df10821e34257849b3016493226fc36f301112be0b88571095e1472129ce31126e24f44cb85b702e215c42ea836511f65744421878d0a3a4b94257849b2fca548c8cd91f5249a0e8c12985371bf112beb8183cb095e1dd407782152e1d12be0e282c3067a5c3a0e1c13f0386067404f42abae060b2c09f822f0282055c089833b033a027c2c3843f05560d247e684af0f621a7c40b44afa8c6204c030931685a7055c202811329220674159862e845f02ac117400b8baa065c00882cb0b9e055c25385ab022a2184b4c973b129602ac0e1802d07b60d042a2800b05a6162a228c5930b2232fa169c5d52a6a126cbf2844124b6473430a860d0f9e58ec92f807d2602466c8fa825305a6312a1a0c4a70d0655e203cc5d509422e1439c40618d221a7407740118022018403c82b6853f120c2478efc80f30a7c03c80610baa065c2e78157094e16ac08a85450016162c1a0816b0156110430a86050f06508a1a0c157094e17540cb85cf0b5601e42a2800b0b165f9424d811500c20a7c008815f22e605c408784df245612bc0a0972507b60d0404e9241035e110403886b12246495c1f284511da912be29485452fca177c4a488690baa065c2e78173064612bc1ed92d328f633dcc088c78895f173c0bf85170a3212ba14fc07900c200442a382b680f3018400882b70baa018403c8011032e129c2d584e11d420a7c0b593d709d50a7e2ea819700c2004403c84e111ce3a8433981150b56129c2e78171021e0f6c1a097250f9e0a7c30384e90776103c31644e1822a16ac25385cf02ae050409d813f030205fc0e182f706460674055851d013e161c1a4828f2a82183c274930f2a32103c3ed96cb10023a9220cc5cf122e0f6e1c088a880f300440308079056f19742da8cce80f3018400885d5032e173c0ab84a70b56045403c87bb056e0bdc47383db083208e40b584eb09da191ca8c952b0616590c3964419822a16ac2ea8157093e08e40b584eb09da54641859643083212542418f248833496c92b92530e2e33ca1edc5cf066e08441a0818685ef055c09d813f030205fc0e182ef033a02acb7742b7894e0bf4a3f4079894e591c08a85cf02ae502c17b851d027e06040bf81c3033a01e4055809f2a8257da030c5d5032e0f6c4ae83db00aa17540cb8061056e16b400884f50fb25c8cb06852d0a9a127c5c286d70d9e1ec4a4891cd2456497c9068805059a494c3d3897d117221d4a2f864b23ea448c03a85eb011d0f6e2ea819700c2) (ReplayFast.packedGroup 6 0x8e20d3c03918f505c62e6882302ae02e4aa7964305ee258c1e28ff480f3055c00388230b9a129c2d5858b022a1754b4c894b032e02ac1c280790882151404c86052d5a0eecb8c84f0819f16e493c85391ad502562ea8197034e033c70c8171000e4d4c9b180b92a9e24cc04a930306461bec241920d0c7e1ca47f241a7819e38640b885d5032e0a14a4e853911f505c600380cf02e238649b181a704f233ba0b8c5d5032e05c406741b7892a257a0b8c0072a9e1f1405c838526c6208c0ab85d51266127c241920d06460b2c14081b9067a4a8411b86af02e1060e01c81b6822707cc84440cf8baa065c08980cf012a060a0dbcc8b0612318a04ac00700720c042e681b70212070c64596d10f925c940a0809483870c246358c6d038a31da0dbd363034e06da0c1c00726c6001c06783230baa044c13c81c303061fdc9a9920f241a4c0c2af842b0852081a0c1c6e31cd23d0c796875b0305070e003936303850256a0e82fb067a025411c41c38226033c0e180070646553c13c85d50f1a24b42ef894110c61fc43fa862704da4d4c90793030abe14548f483dd099a480a0e1c0070baa4d8c191849f125a4832067c0cf000e236c08981c3050a52741838c8d190632040e2c34f0b6a0baa0e1c301000e236c2ea80b92a9e127c0d387f7249a14647fa94ed29d606de13c8ea2834f0c1c0c0c2791911033e0898279019e001c0848285059602e4aa786fb0c7e59dc481966f0d3617ea067c773019d044e0038113030200e49b18c7a8303001c08981810dc6060e9b18323242d06060c08e3d1d9a1d6c75f41819d8238fc3a98e3a82e302ac05683c507ed05b624a848f1d5d044e71880070baa216c2ef893f250e044c18081dd02da042465081b908be08da0b6c301093e02e4aa7924d0a323fd4a7689608227216c2ef894110c624f49708007019e0a140898ca1192a324c64b8c4d0b6a030c3a98e052d7a1fc2089c109050a0b2c2e68eb11bda3ae42da80c31c0a1b94b68966326065b2441689030c7659bc7004109870a1b3436980ae819f001c1c285cd1046055c2ea849f0172553c926920d0f8a1434140824b037259249949434810b16b43dd84bc8107240c20240798b560b2cb4c894b045e0d04481406d8ae2542202cc6a51c0100f62db84c88073200c4004031867a1ef2016c7130e5d004606f84668017067411a4007801617540cb8007010a5c940088483091e1fdc14f8933010500462ea81970016001c01e85cf00b200441658039015a0f6c0428113015600b40dc94910ed201540cb85cf030e0cdc01883d100d900c60cb85cf030e1da419b8079093608dc36a8f110061021601e80070baa065c00882cb007202ac056802d0b9e01640ab818300fa01c403d85230a3e160c256808529221dec06781b90f9e038e3338202819f0a0c3e583e2810b17540cb85cf00b200f400882cb007202ac056802d00fa147c25685830a4601ec0388183000e0f6c00582af01c6127c24d80850f9e1a347004085859602ac056802d00fa055cb0f87cb042a08c415c8713083e1cba01ec0070baa065c00882cb007202ac056802d0b9e01641ed800b02be157c1e6803d030e0cdc0b694910ed206e403c40839d0e5f7c7784079811602140f0806d91f208da01ec039002217540cb8157030601b4a48803d045a0ac4317403d80da00442ea80072922002c02a8197059600e405580ad005a01c40c180bb0abe0f34294816b02de028402c817302ae13d401e95a5093d00f63bd8769104210d401e84950906123c77b86d500f100f61ee85df128621dc01e80e880f31a34b8c83e280db17540cb8011059600e405580ad005a01ec03880bb0016001c2af852900b205ac050817309ea0abc2ef894310ee03a40dc83dd007a10a4700403da39a46cc04191e2800f17540cb8011059600e405580ad005a173c02c83db02d605bc005817302be13d401e806d0a9a54ec03c80bb000d01e60c3833503722402036c00b0022016401c816f02d617540cb82cb015602b4016803d1c62173c1ed817302be01b403e852328ce1e340e1825280db004402c803902d617540cb85cf030e0cd40dc831f057900f6b81877130361b5c36788f904661ec41e882c50a5a148a01cc0590baa065c00882cb0b9e0aac005806d00f210140b885750ae2175402c81970022173c0af84f5019e157c0b697a50072104429381b902e215d42028235067a0b0c08692bc8073101415791b30baa0abc8e680ed22e614a42ef893f250e24f42af829102be087401c81b923c500e601c90bb216e0f7471881b7245618dc14e88ab115a21fc47a8109075e52ec01e84b7088e4dfc46e85b70b6a3ca20b6c1732e4a14da067c5cf0a3e14841e0878d022602ec03e81c7019e084cb0f4113ae4a069a03cc00b0baa01b40e281970b9e016400882cb02260f6c0b680fd02ae01e40c18205030214a415785df127e246c718833d068a0854109819d088201ec2c584a30a1a0bfc29a89171d863b3c7688753099506de1df81b70c061814389925a836f0f741df84230816109431192532482448c0db865126fa3682102c19703065244169928b040a127c36a823c840b01c4bc040798baa065c2e7805900220b2c08983db00da002cb928187066e01e429a8917046a3b0c7678ebd1da237c415d87530186468a0e2c5d5032e))) (q (ReplayFast.packedGroup 6 0xde41c7828b03ee0f121ddc00703121b942ea83cd2e460eec15b42d3a55e19b428942b7925a114416982b706de23dc1b88d4687a332046659575199d0eee00385d5079a5c8c0c4803d104617341bc884d0dfe1bec3e0863f03e606f439b823d08ea092c253850d1c620eea1e6c3450e1e127c41185cd06f21de41c7828b04960c6c3a396ac878b0854b4f42fba6060bea1dfc3730f490eee16482b881cb0394ba940e78116240a072c0e701be4402008c01101ca12ba145c70f1eee098a0aec1e3051605741a443b786ea084414792bb0c221624b6143af875e333c1b880310b26164477d43af9ae635646bb8d750fda35721aec591259d03c610880f0868b0174560832b8d763d72145c28b03ca113a164c2c90a724c243d68c5485934c243d68c5c848f0f2c3338522839b091c164911303990c9e2ef887901d108e66078cf918f24a9467b41c3a7b2148a0c1c6350306070cafc8d75098e361a116cc2d033b131c60f413b98022ffcb298c0e8243173c09d819d064d03d671885df127a24fc4cb888f250e03d419595f9047204bcbc7822c81eb048436d87a301ea201a1a0cc130182314a195cd1d18f258b47158e2d0bda372a193cd6f057a1472186c2031ebe4bfa129c1f704a608f2033c0670c564d9a17dc1bd04050bde2db836f2ff503c695380f1046d0b866478c791caa336a165c2e1017e0b2a170cd770186355a00ac023002a087c1fb403d800e00f42ea82e12e5d0bce9e9808f130a06ec994407b80f601c410342eb903e33c20efc60329c5032e065924f0e3a4952065c7190e424942042c1b92d164a8201ec007007a0214065854d2595032e003803d0b5a12f4a4880852c1a5b3c4cf9723031200942ea84a103be20244029711071e0cdcb6c82eb01965b9cbf382a085d71c3c1f8808f04123fbc3bc41df800e00f42d684bd010a01ce19097be807b001cbd98007007a062403986a10a9a0094170838f03be13441ae847505fa1cbc372845105a74d2c15bcc2d0f5a3182014ce31056e24dc49f9287005231544448c4880530dbc01441158e6a18643894077817e030c60f4073800e01cc18e8aad066e118a039c007007a06242ea82e12e22034424d82eb0a8e0454169808f00ee01cc75682fd0a450bae2ea8007007a0b8424d9711004a1a8c756802d0e6a186417e8713275e203a170c321000d0b4e2d58547094e126c3bc816b09d656ccb9640e198aa3124630863118bd037606e910101c244e215cd2132249037606e80d921f500f601e80071ede00940c482b8807b001cbd9803c8563448cbc080dd0b12466c95d97a2807b001c01285d505621d8c24f870f01a2496c01e919a857b160c3a38348807b22cc15e803d0b7203047048dcf099237f215ec0c3017e0af215cc2b905650b2e0608e0a8577164c2c88e02807b355c6aa8d451aa200f46a542b98ec60aec13882b8857b1ba46bb42bb8f5a164c2c882711e290ae66b884c71b050ace62d8c611826314c4928c508563062400342af86aa0d4c68c402d8da61814301861d0059031621e80c520490aae1e08204816f0ff4891922b0d5219a405b4017802e49da14fc5cd1d010a060dc83112d925c74af74253808a4ed211dc5670895033e06785de84733cbc79995751d2508be29c8cb4845b58b468642058b6a10f423c846a83c316540a985b52066029421e8163065636344a741dd99020c1466141c78dca38120e2c5cd05e5070e6ac8d5b0aca35120c1cd731b0a15946a940cf885a033c2ee41718b2a163c689412f9cda3cccbc78d38824339ac798978f1a6d043e2b884ad106e24e496e41098422188207ac6311d8a34da078c04f2759035e36a93568107330463c83d9181d001e003966480273ddca1a80128103208c108860080f31f044118079051e5ab431f40798c06181c302828f26e100c62dc91828027085411c40078baa065c0099007000d004e2ea8197000e01e41c2801302ae208c2e685ad094e162c17c81152e46175424f8763010214a43ab8095064600c4055822f02d6092c04c83e907ee228c47384eb0802469c3c6821f081e546411f91112796481c64e8c8918e64e4c0d540318eae0e140ab88230b9a16b4253858b05f204542029151021e00c445183f7231a0bdc10980d70a3a18bc8888fcd2e8e103c2744081800e01e4b9180130ec6175424f8157104617342d684a70b160be408a85df1282218c04180ab02d6092c04c83e901025b443c6874b012a0c8c3f8920b24121c64677408382ae208c2e685ad094e162c17c8115080a00c4b92809506464544902918d0a8a035cba3911080630e142e6817f013a05c409784412da2555cb5640138baa065c003838500f200c407a85ad0b9a208c0ab8963030608440418ff52e4a04841178013080a014c2924083819203c404140f58d9e54c4bf940f1870a03c2056c26d04f2316a018c5d5032e001c03c81830596173401880ad045e0f6a018c157070a0844a99882307ea16b42028109006203d4b31418380f2060c13c9723034f09b462d418380f25c8c64b8c93189a327464f82e1192905c635a88ca82131f043e288f907c200c4b5640798baa01e40cb40958306069a03cc0070b9a02541c2807902ae208c25385ab0b1604540b88109013a0fa422087c90c0a5ab49ec955709c6508a084c109070a3fd41fb822f0426) (q (ReplayFast.packedGroup 6 0x47d492685190a2a00547fa91cd24825e94331811d11fa03b48d942a992561012145c36f0819051e18f814683d7164480741e9892a07aa03ac5b303d1019e0338074815f11e4057427b8f6a1db2131c52b0c99094e2da839884970dcc9cb423986960aba111c00b044508c610890be83fb0dec31e41d386f6074a0fac04d1a0107c61a688ba83d716e419241e98b1e18a20e6c6af0e8100862958020839316640c181b10ae220d436881b30c7e596a0e1c4831965067e1a783fe830706c441b416f8d8235920aec3a9074e1d7209fd28711ad04c640e89550d8e15a4ab440f59926328440e8c3480f330bc629807918bd001e0038dc101e904861348c46822b30bca628bf4821f1dec41a40f5989a002c06740e198f61e5464f40dd988655d461940cf84d230d203ecc5d060e312a03cc5b510390116022974680eb3274036c27704e2362a033c27904da09cc6ca404b809625ba02dcdc1186a09a462640538392014c0278404809701142b040478422057201ec05d06560d0a014c1b92a8a00a41008075003202ac0424029808e0eccb6f40118f7619e2005c00700165c4418d97ad04220dd42ea90db057a00449c6829f0e2a08fc01e8387043a13d401481932e46012c7cd861101761b9499e88af00ce0f74352802d03a220941a4838d2eb601e403684750e4e4a9c1e394050496016c03e84e30b62148c71885290bb224f4970827b118a1c449bd83af08e2530c1e4865f23f901b6036813080f308449e981f7274e4ca2036c07d274e4ca40fb978080cf175424d97e507ae49048fa827b2716530a025d38d042207ac0ec93292a4e240ca0a81f28053001c005971106365eb410883750baa436c15e8011271a00f42e781890052031c0bf80f10daa1b340f98441104a0d242c580670b5e01b42938545124d00a6b8893bf1f3607c40f5816f2a4d00462ea849f000e002c1a29711002201e402580c7031200a4bbe81f72651012e1ba8211267a033c3d583490c5e0004564804b0db24ca43218f22819f5c4418d97ad06ea5d6c13183b680f3001c005837504220bcc014c00b000e175424f80112f5a22bcb88831b0ec6084410e802880cf0c6c10887452eb63d04994969503d6067c3084029868a0dd427a90bd069200a499e82b12eb6098a014c17303120452008c3452f5a08441ba971106360af49df8f9b0ce207c40f58779078a1c2441185cd0022092c7a04013904258342d6810e8023213403c884e801717540058193000e004418d982708c5004600385d50016064c1a280132be600f401480112e461a949668735005a034423a97ad00ce033c25385ab0a8a037404584212c7213a497e81c281bb0374b7c816b046208cc271820925821aca067ce310592033c070893d127e4a04943818280cf4b9420a820304660372008c00b01a217540058007002657cc3b1849f002100a600580d10baa002c00380292f5a004c1c3821d09361c5439a80e503fa07d49f897e5233648348fa81cd239900a6003800b002657cc0688b850baa1284008d25b2336093c159400b805200440038377071e0624009806703fa07dc39a839100e2023400a93ad0015019e00381890022001c2ea84f32f5a004caf9803d027e1a9439a970708ea048403380f5098e5264494413f8baa5f9424d828a82431dac03382f701eb020c95a823880cf31846288bf5103e317a014c00706ee173c0c3813f2e4a00441c78189068a004caf9803d0baa13cc03386a5259a1cd4b83847501ea07c420a8421085602343c28121179600a207ac4750d4a0ddc2e781872e4a062406e82330462080c15e92e503d21474294854501e9019e00385d506ee0e3c00997e509361cd40fe828a8023001c1bb838f0312004c2ea849f0ec6496c14580112f4a4c6c9d682528023173c0c38011233604fc02281fd03e207dc047925323ea478c1ee806685170394b9497a52759094e0fe81f103ee1d8c92d91cd22e6494c8fa91e32a72194412488ea822b5ca48e69123275a5014027805100be478c91581152a261b22087c2f111f102be2da95a88027001c05780d106ee5e9410f8189071e4eb4009807103ee002a009c0af2f4a001c0688189275a175427983772f5a22bca76838f0b9e056410f803d0026553c76497c32d5a1c4c332866f2c76149c2918131094e043c294847501e9004ebd6866d05a6004c3e082b70df61a6c07741bba3ea49048e6898124bd04c621c84351116080a08ad1b3239a03b409840af800e5eb408a86652866001c2ea81bb0e5202bc389821504a509be564900884a708dc0fd80e4815f0de437d869b015d06ee56483450e1e1c341bc828b042a0e3c1e682a904dd045600397ad022905be39380e4822b00f400385d502de5cbc0dd91c10516094c39386af0da60bec16981151d92064c00385d52e5e094c27983450b9e0ddc00a81872f8604fc00880450462023c1a482bd0a3a109485e90d91fd2411ca66908085f70de405741bb800e17540b784f32e5e0d1413782b71d92064c2e78377002a061cbe1813f061a00040dd84c4856f0de437d819305f602ba137c3450e1e127c2e68379109a1de47a0807882df0d1400385d503120eec145972302de0ada08ac26f0cde045215bc6e5056d05be41185cd06f25c2c42686ff0df607dc3e081f30e6e08f424d816f0116258c481428b8e1e) (ReplayFast.packedGroup 6 0x56bc23484ff065a22f20e1d4071a8e5b8c6b1419f8d46205201ac5b30b6a3c82003c035000e324c005814184e630da006c34f06ca16dc46787e5072623944cb928708a65fda003c007006a32ec0a08025001a33020a0c007006a32ec0a08cc1001630dc0cf80cd197e094c659419f806a002c61b81411982173465e800719762ffc164822e828300d40038cbb001b16dc0058c37092a588c5ff8189183a034c6594007806a070c003400993b60b1c006800918d10036952898925025db40068f5481eb22d449f400781ea5ecc00340f58016001c14f803501ea06240a085b700f1050601a8cc081eb002c003829f0e2a00d411f94d713b630746608cbd186e16e41b8827d197e5244b0686cb0da25eb463f80f50f2a32d42c7982881eb0be4029807080f330dcb118bfe80c71b9437e88450616358201ac48f00c609cc03185d5006a127c00580790b2203d42da81eb127e241c0a08189193a1b14b2b4141816a029c8b940f580c6175401a849f001601e464a80a7031202d48b940638baa00d424f800b00f23104031818904f230d2031c0b517e602948b94037992a23846504035800e0a7c01a8273006a00dc00585910baa30cc62387d706be555449f89490f2a223c4348c432d7e015c5f98c310d465b3c62283a30a52153424d819e806b002c03c8063006a328c64a830d0fae029cb1280f5127e2fec4838bc129f500d60038079001600dc0318173031200d42da81eb127a24fc4cb888f2e2253149698bf92aea0c846054063986a30e40c481e0806f01e400381c5006e09cc0a0800b070216446238c390fae206c2db9555087a24f44a4878d25c221a415584a311ba0ca478983012c0d00de03c97250176001c0e2800b09ea0bd46518c95061a30d43eb80a7087a24f449f8943132e4b84483887708d617fc4a780e907ca00dc031938885eb01e40a08007038a002c0b98189006a16d40f5893d127e265c44781e1298a06bc96941e18b6a07ac49f8907111e24f45f98c4710ae5c140f08c31188a254c61d40358b22333c17a80348557173c0c3852701760aaa186c5b50b6e3af20d7c3150fcd01e60d780791832002c1398c1080f306bc00385d5061e0a7c0058c1100f20c346154079984e029c2468078861f06bc61685b700163044247962317e2029c2c8830f185658342ee86bb127e241ca7d8c1e835f17540cb8391035e17541868591091e16e42ee893f250e002c158936304ee16e42ee893d2502002c619974f18710e46003829f035d0d3662194c518150d0e62094c518110ce66788d6519390c96b018bf8835f40ec00383752f62002c2dc85910baa06bc0c9960d0d760c94623848f014e177449f8907065711646674325800e123c1b885b90b2217749a58031127a1b9405d899704be075c32d83d0835f002c2dc81af19f2311c187c48f103906be00580070b7216440d7848f103a196c66641af86e216446228c43091e1f5cc14893d127e1e549438c3312763a7c1878c30829f1c04bab407186ea053c17b87010d1e080c12f825d00e24fe410b81af08090c360668192860b0dec9cb42f783b60d1a09dc70102750bceaee8404852b16b4b068dab0305025e73197868003084499483432d2a000404b42558b6e15fc41e40ed81da0952054c3590d8e2064a6280a9111a224c73b888711820a520e3c54d038d0b760a9889524750b4e61c840718210b3e3b8970321560c740d986a30f76203a165c269188908b61b7881b05b9001e003822d18a103362d680cc859316542c6876b019a349a117c495247625144478cbf127e02c411785de851712546e18b18845b002c0038269186d071e3df8130800f123c0034131862e1342057c47918a501e62c88130802b09ac6784007802a001c0058078800f001c057818900160a2c2da81eb127a4a049709361045a17349aa80c3038d0a2e2c887ad04d234f2057c00b002a001ca6b85cf015e030c61c812198023d8466640af857a04842da81eb26aa24f437280ae82430af41458120857b09a461c40afa5c202ba15bc9551871093e615895518210926127824923110ac6620895519e10abe36086c51889093665883a519b504ee3468734802b123c00a40359802531461c4015802a001c2c8800b027658340c486bb049a16dc2ee893d127e4a0448382af006a029ca7d8c52806b00d47aa8d3a855f16442db85dd127a265cac987ad183d093606885d50596466c24f872723423184126803104d2350a09dc00b002a16440ee85b70bba24fc44781150b2216dc2ee893f111e24f497089970016564c61c923b027507760908c60823b333c63093611859005608e8007019a16b42e68379109a4d5433680b126c6009400a848708f20ce476d8ed71a3639f40e483051c85005600380cd004a173405885d5023a157c2d6849b249a064c29e8014823b047400380cd0b5a535a08ec3dd002903b61678332802b001c06685ad0b9a0de442693550cda02c49b180250baa005423c848d2a7e300466581c903ba31aa00ac007019a16b42e693550dca02c40128591002a24cc2da85dd127a24fc970888f015e002c0764015800e4d8c98185cd06f221343c680cd0b5a4d5437280b1004a17542ef893d127e2504970888f10c60054005849f0e4e20d4b85874b06021fc466580af01db030c08a401582e617341bc884d09ea))))) (q (q (q (ReplayFast.packedGroup 6 0x62c0af86cf043a1a540ed8203011610549d3890304be03ac4b180f709760074344809d008618dc36488ab263a21fc4ac8103236e46d467e91ba813b11cc91c84fd238d006e10885a525ba1b3c41b864112a60d1c3b3854f003602342f881cd0af213ac0b582352f0607dc04a83e88037153c2d288370ece4b74367834712a6062c0ab86411042179c14784d70b16076c220801b013a0e6c12f8323012a4bf425d866f020e483c90c84f900390a3e96e86cf068e101427584ab12060f3c0458695086d012e10885a525ba511402580f9893a03e4244922b074a09e464b404b8b4a4b741089445009620da05bc21106f624ba025c1570c82208424e804b0bca25da025c0f909123c4402580b681f309e4648405d82de01741d9819102b2169498684bd133e14fc96e86cf106e19044108211070218bc1c082110b96056411280c702fe11042c580f9051e12c40e781e50a96148c33792be85132fec64b810118c90696337930104bd017602e816e811b10ec334843280bb06941d9819106fa172c2d292dd0d76017436788370c82208410892990c5e1e943c38403051223e406382db03ca110412e84cf09a6199433785e1093a023421b41a5834a0eca123c6eb07ed06960c885cb0b4a4b7435d805d0d9e20dc320882104220e0431782f111f2089406388af0882162c07c83db051e5b7c4a982ad034a5c4c12385e10a9214341f883cb0a8212241d291cd24be0b3464143cb89224832123c5ef093a091c1e5843687ef1ba4667407d80fa31321f8d22b0e3e1c8c91a866524610fa69009153089a48321e3c16f0ab60ece13880ad815a31321cbc459198d05be099816f072e0ecc1e38cbb186e1b0c72283c8878f05bc1d986df078e0e5a1f1cf61181d0f8605380a517e50f1e1e38c411ec2063c60443c78d82063c05a917d014e5e245f943b3872e0ecc1e383d7831a30721e4c18f17fd0f1e0c78cbb17fe0f1c66097952dca31421e3ccbb078e09c462843b387920e5c0c78c092e0a223494083b3031a309a1d9c3b319e65e54aeb8c5a87670f1c1d98c5a87ab06341e38c2c87930f241cb818f2f120f361388bf487930e5c1e483872f12251a1e4c39706ea08441e48e6313123bd4bca9711031e0c6c5fb43c9872e063c1e39789181d0f1e0c79711007a084422d862501021c14383874501de5a547a097c2872f0e5c67c8cf1197e0634615892519990e5e6788397078b09dc6224397997e12441cb827118bd0ede0c68c2a872f116c3728625104632fcb888211031a00f41718ccd18560e5c64643af9126242c22c8c94872f10f4ba785c3068b0304ad0416f875e0e5cb488397068a05ba0f8c755061207c21d9d36119910d161a2827919750d16411827904e631041d98c8906fe12e46778345184e069c0ac818b2532302463997912d7d0d161398c410b3a23b46398283068a4a5c05643b390460ecc61381a706be09cc620818b1812029434096b106061aec47f8c7287670d7c05696010de233221d4c18b18210e5e0b78c9b192632741cb8c9d19260ecc61a83a9031630641db827118990ede0ab882304220c146328ef513124b84118978301761b9464a85c308f50ece01b8c928753057c4a38c9d18f60da41d492812e9e32521d4c15509221b042ce8819120a262477a882b18ca32542e1843d2cd21164add889b014222f44a584b5192d05be0b783b28673034c666416f82de0ea40af83391936251c0698c94867309e40b7c3a91976327467383b7191205bc0c58c2682df33c464e827318820d3c2ce969b04da0ce462d86bb042208dc0dc816f2e9e33221dbc2731882062c613826d2f32316a1d4c3a91982303c679978919f10ea61db83a904f20e5c64943b7876e32ec64e8cf118120d947b08c412d7e09b44468c5b132e5e0c372928d19910ede1db8cbb077709e464943b787660edc1d48279072d0ede64e8cf1181232241b2826d04e602943408c5b18825ac418182110d76422463943b3994609e467943af99e20ea613c8ca0872f5e245fd439199f23a74646416f8b3a4a04471889b250e05bc02b8c72848b583436897230b5a16640ab882306fe0b241d482448437553c10d87d286934d4c9819594859316640c1860305910c4e18a97108533120c319410f8f860a640d9810e85931bfc3c042518172553c33685d110420ddc0ac93750722248c3c59435042a5ab441a82511add086e05c86fb26a6553c1c2815910461cf43a28fcb0692086cb358396848b1e0437f8245068e06cc3d294e1129a086a023c37d02b20844023409f82b20df418982832b8a3c3c15f96ad2d56027c0e782c88753166421886d125b90e661c2807f1fe90e5e6d38ff485bf001c16f4393872e02021c8c8230ee242acbcb86cf097d0cb67e585992a9e02e433681b086533f2cad28599036215bc37f9354861f08441bc88230e061e447a8884b11320bb4040430d8e0e162217cc88108090bd685f814f04320d1a109c41705b608c20f5c28306fa056431782132d5a07aa179c6bb05010b263a684da858f028422382f282730a0c18896c102724f32155c31903ae182c30990bf0c125e12117c4170c2608c2023c0470f4a1b4c0f981d12d49011e108837d02ae4a9c11b8ac90156011c1a4825b0192217a0f5c3130ee25aac78781cf0272547a0f0cd11038b206c21e86e72556) (q (ReplayFast.packedGroup 6 0x186380868b03b6053c1f582032f7a53e2021c7e3008609cc6238c43188a0d942ce80d517e65afc030868103e222346088301060e30c44cb8c332b5a075c094868681ab167403083a880871f8c06a8273188e310c1b2804317e606443408301060e0c2461980e71861010e3f18c470316304402180c11871010e7aa94f525021e5447180431865039e0eb812881ab16943f1868704e6311c62183650f262d4cad68c31133626744a9888f1236218c41b92dd18765afc3a587690b2e14bc94e8bf30fde06cc3f880fd0cf6076c0a783012d8a5972011c02307a501862e288ed02ca01846184093818a05f43db868680db1bfc06a404b803632e4049804b00da01c467580f126a633b40738cc703ce31c42ce893b1312264c4cb88672b025c146438047180d03c600d8093009601b40388ceb197216740f38c71007a08441ba8c25072633b404b80e7af6633a204ec29f061d01c610888212e46569436a92e31f965c442bb80f11e8206b41c6406d812632e40368ceb00e202746748189147902760f38c710b3a24ec4c988672e0a5bc2038ccb900da33ac62c8093003630940388ced2bae227c4329653198d01c60f38c7106aa316461280bf02aa167440c970b0602331c21e85c326c211f444d889f113a144494388bd10ca218c372846b2be60e7c66e878d09ee02746748cff2f3e01c204ec755054a1fcc35d95ce80e333fc6438c59184a0db40aa80252e163374b46830104825792036cc590126006c02597231f6e301c7e58cd30e9601b41bb838f0602079c6388e0d04fe5ed2036cc2500da31c4194883f17a633b4674809d190d01b67db8cd32e46301cbc7806d1119012ebbf80932e6632e40258c3f19d60dd403897b119d101c63aa94a11322242cb508cc6809730fc1a8801b01265ccc65c804b26a606246768c0707c2206c2cf94c51126242cbd68c8704fe0dac16e8cc704421162025d73301260dd4bd88c2502aa5ccc049801b104230fc1a8829106ea32e467490db0326029c2d6960d29221aec36886cb00a6039c6438369009609fc0388ced19a61e1c40d859705e2082c46f890f072d039ebd68092813b1e544698cc6812732e400d8c9b01ce02740798c872ebe1ee444c8ceb19da331c2e0977f012630941c0834f0b3a08441af830300ae23c43ad810b11c61d2c66986e5132e0984a0380c701923374340800f180d024e1a7859d043a27dcb4d8d652da61af4bbf8005869e08fc18180570836238c0e5928105a206ac7aa80930f3e083c00240f3813a039c00d80eb8556065a073c09d193633a400d8cb903ce31c4184819726a633b41b28d2b0d02238c603899701ce321c3ca96ed2ba1039e02396a8813b598464d404b853e012c66e406da5024d846634055842202dc1df81e503c6240c47c92a680970b641fd8c7112a6334a00dc13302de006c02a806d031e027465d8c0918b6050c679859f2bf61aec0c68c272bae029444d89070095027602a806d02861c3c02a806d0286063406882b300ee091c8d0406dab7e57ec32085a510420dd41089711007a18bc178818d044a4cf4be1405580da310465d95fb0d76029c0c78c090686167c02a406d80da09dc61b406d8286063413b8c471822249461c401b82de006c0368c9d011b09cc620406d811a01b4046827504da30ba046c279192630d436280a7011a2fec2cf83af2989023613c8c930316156c60c8ca3124a325203dc89312160caa030c1d51865010e69581d51861006e021801b034e327202ec03b1929010e108816f0ab6169401e801b19763274679881b008633bc29f95bf0ede31cc96e84bd0e96335435d869300ba30240c596d9184e17140308c89063202dc118807b054101860aa8cbb0b2e33249f0843d2d76226c4648907117a0f7c25b95ba80bb165c05296bf00ab224c485804b88b23322021c55b19e60d94108882100861a04604818b184e5e64644879529ea0304664404386120c1c63983051911006e00d83ba8083503c3ca8c7e804711bc0d2401b82de01741e3801b004615542d2930d25ba1b3c0308491133e015441b8641008601041d94043839a494c38e925a8083179c10885a5261a4b7436780610aaa0f7425e864f133e01540c5853f0fb2055c10e88212db2076c020843701160a8499e80b712c6097c0a4801d0976027440a81f70d1218dc36488a5263a1c444ac8685233e53048fc404183b60844b6c866f079e097c99e82a08047006c4cf805501f1006e1d9804b02ae169496e86cf106e208400d80551f7e254c1a38405092208cc04c84d30bce171c1ee821110421a540ed82011e8e0c8c0d682e3037602dca3a401b809608442d2801b008617942f7854902ae4b7436788370c821244915804102d608d4950931f0f0e008c498404182ae057c96e88370c8208744108405236608cc04c804123c61cfc2c5878709620a44075885d0539010e025801b0422055c2d292dd0d9e20dc410804302d608d4950928b004603cc05b84410b160c8c04a85e707d1010e2d2818b0422055c96e86cf106e010c2f885790b8e0234b1580130e120dec1918095241a1c7c90a408d880a08440ab86cf0c8220840d883050ed202340a481cd0b120cd407d80e68087169496e84050132055c41b86410bce1cfc3c382910b4a4b742028099106e055c2f3873f11f220842c5823307ba) (ReplayFast.packedGroup 6 0x594b6a8c7e802332f42e281652f3231fa002c033007a001402e8365042200442ce805b00fa17040418093060600b40c8838100c25ad484486e517ee210c76396be80c30d3c2ce86bb0d9a20c4121899317ee219cb5f402d86021a8c10887e3031600b49e79089037200a436680610ff5024e1a7978b02162394372928711ae5ad2041c365182e062c5fc80a52d7e5ac444686bb132e5754b5a407d8422307c640818b1802029434096b106061aec8448c6a80b708441559783217e307c37280bb2d1100461b295b5199a30ac23e843d0b82062c1558c0d191a167c05296bf111a224c4cb92e11216116422a86bb2d6a039c3728caf026e11a442283a50d0e0f043c6833f19b10016019805d00fa00441a7859d06ca016c23a8005087a03ca002c34f0b3a08744f18c812d365b4c6b2874b0d761af4837800518d5004602e85c52b6a333464680c12d7610f423e889f10ca381423586e507820fac657817d0d0e171c2a587430d465ad40f981db002101f6019805d0b8a05cc108837b00fa16749fd8e6303c626246b286bb03222b241cd93a7254d01f6ada8ccd01825aec44f88651c0a01ee372978280bb1f8cada8cf9199e167402e8c2d0316303c05296bf1126223c48588e508b20aac64786bb0fc60844844805718f101763f1847d087a56d467c859d103205541b185c301825aec44d889f117a21942518e0508d61b941e083eb1962202c1e1803981421a1c95385c70a960bf428e403380ba00cc03e83650422020c03d8c291916062c60580a50d025ac401c86bb211101ee1b2807b0316024c0b283070b821a04600409386ca32045fc85c12d7e1f7c30b407b80f6305a041c36504225b54bc190bf0dca02ecb448c1f18d6062c60081f1199501f61b2834f0b3a084410e979900fa281c6658c8b08fa030421e969b2b125b4c6b286ed0d7600148448c7480fb5e642e2821111da05946318c812d76422409f889a806701742ce87e319ee333c03e8c2d0316303cb5f888f112e23944ca8033254a323cb6a8c7880fb33dcb5d88ed11364a0463c928711c65b4c6b284850e961aec527405d8fc656d467c8cf5199a11f41b2843d00ba30ac0c58c0d0d020c1c1848c8d2daa31da02eccf906ca017406086e52b1101ee2ce836502ca0c1c47785bd25461a043a587550d0e040c5f8405d99f233d402e9799191901762e283630f2a0c1ca7a95d1017626744d1825f11a221a40e5822705ad01160228c9304da3142022c04b003600dcada8045189a328402e807b1832325403e8ca32ca6244c4479705128d01f662680c3031602e48038bfb0dca1a1c1ad85bb0cd501eeada8ca106da02fc64a843d08fa170cb34851111361b9437b888f19465c142e484b9109e2fec63d85a70126112481f405dab6a32846268c9f00ba306464a807b0bda328a03dc47d189a030c21e859d031602e45fd86e5014a5c141ad888d1126225c97088771216265423680e908aa01ec1f28c9080bb313403e805d194501f662680bf06da05540b995b51942167440c88230b923254068843d08fa170cb348511018a226c44f86e5111e22f44328f51109e5c14251846b066e2fec2d3858b00fa125c64883c310161a1c05085e90f8220e203ec6e5189a1ccc39a8249013207bc11a407b8b92039c2b586bb192e1d4c41940458096006c022803680db11f4666404580fa56d4351804506ca01b41368c5f1826314c2e0818b17ea0294b5f96b1111a1aec4cb95d50e5d01b6022807d0d4656d40b985c504da317c2ce805b08ea125c62980d1189e10f4b5d80c1113e467c2f78865233a0fb4235405b9d5a104c35d86e501f1011603e95b500da09b46308c5f1826062c022834f092e016a022c6a309720a6c98186d3037a08f4022820280b71674756841300b61aec36980d501ee0a6c04180a500f501b603e86a304da31842e4806d18a610f423e85c32d760304812889f0f5e21940f997931c09016e3518ead0c321aec369805a812710f423b8092820730542608c2080fb040c1b295b5025209b462f8c5d1826062c5fa80a503e21a04b588c4905e601f2094c3650b8a09b462f8c5d0b3a23b40b28c49189606e41418311057e1d2cb698989250259a46294103ab6a040c1368c5f18ba304c2ce834f03162fd405296bf2d62223c44b86bb11ca265424c893b18960a04624410788fa3002081d5b506c6040c1368c5f18ba01f4625859d069e23bc1c5868111da1d2c4728bf518924a1cad5882c820709b463085c906fe4d8c427868718a61b942df843d08fa0d14b5d40fb8dca144207ccfb51ac903de607829b17e10356351831f2b2a4704aa2405b8b3a12e418c81cf101e20543a585290a9615442aa883319ca336c126872480872fd401d8c00806f012c00d805b006e05046494037808630d401b8043186a029c2d280d517f6167ca62889312165ee464a40e7892e3eb206ac7e31946062cb068c190d761b2c2e28c95087a11f46f180c11136227c2fa890710ca116422b846b0b2e0f9464b8c91068e125c09d40438fc6010c0738273188e31141b2859d069e30e421e847d01e630440c583e117e6142c06a40f3acd2030444d9589250e1b9441886bb2d6903c61f18cf881cf010c13980e707c22fcc2cf96bf1126242c06a86bf1871039e29f818b2c1a06d4368805300c1035675683b92d69))) (q (ReplayFast.packedGroup 6 0x231c3a5809f1b8101b63eb8c5080b7069c02d826d1895016e453805b0692370202dc26d18c2016c49e8997280e088c6e0405b8b2610b4629404b809602e402d86ff0435018e02e867504bd018630687071231014e2d695e700a501762cc902f1d0215bc0914009887a002202dc48b0391012e2cc82c9029a1f1c0874045870624242b795ff109a1c14491404386123d22020c1a10346221a01ec077068100e63aa83550c7100ce3d08c8a80370d541ad8bf6801316ecb04400586322042000c01b0096001401995b5031a00243f1818f000232fc60e8cc12f2a2ffa000c18d0012063cb888001007a56d401c83d517e230ac60f8c172e0a22344cb95812f6630a201cd7b32b6a06343f18375031e5c4401c804100865e54052859f2b6a06343f18375031e5c4401c83710b8a0844666806d018250b44058353195e31dc24b813b2a6607cc137404398165d846004041991a5e545fc4001807a08441ba8001077e1c2c2c481ad0e02141a01cc211199e33e460785c301820d6c335942d0dca0da42c48001191d00260c695b50072314460e80411982575c45089a1001233fc63f8cb311a61e343d08cb70a960c840cf400999820db465f8cbd2b8256b463f800907910106b858321007231440c68c1d017e116c3728cb326c2227cbd68c7f031e2ffcada8cbf1136223c82e80a110ca1bec2e48cbd008232dc17d86d3256d01061fd8661196a15ac6524039831a56d40c7805b00720dc4020804306b61f74022405b831a016c02e92eb18261674b8280a5111a224c9708877121630b460f807708b610f423e84590dca11b407484550d760f940738c1a80bb56d41db405bab6a010402e95b500c20d6c40c815502e65c1444688672502230c08e805b26c24d3422d86fb017e0db464085f90dca05d417d80ed0da606f4198406186b605ccb82888d2502047422d93630dca17e42df934d0cfa314a02ecbf5181e3004083845b087a170c07d4041999a170c6068c5f2d0a226c44783d902c631dc07e86f28073304c2f68c1e80670014025801b031e01040308039006630dc5ff8cbf2b4e22349408cb31bc60f5a019c06100663dbc0c7806317e60174618837106a650b461c40638066063c01c80611ede0dd41c38073298a224c4858063031a30acb508c1e80c7531444b8995111a265c94083570b3e054c1f080b50b8a0dc47aa80bb285a333463586c72be20a940548cc30e96082c2a882610e020ee4031877923ca60b2039cc0d18025a8448292811bc6251a030c033031e1f8c6608c4701e2063c3f18c0f1ede267cadf8cff2e221d2c18082e080830014025801b0066063c3f18061186e32f46608bff00e632fcad3888d031a265c60e9603008101ce61b8033031e2ffc1ab80a302a61f8c660881b06ea57ecadf818d0d761b443658c1d06e232cc6f1889b1142223c45f93fd02c232d44a9876705ee31a40e8825d04160ccc149822a80c30014025801b0066063c3f1806118862fcc623859f00e63114b82888d112e265c4ca818d1276304461895c117a630ca039c18f17e6167c3f18c4707c257ec0c686bb182230e4afe8de280c30014025801b0066063c1f0838700c201cc03e8947031a3d84615407d8066063c1f0807306e201f41ab942d024101f61ba8c0d06b225544c4813d064901ce0c795fb031a1aec0398bf10b3e5314449890b08b2307a039d71106360dc4afd86bb2e2216940398357298a22344499281119a242c7aa80bb285a332c041807d18d5020eafd86cb0d7611d424b83bd08ae329c17b83a5198501f603e85c706ce17c46618549020a329a03eccc50dc20c54640407386e20554b8883012b7e1d2c40d818f17ee0d446008de31136228446495112c060ccc13f8bf880c30014025801b0066063c1f087e3181e0d5c8198893121603c40c787e3181e167cafd86bb06550116a168c52807357ecadf876103661a2c36586d10a7e0c8474781510cea104c2f78072806700cc61b826918a100ce019818f0072011402ec18d1821011601c8269031a304a01cc1730b8a00e4bd68269022a2234940805a807330bc61c847d05a500cebd68045031e00e41f08033006e4174446928100b64d8415e405b98a65d3c6254045831a30441348c128073050c0ee40378596317a019cbf304d22fd2016cc0b0f263012008ccf50f26338a002c04b003600dcada80450fc600146498ca1194620642ce803d002200b460c85cb03162fec64a8153014a5c1421e85c108fa223444988dd132e4b8448584a308b21aec1558c7b00661b94b5a403386d617042348137108a0f04343878d0a961472016c7e3000a328c1b885c502aa324c01e80112b6a32842ce8819192a10f423e80c12cd2226c44f88bd10ca128c702846b0dca0f041f58c91101605e401c40118fc6328cada8ca1193e004460c818b17f6325405297050b825ac444688970d76265c4ca8ac92aee4a9463d929918c90046ada8ca10fc6328c64f859d00220384a7a80c119290046108837b012e04d463240058fc656d40028cbf198200f4008802d183a062c5ff85a1196617041c0821105564e3463f8093060631a4a998112805b001400887e3198256d465f86a32f3232cc63f80c12d763a74a7a9281196e1e34471854b0f521212008c7e319820d94ada8cbf197a004460e818b17fe32cc0f885c118d2) (q (ReplayFast.packedGroup 6 0x473c0b1924d25ce008c3c7840923ee1ecc1ee9261245e01ac63f8c83074e235206cc5d509ea59c42ac919d0572037c06c924d22f201a416a841502c504e643085592ce2433c1828217027104761a68cbc819f0cf40678144812f46b43a891a480ff038427a82910146175407f807f0176031c0648763093e025c09d819902fe24f409c91cd132e4b840a387d107a2497c2819241040a520c3c794d11976077c065407f8522028c07084f502b205d40b7816b129601fc7fa8143010201a203fc1750522028c0b780e109ea0e042ea87d100fe04743b1849f24be4734281924080ff05ac07084f50522028c0ba816f0fa20a1c08b894b070201fc034821125de06e412d823703f20b0a0b5c291014605d40b5816fab8e04e20b5c0e109ea17542ac9671219e0a44051817502de03fc1c0815900fe0fd43d5817702764b5c0b5417782b20e043d590cf07ea0a520bac291014603fcb32416589ea17540b2416389ea17542ac967102c5051e1c08159028e02e20b7c38109ea3fd408e81870ade05642ea85592ce2473c921850324ce1f44a0482832c6a097c3d581e505ce078c0c1833b1ba10476973811d04bd05ae2d98295025209e408141659bba15740b1d1cf2486140c933416199ea33bc7b58cbc829b114467c8ccd074232820a3d54f04ae1c1c1f7405980b230320a1c33d05060e620a0c3b10496150a03fc33d00fd04d644796291c9a3112070c0e102430a4407f80a2823b096c95d92b90cde0512070c0070d0d005600a8c448147028c08e80110012038480185d5032604d467f812104c624f494089970c6a305ca038c2c827f14ac65a413d8ec6177208acc27022a3042070c0a317a6038209bc5db301a537ca2a8cbc82070ac465d40e18012004408e8103027a24f4070412182423082070c0e1026e04fc1c88593301a1fda09fcc290fd230aa09ed281132e18d40e18c2c81c313d44a980e08207040c05140e181a217542ac967101c104ee2288137301a06da09bc5b32b3e17742c98cf4826b0c749e18335071d04ce2c880988253327461a86451941048e63f8e9d198104866418e9d19b5047600482de82371d8c3d64115983e094c615410f821e3c6a01dcccd007633e2087c03b1e65042e37d80ef0d2e1cda008cc4902160044004810f1826400c630811518ae3a745e98c4a822b400c63082cf0227317c2c981118cb6314a087cc13000e314462b85b918b60c74a2a893d250257946258373050655948018c60821b30bc1298c52821700242ea81950012004462696cf18be164c60985f718a500460048010820f15fcc094011982605542dc82df18a200442c885db127a4a0497080d1007a314c7f3817715660812081c31b2e1503e62c9858f1c21038601e919c8147002481d401189ea038462e40098022002462481890baa54045fa8c2f2c4a314a004c01100123132008c1030022002405180f9044617446328bf70b2a16cc9aa86e518d610b449e92e11fe231a2082c82302b2599c10a859a8207002400880f918622fdc07dd62518d503e60c48c648153125405440a38022028a079c93f04c5033e0e093a880b32fcc1458c0880230164008406784d2310a02cc1890baa13ca025c34319750046008800901e6012c02c800b070a056405c954f1eee19b410a83ee80b3019c025c823009617540cc80f9192a16cc067810d08a2216c9818ca1193e324cc0680c3088a24f44a18c9725c221dc4a58ff102f202842308c91010e016207cc5d50096001c0bd40f78a66327a079c0110baa066407988db260606e418f8201017250cc0a340f380ce4dd4981829b0d2e0c7caae40998a660262016c2b7196500460088009005903560bf8110805b05cc969802d0b6e06240038bff180a164424785a318165b8c06a857e805b00b45fd8ca32d9e16dc4a98e19192e32542c79593090615fa016c02d1946131c64a402d8b464b44016800b031209a45f9402d8312302c606802d01aa146a078d40718f500ae61a8b19193900460048011098e09a42ea8c472a02328a008c009000e1654659805b199e3314247836f00560044b11982918721e4c41f8cca802303dc00385f9002214cc078881f197a168c64940118e2a0dbc00385952b625a1c37786f50f3203cc65085a3002103ce2db85950bb624fc44796272e0a03ca07bc36f0b6e001c2ca861f1976337c07b848f2c4660a462087a10f2632240f58cee81ef0bac65d40f38b6e16542ed893f250e56c440d815306b601bc4178ddf023500ae3b1802b199103c62998ca10b4633d2076c5f90b665f64b1340e78a661e4c12a40e18a66315a06ac53318090316a628c3c80971d24025405b8b661412004c26d189209b402d80c51b72088c62e853300161754070832d12a603542ac959f093e31446ff893d214e4294629800918a9038662e8db90446605ca48877d18a237fc630848f0f26555206ac4950906381a062c26d00b631746dc82230b6614cc0628823302e317c1a78873129221a424c810d18950316630853306ca1e4c15d92828153120c72b40a398d6131c63c409f8b26165468240998f264a0a04bc5d512a6024e2ac96712499020e2ca85911a4501f63d0982880b7016c38a8387076501de3bb81170e9d016e02d806d114e0e1c039c5d52e2d01b61368c5e80b7016c9ba826d18923184036893f250e) (ReplayFast.packedGroup 6 0x325404b8ccc828b2524434893f047231345fa8c61012e317a0a1cc57189a31845a98c5c8277325c5fd8169186902be003805b015e04ea0a0c53318150256191809500465dba057c0af18a104ee0038c5f18ba130c62b41398146002460a413786c20d4c49f8d291291010e2dc8363008501560ab8054820f195c0834135800e32da091c92d000104861468000816f056c05b410982b2042208cc4510001028e14880a2822f171413e401382ae004a083c33d05d903fe0bf814a81e316cc14c40ef891e5884b8240ed8dca0a5a072c5b90a66041a070c5b90c8a1eb413e401f8b6e007a06cc4831acd03566cd94bf1b65033e5c88262803f0d9400f40b3891e02ca065c27f2e725792062d281132e2484bb640b586160ed2059c8510bb902ae3b585b31a4a130c691409b96a6023c6854097ab6e3c4a048d78f111e24fc29c823b09a9023ea03927b00ad022ea378d02810b14cc042408982ba115a031c70300c66062042c369025602442b1961880ef120c060803080e73284035c2731889018663f8bf9298a30ca00cc371003101660038123196d01461278c1c809b16cc00381368097001c65b80c5180900a62d9879a80330da464740038522028c00185d501fe065a001c00300320a4405180291ede175403b81988033000c18f82910146000c0148777023201440018291014600647b78029070205642ea8199278601ac19e9532806b16542c88bfe805f16dc01a4019809a001c3b184510bf216cc2ee893f250e0064025802c80331d8c02680070bf216cc001818902520c7c014894b2ee2001c2fc85b308a2000c3bb829101460e049e197eb1a5e00640a19635152e00ba028c0d505b501364a98028809711442ee893f120e223c03c804b07c20abca7d4033816a01e41f09172805f00bc62340298522028c1c08159005200cc10890890d9a090a019c00700060a4405180291ede1a1c2d982ab26a624b403984510bba24f44cb80e100d100be660881d19f100a63b18003063e001c14880a30702056402d802f00660844b8881b9254208dc9e99533130a1a9c10081db11f211442ee893f250e01343a780290ffd013635d874b03f24dfc05c814d19e100ce017800700b617543b18003063e0a44051838100664f4c026805900a203fc03080c700320662030c38104b642fc7fa81ed08ca0b12028c003063e00bc3b1800700b600cc02680590522028c1c093d30baa0144063801902420662028c0030522028c1c0802f00664f4c18f8763000e016c0268059011e1a9c13090bf29aa203a026c0030522028c3a587750ee21d9422885dd127a24fc4cb928700a2013417480b880a30c7c85f81d703fa184c3fc8048806700bc003805b0baa127c3b18003063e0a44051833d042e086403080592d160b040e081fb0dba0144019966f01fe0cec0cc4051813601440658c411992589460440338522028c10c8003063e1d8c003805b00c25a2c0e086dd005e07b40fd833d0582085c1c085d504be1c240e9866d08ca204c0c385290aae15bc2ef808b303624fc19d803280c30a44051821900061d2c3ba87710eca06a422881450bba24f449f8997250e0184026c0070bf2114403f80ed300e0624067402f8baa127c3b18003063e001c14880a3070205640178089042206e4042874f01de1ffc055804d01920f9a044c291014605641c08003000e1d8c2ea849f005e0c7c05980ef2fd6022404b86a7161203fc343805f12d6447204bc0890522028c001831f016603bc10382590171022614880a302b20e0400180070ec6175424f802f063e02cc07780f1290602243538557024203943434089800e175410480d92a6e1e3404b8435011103be14880a302b20e0400180070ec6175424f802f04c2096c85f81d90be603bc7fa8da70282150c1d5819881df0a4405180072c9a175424f8763063e535406c86a7268e07bc2ab82c523c614ec3bc919507e607d206cc209102654dc7ff40b38522028c0ac83810006001c3b185d5093e00bc18f80d901660144b97966481670a440518003063e05641c080070ec600bc06c80b2805f0c7c07887750ee21d942fc80ef104e00bc10486a7100a0392078c1db0d26081a039c29101463dbc03940ed800e1a1c2d984510bba24fc943980704e63282074d24d239a13ec92040b38422085c059877881cb017c926402f8eca00ba070c27300fd036619e8f0e819f03b4606409789260e22044ccab194e32a40108cb080ff30cca038c4680d303c4651405f8a5614c46544059837e558a028c0c701920c7c00c4033826a0162017d30b056900b60168ccc80474edc0198cf68007038414880a302ea000c0ac84f50baa04e2001c07f02ea0a44051828526a61c5407085b309ea17543e8802312a6252c08b828708a20284034892d0bba24f449f8943132e241c43b83d101b202ec3ea93f901d201440278003179613bc01780cf0d1e1202017c4f503fe0824b2686a502c9000e4a587d5009e014401793f900d2028408b84b302be0a442ae83dd0d4a025c101800304b221f443f872f10de23cc35d808908b2017c1d691c681b34d4c3e88287022e16ac1c081870af215f40a7806b019e13c4276855d083a109407240cf870205643bf82ad056901ae0a780cf04b6098437e81510efe0b92011c4f50fa208fc2ea85592ce2499c06c817f125a)))) (q (q (ReplayFast.packedGroup 6 0x3352005c00b002d005613c808c801700ccba68015006e0d54009800b044616cc33f8c9f006605849a9826d026d00de00a803718be084467a801319420d2c13c8cf1163a02ec0219353185500de00a8013194233d41b0981111d2243411180492b3d00a60aa85b3018201dc078843d040a0cbc28088bc802b00a401980371886005462e8ccb04a64d4c67740158026005201bc0290b26005c33f8755003a00dc4789363007b09cc6194037805257e44c9890d0026194c64a4033802640ea014c01300e5005e0099664802b099c64f4013802a00cc00580130052005c7b7803c8053011401e40178026062400a80170066002c2fc85b3005202a404f85dd006e24fa01ec15901020844b4988232a9e1174b88403798ee4acc5fb4013802a00cc1088379000600dc00994d6806f00a400b8c7718e6305463580c103d21b0463440338052005c0018c3104ee31ca00bc0290baa00f42e880172e9a02c43b1849f000e016c01b8251006500de2ea8092802f5e8401e818900ba088c2d9801500521dac3b1804d002e24fc447803719ea0d547b592b3015500de33f80370185017601e802903121dac083805d00c6332cb128c4280c74a943aa8993157624346209277187101766229625199900f600a837929ae00f402e82110027004c154405d807a535ca48960d0c82033400e801504f6055c148802906f217543b1849f0dba353c6d587ab303203f417794832f7a03a43ea82f8807b5e8401e82230b6600a402e83550cfe058202ec015028a0c4c646403d802a5ecc014803d00ba125403185b90229018e2c985fd0bba03d4621405d80520f1401eccf1184e33bc2c985b92bf2264c486813c806f0f6465f40178ed6088c026893f002e223c95983d91e29005e69a867f1a65005600a8009006d005600a80372e9a005c01483cd181100de014801b8baa4f8424f80d1007a466a00bc291002a00a41bc801729b24dd4128808a802f0054a6c85d1016200a400b80070446216200bc29102be047c1a985950baa13d4b388559009a46d449f8101111e40cc65a4015802a002c00b8009052217440148379003600dc9ba842726be17440824037801209c409b401b802a002c2fc8017001200a4678867f2f4233ba00bc0150052002c2fc85b3002e051c0084017802a002c2fc85b3014600a400d801710a63054012c4c91839005e2c98016803700a41388cf0802f046c6134015802a062401480170036316c5fa8945185d006e00a8009002e09c4001801b005231046048153041a20640148abb2c521d544468cef2ae6052a00bc029078a33c200ac037004a000c014811500ce0054042820d0b260d640318cff00ba31ac00b8c72810b31041ca8c3880cf316c0868c5e80c7331400b8cde80bb005440c836d0196042c644403780ba00a42ea819300ce017401b801c80bb000c0a740378ec604dc0a687ad0b260052014c3792f6200dc001818906f20214b918053019a5244014902f0e065c4402e806309ca199c12e9285040500a600180370312021406682450292583435d8029003a048ca48972300a6034401e91870272466c8c283dd0e4e1cacb85839f2342467c272862b02b6462c0969366810b00dc0018189010a0274005801d029e04dc02481190f5a0536614867f185502160a68151006e0a7c00e8003031231d460a80852f5a318a0a8c037029a5c44180829f003a40bc3c6818902a219fc61497152f5a322a0a8c037029a0a7c00e8189028a5eb4646414d806e000c0c4814d029f004463b8c1518d6164c32a414d806e06240a68067a6c6019c6098c5f18a6312c2c9884680cf0b2c0a795f900cd053e4c489932502243431a8653183d053600e8137009204643d6814e827317542ae8ddd23390126241886d0cfe332a01bc0370092535a01bc5d5006e001c01a812300b6535c0b985d12a9e02e49a9813901621e342ac9671249a175c39389412e1620d443183010e961fc40a68ce0806f535c9a98009006e041e3b58c0d1816212460040c3981a19fc6054037a6a6002405c86e50186088c01b806718b900de2ca8009006e1d54afc8abb13261fac61c40c38b2a13d42d98137018633d40778cbc818716cc1a9867f199a030c3358cbe81fb041c13240db800e325464997db014e1644a7d80db085d01d623a874b000e00742d6835110421754464807501fa1014bfa84b109b901d603a82a304fe320a045c0b92a9e17440ac88232cce1adc6b7821f0115042e625826b1865032e0aa80ca80270c340094049a6a64dd4981829b0d2e17449af80b90df6553c336832103365cd41038049021615b40a8415b9866322c63f8c810a661644053850908b1054640a88170c9208a20a7c269182102d62fc8ca1189a325464985930b661a5c30286030c0e09a47f88c3510ca07cc4a1842f0a625f6c0de80b519210536605878919ad042e0858732827713d42ea839d02e216cc6498bfb1946319464b82890276054c40d84a5111a224444788dd123a24fc22185d8828b30ac0428cf48257051461a4039823231a46608cbf007232f200cc1730292006401187d123aa04ac64780991915052e9ba8c88828f314462d84c918bd051661e8c4716a6310a09bcc5718be19fc62e40af989a02bc02b93751895025e49e893f1292265c4348145012e328c607813719f1025e11c95931802) (q (ReplayFast.packedGroup 6 0x501c64684c918fd0096001827918e500662c980e100cd005e19c8c2a80270044014800902324f8400984d90dca5e0c00a40138022046401485b727c2177449f9287002e040c009802b1941004e00b8011023200a42db93e10bba24fc9438013023216dc9f085dd127e4a1c069802c802f4f8400881190052000c004801718ca4b3c01f4017801208440088119005216dc9f085dd127a0dec00b8e630312309c0128c2a802f017464e401383120142008c0110052000c0048007003a004c00b801900421ee4b0a8121007a023c3d08c69091e5552010cc75011e322a00cc0290022001c00e801700260e1c00485d501d60d940048cbd0b22123c139934b00f6310a00bc36500062d4c00b80988027001c00e80110052000c9f0801300321644634808f18fd00661b298290f420602009c011002a015c00883872075004600980290b6e000c0ab80090016001c00e801100e25c44a48960d03120c0400c9615062e139c3b0812108ea177449e893f132e501c03f807518c50066003800b2f5a00c402c859100310046009800900221ee4b069615186a1aec06d40118052324c2478591000e0074019800318ca004c00480f7193e039c07286e518325e0c0298c35014e0084008800906f6001c2d6882102ae002c17a81d704ba02ec063817f030a0cf410c83270882162c17f80870952038c3e640218f26008464a403f83123052009c029000600249f0801318ca31cc63485910312305496782771861004e004803f00265ecc64e4013807e001c00e8029002601540c48033801601a40198c9280ab001c00e802900aa5ecc004405598323a7463d4013a7c20154003801d005216dc0c48c93192a164400987d680ab00fc67f903a807f001c00e93e10052017c02a8cef193a00fc033c189184d017e003801d27c200a4001800b012a06240188e9d007e322a018cc1d185200c4bea8c1680ab015402b8189000e002c13b812a80af002405b821280ab001c00e93e10052015402b82771821015e00483712c06017a02ac00906f6001c00e80290422015c60c8c1d185201542c882a701cd015e0048371007e017c1ae8cbc8053002c0148c2d10e2002c6608591000e00bc24785dd129221a40148c2d000631e40048057191e09e4679804704e6311a014c00b000e007466085910b72123c2ee893d25025794647893f25c205cc2ea81970b22002c67f8cf70052333a031c3650012019c03d934a80674d243eb4013927a24fc4cb92e10389004664b8b5319ad00260198009000e315a004c0090066002c0088c608013004c0c4801309ea00cc004800b010201cc0418bf518a6050c2ca842d00c6035c04b407380e6020600984f50066002400585d5010231846298c4d0286120c1a5827918b6585462f85930ca6021626c893f0dca4a1c351883107461aec2a9849b0e610206019808301023152041c033015902060098009006631340678c5f2e463702039c033002600245fa804118a9018e6178273189900ce01980130012018c2638c0110ae32ca037cc0d2f1e336201bc03719dd01b675588571a25019668a88571d5d018e00981890066131c1368c9480bf324c0998c9e8093002c41480070bf216cc2c98f0301de34b2019c033002600ec004404180925e3a01dc03b0016001c6078cc1005e02ca01dc00b0b2a16446934033802609b40af817300164b4a00dc00b181d004e009801b182500c62998c288037004c0ce80330027535c00d8031022600c4009403986aa206c2dc8155127a24fc4cb80c500824a1c421884100de20bc3ce87990d561d6437c403180c6002c81d803119fe215402c40318146006c42a800b0071006ea6b801b2c2a00c401d805f00c7001c00e405f86e231740998c508077004c018c855026a006c03186351142268442a96152dc632f200dd4d70062019400d80f90221006e00d803100ca055431a84c711364a1c051803b00be088c00e806d0b2609b478087ad1266124c75a80d51dae394c11681c71d19017e05f94f50f1a18d445089a109ea501c036859304da3c0464b85292ce2017c0988c8280db002c087403b8c6a226c94384c7007652fc635403b801600ea032c00b18c2002c1b68635250224f40328f330ca63c72032c00b0b1e01dc66740318062018c008885500da04d2008c01118a2215c5fa4031800e16e40aa801b003a0484031881b06e202640368c5118aa26e462e848f0fae14ac25281b52c1a4d2cc14803107f224fca77864f0d761ab43cc8065017a049c483891b058e0222036c12110aa04fc78040638016330442a8c608067002c616401398c2002e019801300164d4c00440138006002c63982790026002c63240178b2231a2005c0170026002c0198073200e1a1c031974d26a601b42c985b3010101ce039801500c501ce019974d00c6088c2d9807326a601b42c98081a6a6004c09185dd129221a413680ae80e700cc005974d00c601cc11185930b664f842ee894910d2015c136814704f208bc644407380665d34031827919e1019e24780d880c7002c019900700661744009806700c63a0464e4063801600ccba6801300c6004c64e806780261a1c2d980332e9a0172031c0b905361b9405a405d99261324650405b800e1a1c2d980831a2e02cc7584049911e03ca022cd0707b239c2021cbf3012230ea01bcc090122) (ReplayFast.packedGroup 5 0x2b6400f95b10f1a0c0437280150026018497187b90142059c04d40138602004a00ac011280e0604009c8110011003e00680051a3a16dc2ed893d132e24fc4478011280e00240078013008a01c40304013800a347400685b70bb624fc4478011001e24f44cb800b00265eb409d401380120dec0028211016e01c497187b91f56016c02780ed12a1004600282230095003e0028d1d001a16dc2ed893d132e501c0078bf910ae31fa007c00d001e33fc0028d1d001a16dc2ed893f111e00dc008811d04ee010a008c005000e003468e85b70bb624f44cb80110012042407f81ae80230014a6b400f800a34742db85db127e24f4970899700ca01b40b6804103c2343a006c03b000b00a40088003000a31dc2c9800d18ca00240038c69003a123c13984d92aaa30c437287a12f06318a006c0110006001463b85930052062460a837100ee31aa002c029001e00542c9800d0696001400980030baa001c00e808f019e00846418c7f091e02143eb4015801e00a40028011191a023c00b400f8012001400a8483001e00a464a837500325ec466540198fda320200ac00f0b26004401485b70bba005400bc0070bf1005649e8997001e164c00280130e2a00a4004823f0016501c0348189182e0dc403b8038801f0044650886d002200140c48c2b00120dd46468029001e31141a88e672f6233d2007c02906d6004411187a1023260a2002c0130052002400a800f002e164c00680050906332c00c82ab183d00661c38124800b0d940049829269609cc3c686e5000a310a00bc01100d5003e00a8029002e003c67f81890032120c60f800f19fe00a400a8017031200642418ccb005257e44c4928101be3d5200cc5930b6e177449f92872bf2310c5038024801f216c00a8c35139a004400c85f9002e0d542c980130e2a00a42db8009047e177408b893f18324a1cb9295f9105e52fc06480c7193e1d2c0078c968033005c33f8019091e324c67f8cbc8033005c33f8593002a00a400c8cff1886281c0c4802581c230a200cc015002e19fc01480130e2a002411f89cd186a327c08b82ab1831005e0088029001232840c4960318550056004837b0026004401485b70422011c08c81230bba24f449f8e63250e018c61595f9183233fc61440138052004c00b80250302023c1118014802f005c3b1801119e200ac62089ff005216dc00c8128802f00ac00980290b6e125400b85930c8a30cc47b86e71871005e01480110b6e00ac0948189002d00ae00980110052000c111802d092a00ac63b8c630b260dac03e402d8446004c0148c9d19123a74033402b8446004401484950b6e04642ee893d132e))) (q (ReplayFast.packedGroup 4 0x5c0068007002617e200bc005020d004e29988571979004600a80092f660054004800f000a002c00f801300e2001c6f5802f0246588c0084013802e165400680190b6e088c0094019801613d4299802329be322c24a982a802f0014008c1410021004e00393e12c4630f2008c0071809003e007801d002616dc00b85950bb624f449f8997111e00640148011001658a403f40198b6e16542ed893d132e3234b1394070446311200bc0130b6e003c00d85930bb624fc4478011001e0074009801b0b2616dc2ed893d132e001400c4013801e005c009401d801e00140108595003a16dc2ed893f111e059c012802907c2589c61b402590ae32fa00ec00f0042005e0128029003a005a014c00904461d7c9ad4025801633e2010c01519fe00842c980130b6e176c49f9287127600146054021801e006e0028c0c801f003c00685b7003e00544cf801b0b2a176c49e89972c4e215c06e8223280e31fa00dc387000a00d400d401faf5a005200ec00b0b66589c623401b800a00245fc8bfb2c5a5ecc6054019a80e2fe200ac0052cc9004e002801a801f00140038d1d001e17e42d985db127e223c00980070bf2001403780cf1806215c65a4013800a002c09780cf0091003e0028d1d001200342db85db127a24fc4cb888f0022501c007834b06ca) (q (ReplayFast.packedGroup 3 0x360038c77001616dc0028007001e00344cf800b000a088c2ca8007009a31a463a893f014a223c0138098801b002c2db8007000a003463680070a56088c007cc730c3630c2006c0050b2a002c2db85db127a4b844cb893f000e31cc24a861b1862088c63481c518d50016003800517ed002e0058c79000f00342db80130022003c2948005000e17e42988017004a215c65280190d42006c09180788037002400d8c9319fe4accb758c7e8037048c1d1401990ae009408c85b7000a00249f080790ebe177200bc0070bf216dc0028c0d17fe2ff424787d7099224f460489970d42501c1d18bf919fe2fea009c011001e) (ReplayFast.packedGroup 1 0x400180050012001c07d8c308013001c002800b0012207c6344009800e0054006800900e231da006c00b000a003440f800718d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39612 : (runProg 6 (evenMask 217) (s39612,get4 s39612 0) p39612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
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
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h94 h102 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3087,(R (R Z6232 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z4106 u12 12) u76 76),(R (R Z7696 u64 64) u128 128),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1836,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2505 49),(R Z5554 u102 102),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3418,(R (R Z6568 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u29 Z1266 29),Z4326,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2038,(R (R (R Z4994 u12 12) u76 76) u103 103),Z2038,Z2038⟩,⟨(R Z2650 u20 20),Z5669,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z478,Z3651,(R (R Z6747 u64 64) u128 128),Z478⟩,⟨Z1413,Z4476,Z1413,Z1413⟩,⟨Z2204,Z5111,Z2204,Z2204⟩,⟨Z2820,(R Z5800 u102 102),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z756 80),Z3861,(R (R Z7036 u64 64) u128 128),(R u80 Z756 80)⟩,⟨(R u93 Z1593 93),(R Z4620 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z5302,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z6052,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 (R u93 Z3141 93) 109),Z6382,(R u65 Z27 65)⟩,⟨(R u24 Z1099 24),Z4132,(R (R Z7740 u64 64) u128 128),(R u24 Z1099 24)⟩,⟨Z1857,(R (R Z4930 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u113 Z2521 113),Z5582,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z247,Z3465,(R (R Z6599 u64 64) u128 128),Z247⟩,⟨Z1329,Z4372,Z1329,Z1329⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5010 u12 12) u76 76),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2671,Z5701,Z2671,Z2671⟩⟩,⟨⟨(R Z509 u76 76),Z3715,Z6858,(R Z509 u76 76)⟩,⟨(R u84 Z1457 84),Z4512,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2238,(R Z5160 u102 102),Z2238,Z2238⟩,⟨(R u24 Z2853 24),(R Z5827 u103 103),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3885,(R (R Z7169 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4651,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2339 45),Z5442,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3018,Z6088,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3234 u64 64),Z6436,(R u1 Z44 1)⟩,⟨(R u24 Z1149 24),Z4184,(R (R Z7775 u64 64) u128 128),(R u24 Z1149 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z4962 u12 12) u76 76),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2553 113),Z5607,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3531,Z6636,(R u8 Z309 8)⟩,⟨(R Z1356 u94 94),Z4408,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2152,(R (R (R Z5028 u12 12) u76 76) u102 102),Z2152,Z2152⟩,⟨Z2748,Z5736,Z2748,Z2748⟩⟩,⟨⟨Z557,Z3760,Z6954,Z557⟩,⟨(R u93 Z1495 93),Z4547,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2266 u12 12),Z5217,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u113 Z2928 113),Z5863,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4070 u12 12) u76 76),Z7318,(R u84 Z924 84)⟩,⟨Z1765,Z4684,Z1765,Z1765⟩,⟨(R u45 Z2396 45),Z5499,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3037,Z6128,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3331,Z6538,(R u1 Z91 1)⟩,⟨(R Z1198 u88 88),(R Z4224 u103 103),(R (R Z7822 u64 64) u128 128),(R Z1198 u88 88)⟩,⟨Z1987,(R (R Z4978 u12 12) u76 76),Z1987,Z1987⟩,⟨(R u49 Z2590 49),Z5642,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3613,(R (R Z6686 u64 64) u128 128),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1391,Z4443,Z1391,Z1391⟩,⟨Z2178,(R (R Z5044 u12 12) u76 76),Z2178,Z2178⟩,⟨(R Z2785 u102 102),Z5772,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R Z692 u16 16),Z3813,Z7001,(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z4592 u102 102) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),Z5253,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2973,Z6004,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4088 u12 12) u76 76) u102 102),(R (R Z7538 u64 64) u128 128),(R u84 Z972 84)⟩,⟨Z1820,Z4723,Z1820,Z1820⟩,⟨(R (R Z2461 u16 16) u64 64),Z5529,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3060,Z6160,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3094,Z6260,(R u1 Z11 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4110 u12 12) u76 76),Z7707,(R (R u84 Z1041 84) u88 88)⟩,⟨Z1845,(R (R Z4917 u12 12) u76 76),Z1845,Z1845⟩,⟨(R u113 Z2509 113),(R Z5564 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3428,Z6574,(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),(R Z4334 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R (R Z4998 u12 12) u76 76),Z2042,Z2042⟩,⟨(R Z2654 u20 20),(R Z5674 u102 102),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z484,Z3674,(R (R Z6763 u64 64) u128 128),Z484⟩,⟨Z1426,(R Z4484 u103 103),Z1426,Z1426⟩,⟨Z2212,Z5133,Z2212,Z2212⟩,⟨(R Z2834 u103 103),(R Z5804 u102 102),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z806 80),Z3873,Z7099,(R u80 Z806 80)⟩,⟨(R u24 Z1617 24),(R Z4627 u103 103),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u109 Z2326 109),Z5418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,Z6064,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3158,(R (R Z6400 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1114,Z4148,Z7744,Z1114⟩,⟨Z1861,(R (R Z4934 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2525 49),Z5588,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,Z3491,Z6604,Z267⟩,⟨Z1335,Z4384,Z1335,Z1335⟩,⟨(R u109 Z2115 109),(R (R Z5014 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2675,(R (R Z5717 u102 102) u103 103),Z2675,Z2675⟩⟩,⟨⟨Z530,Z3722,(R (R Z6882 u64 64) u128 128),Z530⟩,⟨(R u29 Z1471 29),(R Z4523 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2242,(R Z5167 u103 103),Z2242,Z2242⟩,⟨Z2872,(R Z5837 u103 103),Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4051 u12 12) u76 76),Z7248,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z4660,Z1730,Z1730⟩,⟨(R u109 Z2361 109),Z5454,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3023,Z6096,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3258 u128 128),Z6496,(R u65 Z64 65)⟩,⟨(R u24 Z1155 24),Z4196,Z7798,(R u24 Z1155 24)⟩,⟨Z1934,(R (R Z4966 u12 12) u76 76),Z1934,Z1934⟩,⟨(R u113 Z2557 113),Z5613,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3564,(R (R Z6649 u64 64) u128 128),Z343⟩,⟨Z1368,Z4416,Z1368,Z1368⟩,⟨Z2158,(R (R (R Z5032 u12 12) u76 76) u103 103),Z2158,Z2158⟩,⟨Z2757,Z5746,Z2757,Z2757⟩⟩,⟨⟨(R Z561 u76 76),Z3764,Z6963,(R Z561 u76 76)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z4559 u103 103),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2273,Z5225,Z2273,Z2273⟩,⟨Z2942,Z5954,Z2942,Z2942⟩⟩,⟨⟨Z934,(R (R Z4075 u12 12) u76 76),(R (R Z7369 u64 64) u128 128),Z934⟩,⟨Z1789,Z4691,Z1789,Z1789⟩,⟨(R u109 Z2411 109),Z5507,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3044,Z6134,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z6544,(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4234,(R (R Z7841 u64 64) u128 128),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1998,(R (R (R Z4982 u12 12) u76 76) u102 102),Z1998,Z1998⟩,⟨(R u113 Z2604 113),Z5647,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3618,(R (R Z6700 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨Z1396,Z4448,Z1396,Z1396⟩,⟨Z2183,(R (R Z5048 u12 12) u76 76),Z2183,Z2183⟩,⟨Z2796,Z5783,Z2796,Z2796⟩⟩,⟨⟨Z696,Z3823,(R (R Z7008 u64 64) u128 128),Z696⟩,⟨(R u29 Z1565 29),(R Z4602 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2303 45),(R Z5279 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6014,Z2979,Z2979⟩⟩,⟨⟨Z988,(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R Z7587 u64 64) u128 128),Z988⟩,⟨Z1824,Z4728,Z1824,Z1824⟩,⟨Z2472,Z5535,Z2472,Z2472⟩,⟨Z3067,(R (R Z6168 u64 64) u128 128),Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3101 u128 128),Z6276,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R Z4115 u12 12) u76 76),(R (R Z7722 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1849,(R (R Z4922 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z5570,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3454,Z6582,(R u1 Z195 1)⟩,⟨Z1307,Z4354,Z1307,Z1307⟩,⟨(R u8 Z2046 8),(R (R Z5002 u12 12) u76 76),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2662,(R Z5684 u103 103),Z2662,Z2662⟩⟩,⟨⟨Z495,Z3680,Z6831,Z495⟩,⟨(R u84 Z1441 84),Z4494,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2220,(R Z5140 u103 103),Z2220,Z2220⟩,⟨(R Z2838 u103 103),(R Z5808 u102 102),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3877,Z7129,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1659,(R Z4636 u103 103),Z1659,Z1659⟩,⟨(R u45 Z2331 45),Z5425,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3003,Z6072,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3182 u64 64),Z6416,(R u1 Z36 1)⟩,⟨Z1131,(R Z4159 u103 103),(R (R Z7758 u64 64) u128 128),Z1131⟩,⟨Z1865,(R (R Z4953 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u49 Z2529 49),Z5593,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3498,Z6616,(R (R Z295 u72 72) u102 102)⟩,⟨Z1342,(R Z4392 u103 103),Z1342,Z1342⟩,⟨Z2133,(R (R Z5020 u12 12) u76 76),Z2133,Z2133⟩,⟨(R u113 Z2713 113),(R Z5722 u102 102),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3735,Z6892,(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),Z4531,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2247,Z5186,Z2247,Z2247⟩,⟨(R Z2889 u88 88),Z5851,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4056 u12 12) u76 76),Z7267,(R Z905 u20 20)⟩,⟨Z1736,Z4666,Z1736,Z1736⟩,⟨Z2382,Z5471,Z2382,Z2382⟩,⟨Z3028,Z6102,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3263,Z6512,(R u65 Z68 65)⟩,⟨Z1161,Z4206,Z7804,Z1161⟩,⟨Z1943,(R (R (R Z4970 u12 12) u76 76) u102 102),Z1943,Z1943⟩,⟨(R u49 Z2576 49),(R Z5623 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3575,Z6654,(R (R Z350 u72 72) u103 103)⟩,⟨Z1376,Z4423,Z1376,Z1376⟩,⟨Z2166,(R (R Z5036 u12 12) u76 76),Z2166,Z2166⟩,⟨Z2771,Z5752,Z2771,Z2771⟩⟩,⟨⟨Z618,Z3771,Z6984,Z618⟩,⟨(R u29 Z1505 29),Z4578,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2280,Z5231,Z2280,Z2280⟩,⟨Z2953,Z5974,Z2953,Z2953⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4079 u12 12) u76 76),Z7395,(R Z959 u20 20)⟩,⟨Z1811,Z4703,Z1811,Z1811⟩,⟨(R u109 Z2424 109),Z5516,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3048,Z6142,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,Z6552,(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4247,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2002,(R (R Z4986 u12 12) u76 76),Z2002,Z2002⟩,⟨(R u113 Z2614 113),(R Z5654 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3633,(R (R Z6710 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1404,Z4460,Z1404,Z1404⟩,⟨Z2187,(R (R Z5052 u12 12) u76 76),Z2187,Z2187⟩,⟨Z2803,(R (R Z5789 u102 102) u103 103),Z2803,Z2803⟩⟩,⟨⟨(R Z722 u94 94),Z3849,Z7012,(R Z722 u94 94)⟩,⟨(R u29 Z1569 29),(R Z4608 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2314 109),(R Z5288 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,(R (R Z6028 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4098 u12 12) u76 76),Z7607,(R u84 Z1023 84)⟩,⟨Z1828,(R (R Z4904 u12 12) u76 76),Z1828,Z1828⟩,⟨(R Z2482 u128 128),Z5541,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3075 u64 64),Z6184,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 (R u29 Z3115 29) 45),(R (R Z6292 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R (R Z4120 u12 12) u76 76),(R (R Z7732 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1853,(R (R Z4926 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2517 113),Z5578,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,Z6592,(R u65 Z227 65)⟩,⟨Z1322,Z4367,Z1322,Z1322⟩,⟨(R (R Z2077 u102 102) u103 103),(R (R Z5006 u12 12) u76 76),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2666,Z5696,Z2666,Z2666⟩⟩,⟨⟨Z505,Z3707,Z6848,Z505⟩,⟨(R u84 Z1448 84),Z4504,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2225,Z5146,Z2225,Z2225⟩,⟨(R u24 Z2844 24),(R Z5820 u103 103),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3881,Z7148,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4644 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2335 45),(R Z5434 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3011,Z6080,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3208 u94 94) u128 128),Z6428,(R u1 Z40 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4176,(R (R Z7768 u64 64) u128 128),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1869,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z5600 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3506,(R (R Z6626 u64 64) u128 128),(R (R Z299 u72 72) u102 102)⟩,⟨Z1349,Z4403,Z1349,Z1349⟩,⟨Z2146,(R (R (R Z5024 u12 12) u76 76) u102 102),Z2146,Z2146⟩,⟨Z2731,(R Z5729 u103 103),Z2731,Z2731⟩⟩,⟨⟨Z550,Z3741,(R (R Z6900 u64 64) u128 128),Z550⟩,⟨(R u93 Z1491 93),Z4536,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2254,Z5192,Z2254,Z2254⟩,⟨Z2893,Z5855,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4065 u12 12) u76 76),(R (R Z7291 u64 64) u128 128),(R u84 Z920 84)⟩,⟨(R Z1760 u102 102),Z4675,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u45 Z2386 45),Z5494,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3032,Z6114,Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z87,Z3323,Z6528,Z87⟩,⟨Z1193,Z4215,Z7813,Z1193⟩,⟨Z1948,(R (R Z4974 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u49 Z2586 49),(R Z5629 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3589,(R (R Z6672 u64 64) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1383,Z4432,Z1383,Z1383⟩,⟨Z2174,(R (R Z5040 u12 12) u76 76),Z2174,Z2174⟩,⟨(R Z2781 u102 102),(R Z5764 u103 103),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3794,Z6994,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z4586,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2291 u76 76),(R Z5239 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2964,Z5994,Z2964,Z2964⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4084 u12 12) u76 76),(R (R Z7521 u64 64) u128 128),(R u84 Z968 84)⟩,⟨Z1815,Z4715,Z1815,Z1815⟩,⟨(R Z2457 u16 16),Z5522,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3052,Z6150,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,Z6564,(R u65 Z125 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4314,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2032,(R (R Z4990 u12 12) u76 76),Z2032,Z2032⟩,⟨Z2626,Z5661,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z452 65),Z3642,Z6724,(R u65 Z452 65)⟩,⟨Z1409,Z4468,Z1409,Z1409⟩,⟨Z2197,(R (R Z5056 u12 12) u76 76),Z2197,Z2197⟩,⟨Z2810,(R (R Z5793 u102 102) u103 103),Z2810,Z2810⟩⟩,⟨⟨(R Z747 u16 16),Z3855,(R (R Z7021 u64 64) u128 128),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),(R Z4615 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2318 109),Z5298,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2989,Z6038,Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4102 u12 12) u76 76),(R (R Z7622 u64 64) u128 128),(R u84 Z1030 84)⟩,⟨Z1832,(R (R Z4909 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2496 49),Z5549,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3080,Z6200,Z3080,Z3080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3088,Z6244,(R u1 Z5 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4107 u12 12) u76 76),(R (R Z7704 u64 64) u128 128),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1837,(R (R Z4914 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R Z5557 u102 102),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3422,Z6570,(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z4328,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2039 8),(R (R Z4995 u12 12) u76 76),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2651 u20 20),Z5670,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z480 u12 12),Z3654,Z6754,(R Z480 u12 12)⟩,⟨Z1414,(R Z4478 u102 102),Z1414,Z1414⟩,⟨Z2209,Z5122,Z2209,Z2209⟩,⟨Z2822,(R Z5801 u102 102),Z2822,Z2822⟩⟩,⟨⟨(R u80 Z758 80),Z3863,Z7066,(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),(R Z4623 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2323 109),Z5309,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6058,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3147 93) 109),Z6384,(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),Z4136,Z7741,(R u24 Z1107 24)⟩,⟨Z1858,(R (R Z4931 u12 12) u76 76),Z1858,Z1858⟩,⟨Z2522,Z5583,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z261 8),Z3467,(R (R Z6600 u64 64) u128 128),(R u8 Z261 8)⟩,⟨Z1330,Z4378,Z1330,Z1330⟩,⟨Z2083,(R (R Z5011 u12 12) u76 76),Z2083,Z2083⟩,⟨(R u84 Z2672 84),Z5702,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3716,(R (R Z6862 u64 64) u128 128),(R Z511 u76 76)⟩,⟨(R Z1462 u76 76),Z4516,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2239,(R Z5162 u102 102),Z2239,Z2239⟩,⟨(R u24 Z2859 24),(R Z5828 u103 103),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3886,(R (R Z7171 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z4655,Z1712,Z1712⟩,⟨(R u109 Z2356 109),Z5444,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3020,Z6090,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3235 u64 64),Z6440,(R u1 Z45 1)⟩,⟨(R u24 Z1152 24),Z4187,(R (R Z7781 u64 64) u128 128),(R u24 Z1152 24)⟩,⟨Z1925,(R (R Z4963 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u113 Z2554 113),(R Z5609 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3536,Z6640,(R u8 Z310 8)⟩,⟨(R Z1358 u94 94),Z4412,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2153,(R (R (R Z5029 u12 12) u76 76) u103 103),Z2153,Z2153⟩,⟨Z2749,Z5737,Z2749,Z2749⟩⟩,⟨⟨Z558,Z3761,(R (R Z6958 u64 64) u128 128),Z558⟩,⟨(R u93 Z1496 93),Z4548,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,Z5221,Z2269,Z2269⟩,⟨(R u113 Z2933 113),Z5869,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4071 u12 12) u76 76),Z7344,(R u84 Z925 84)⟩,⟨Z1770,Z4686,Z1770,Z1770⟩,⟨(R u45 Z2397 45),Z5500,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3038,Z6130,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3333,Z6540,(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z4228,(R (R Z7829 u64 64) u128 128),(R Z1199 u88 88)⟩,⟨Z1989,(R (R Z4979 u12 12) u76 76),Z1989,Z1989⟩,⟨(R u49 Z2591 49),Z5644,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3614,(R (R Z6688 u64 64) u128 128),(R u8 Z366 8)⟩,⟨Z1393,Z4444,Z1393,Z1393⟩,⟨Z2179,(R (R Z5045 u12 12) u76 76),Z2179,Z2179⟩,⟨(R Z2786 u102 102),Z5776,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z693 u16 16),Z3816,Z7002,(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),(R Z4595 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2298 45),Z5255,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2975,Z6006,Z2975,Z2975⟩⟩,⟨⟨Z979,(R (R (R Z4089 u12 12) u76 76) u103 103),(R (R Z7545 u64 64) u128 128),Z979⟩,⟨Z1821,Z4724,Z1821,Z1821⟩,⟨Z2466,Z5531,Z2466,Z2466⟩,⟨Z3061,Z6164,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3098,Z6264,(R u1 Z12 1)⟩,⟨Z1042,(R (R Z4111 u12 12) u76 76),Z7708,Z1042⟩,⟨Z1846,(R (R Z4918 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2510 113),(R Z5565 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3430,Z6576,(R u84 Z177 84)⟩,⟨(R u93 Z1293 93),(R Z4336 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),(R (R Z4999 u12 12) u76 76),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2659,(R Z5675 u102 102),Z2659,Z2659⟩⟩,⟨⟨(R Z485 u12 12),Z3675,(R (R Z6778 u64 64) u128 128),(R Z485 u12 12)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4487,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2217,Z5135,Z2217,Z2217⟩,⟨Z2835,(R Z5805 u102 102),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z807 80),Z3874,(R (R Z7106 u64 64) u128 128),(R u80 Z807 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4628 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2328 109),Z5420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,Z6066,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3179 u64 64),Z6408,(R u65 Z32 65)⟩,⟨Z1120,Z4152,(R (R Z7747 u64 64) u128 128),Z1120⟩,⟨Z1862,(R (R Z4935 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R Z5589 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3493,Z6606,Z281⟩,⟨Z1336,(R Z4386 u102 102),Z1336,Z1336⟩,⟨(R u109 Z2116 109),(R (R Z5015 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2682 49),(R Z5718 u102 102),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z531,Z3724,Z6885,Z531⟩,⟨(R u29 Z1472 29),(R Z4524 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2243,Z5173,Z2243,Z2243⟩,⟨Z2878,Z5842,Z2878,Z2878⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4052 u12 12) u76 76),Z7249,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z4662,Z1733,Z1733⟩,⟨(R u109 Z2362 109),(R Z5464 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3024,(R (R Z6098 u64 64) u128 128),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3259 u128 128),Z6500,(R u65 Z65 65)⟩,⟨(R u24 Z1156 24),Z4199,Z7799,(R u24 Z1156 24)⟩,⟨Z1936,(R (R Z4967 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2558 113),Z5614,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3566,(R (R Z6650 u64 64) u128 128),(R Z347 u72 72)⟩,⟨Z1369,Z4418,Z1369,Z1369⟩,⟨Z2159,(R (R (R Z5033 u12 12) u76 76) u103 103),Z2159,Z2159⟩,⟨Z2762,Z5747,Z2762,Z2762⟩⟩,⟨⟨(R Z562 u76 76),Z3765,Z6964,(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R Z4560 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2274,(R Z5226 u102 102),Z2274,Z2274⟩,⟨Z2946,Z5958,Z2946,Z2946⟩⟩,⟨⟨Z936,(R (R Z4076 u12 12) u76 76),Z7372,Z936⟩,⟨Z1799,Z4696,Z1799,Z1799⟩,⟨(R u109 Z2412 109),Z5509,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3045,Z6136,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3341,Z6546,(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),Z4240,(R (R Z7842 u64 64) u128 128),(R u24 Z1205 24)⟩,⟨Z1999,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1999,Z1999⟩,⟨(R u113 Z2605 113),Z5651,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3619,Z6704,Z406⟩,⟨Z1400,Z4450,Z1400,Z1400⟩,⟨Z2184,(R (R Z5049 u12 12) u76 76),Z2184,Z2184⟩,⟨Z2797,Z5785,Z2797,Z2797⟩⟩,⟨⟨(R u80 Z708 80),Z3830,Z7009,(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),(R Z4603 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2306 45),(R Z5285 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,(R (R Z6025 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4094 u12 12) u76 76),Z7588,(R u84 Z1017 84)⟩,⟨Z1825,Z4730,Z1825,Z1825⟩,⟨(R u80 Z2474 80),Z5537,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3068,Z6172,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3102,Z6280,(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R (R Z4116 u12 12) u76 76),(R (R Z7726 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1850,(R (R Z4923 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z5572,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3455,Z6584,(R u1 Z206 1)⟩,⟨Z1315,Z4356,Z1315,Z1315⟩,⟨(R u8 Z2048 8),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u84 Z2663 84),Z5691,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z502,Z3682,(R (R Z6838 u64 64) u128 128),Z502⟩,⟨Z1443,Z4496,Z1443,Z1443⟩,⟨Z2222,Z5141,Z2222,Z2222⟩,⟨(R Z2839 u103 103),(R Z5811 u102 102),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3878,(R (R Z7136 u64 64) u128 128),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4639 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2332 45),Z5426,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3005,Z6074,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3183,Z6418,(R u1 Z37 1)⟩,⟨Z1140,(R Z4160 u103 103),(R (R Z7762 u64 64) u128 128),Z1140⟩,⟨Z1866,(R (R Z4954 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z5595,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3500,Z6620,(R (R Z296 u72 72) u102 102)⟩,⟨Z1343,Z4396,Z1343,Z1343⟩,⟨Z2136,(R (R (R (R Z5021 u12 12) u76 76) u102 102) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2714 113),(R Z5724 u102 102),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z535 u12 12),Z3737,Z6893,(R Z535 u12 12)⟩,⟨(R u29 Z1483 29),Z4532,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2248,Z5187,Z2248,Z2248⟩,⟨(R (R Z2890 u88 88) u128 128),Z5852,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4062 u12 12) u76 76),(R (R Z7271 u64 64) u128 128),(R Z906 u20 20)⟩,⟨Z1737,Z4667,Z1737,Z1737⟩,⟨(R u45 Z2383 45),(R Z5481 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3029,Z6104,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,Z6516,(R u65 Z69 65)⟩,⟨Z1167,Z4208,(R (R Z7807 u64 64) u128 128),Z1167⟩,⟨Z1945,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1945,Z1945⟩,⟨(R u49 Z2577 49),(R Z5625 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3581,Z6656,(R (R Z351 u72 72) u103 103)⟩,⟨Z1380,Z4424,Z1380,Z1380⟩,⟨Z2170,(R (R Z5037 u12 12) u76 76),Z2170,Z2170⟩,⟨Z2773,(R Z5757 u102 102),Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3773,(R (R Z6991 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z4580,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2282,Z5232,Z2282,Z2282⟩,⟨Z2958,Z5978,Z2958,Z2958⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4080 u12 12) u76 76),(R (R Z7396 u64 64) u128 128),(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),Z4704,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2433 u103 103),Z5518,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3049,Z6144,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z6554,(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4248,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2003,(R (R Z4987 u12 12) u76 76),Z2003,Z2003⟩,⟨(R u113 Z2615 113),(R Z5655 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3637,(R (R Z6712 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1406,Z4462,Z1406,Z1406⟩,⟨Z2188,(R (R Z5053 u12 12) u76 76),Z2188,Z2188⟩,⟨Z2804,(R (R Z5790 u102 102) u103 103),Z2804,Z2804⟩⟩,⟨⟨Z724,Z3850,(R (R Z7015 u64 64) u128 128),Z724⟩,⟨(R u93 Z1580 93),(R Z4610 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),(R Z5289 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z6030,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4099 u12 12) u76 76),Z7608,(R u84 Z1024 84)⟩,⟨Z1829,(R (R Z4906 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u49 Z2490 49),(R Z5543 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3076,Z6192,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 (R u29 Z3121 29) 45),Z6360,(R u65 Z24 65)⟩,⟨Z1091,Z4123,Z7733,Z1091⟩,⟨Z1854,(R (R Z4927 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2518 113),Z5579,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3462,Z6596,(R u65 Z232 65)⟩,⟨Z1323,Z4368,Z1323,Z1323⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R Z5007 u12 12) u76 76),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u84 Z2667 84),Z5697,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3708,(R (R Z6855 u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R u84 Z1450 84),Z4506,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,(R Z5149 u103 103),Z2235,Z2235⟩,⟨Z2846,(R Z5821 u103 103),Z2846,Z2846⟩⟩,⟨⟨Z830,Z3882,(R (R Z7151 u64 64) u128 128),Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4647 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2336 45),(R Z5435 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3012,Z6082,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3209 u94 94),Z6430,(R u1 Z41 1)⟩,⟨(R Z1146 u94 94),Z4178,Z7770,(R Z1146 u94 94)⟩,⟨Z1870,(R (R Z4959 u12 12) u76 76),Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z5601,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3517,(R (R Z6627 u64 64) u128 128),Z300⟩,⟨Z1353,Z4404,Z1353,Z1353⟩,⟨Z2147,(R (R (R Z5025 u12 12) u76 76) u102 102),Z2147,Z2147⟩,⟨Z2734,(R Z5730 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z551,Z3756,Z6907,Z551⟩,⟨(R u93 Z1492 93),Z4538,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2256,Z5208,Z2256,Z2256⟩,⟨(R u49 Z2895 49),Z5857,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4066 u12 12) u76 76),(R (R Z7292 u64 64) u128 128),(R u84 Z921 84)⟩,⟨(R Z1761 u102 102),Z4679,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u45 Z2393 45),Z5495,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3033,Z6118,Z3033,Z3033⟩⟩⟩,⟨⟨⟨Z88,Z3325,(R (R Z6532 u64 64) u128 128),Z88⟩,⟨(R Z1195 u88 88),Z4216,(R (R Z7814 u64 64) u128 128),(R Z1195 u88 88)⟩,⟨Z1950,(R (R Z4975 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u49 Z2587 49),(R Z5630 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3591,Z6674,(R u8 Z357 8)⟩,⟨Z1386,(R Z4434 u102 102),Z1386,Z1386⟩,⟨Z2175,(R (R Z5041 u12 12) u76 76),Z2175,Z2175⟩,⟨Z2782,(R Z5765 u103 103),Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3797,Z6995,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1510 29),Z4587,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2292 u76 76),Z5246,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2965,Z5996,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4085 u12 12) u76 76) u102 102),(R (R Z7530 u64 64) u128 128),(R u84 Z969 84)⟩,⟨(R Z1817 u103 103),Z4716,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5526,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3054,Z6152,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3412,(R (R Z6565 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4316,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2033,(R (R Z4991 u12 12) u76 76),Z2033,Z2033⟩,⟨Z2628,Z5662,Z2628,Z2628⟩⟩,⟨⟨Z455,Z3644,(R (R Z6730 u64 64) u128 128),Z455⟩,⟨Z1410,Z4470,Z1410,Z1410⟩,⟨Z2198,Z5092,Z2198,Z2198⟩,⟨Z2815,(R (R Z5794 u102 102) u103 103),Z2815,Z2815⟩⟩,⟨⟨(R Z748 u16 16),Z3856,(R (R Z7026 u64 64) u128 128),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R Z4616 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z5299,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2990,Z6040,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4103 u12 12) u76 76),(R (R Z7631 u64 64) u128 128),(R u84 Z1031 84)⟩,⟨Z1833,(R (R Z4910 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2497 49),Z5550,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3081,Z6210,Z3081,Z3081⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3092,Z6252,(R u1 Z7 1)⟩,⟨(R u84 Z1039 84),(R (R Z4108 u12 12) u76 76),Z7705,(R u84 Z1039 84)⟩,⟨Z1838,(R (R Z4915 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2507 113),(R Z5561 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z139,Z3424,Z6572,Z139⟩,⟨(R u93 Z1286 93),Z4329,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2040 8),(R (R Z4996 u12 12) u76 76),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R Z2652 u20 20),Z5671,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z482 u12 12),Z3671,Z6755,(R Z482 u12 12)⟩,⟨Z1417,(R Z4480 u102 102),Z1417,Z1417⟩,⟨Z2210,Z5125,Z2210,Z2210⟩,⟨Z2828,(R Z5802 u102 102),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z759 80),Z3866,(R (R Z7067 u64 64) u128 128),(R u80 Z759 80)⟩,⟨(R u93 Z1595 93),(R Z4624 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2324 109),Z5311,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,Z6060,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3150 93) 109),Z6386,(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),Z4143,Z7742,(R u24 Z1108 24)⟩,⟨Z1859,(R (R Z4932 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z5584,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3488,Z6601,(R u8 Z262 8)⟩,⟨Z1332,Z4379,Z1332,Z1332⟩,⟨(R u45 Z2084 45),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u84 Z2673 84),Z5706,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z512,Z3718,(R (R Z6868 u64 64) u128 128),Z512⟩,⟨(R u29 Z1468 29),(R Z4519 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,(R Z5163 u102 102),Z2240,Z2240⟩,⟨Z2867,(R Z5834 u103 103),Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z3899 u12 12) u76 76),(R (R Z7214 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z4656,Z1723,Z1723⟩,⟨(R u109 Z2358 109),Z5448,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3021,Z6092,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3237,Z6444,(R u65 Z62 65)⟩,⟨(R u24 Z1153 24),Z4188,(R (R Z7793 u64 64) u128 128),(R u24 Z1153 24)⟩,⟨Z1930,(R (R Z4964 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2555 113),Z5610,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z320,Z3545,Z6644,Z320⟩,⟨(R Z1359 u94 94),Z4414,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2156,(R (R (R Z5030 u12 12) u76 76) u103 103),Z2156,Z2156⟩,⟨Z2750,Z5743,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u76 76),Z3762,Z6961,(R Z559 u76 76)⟩,⟨(R u93 Z1497 93),Z4552,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2270,Z5222,Z2270,Z2270⟩,⟨(R u113 Z2934 113),Z5883,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,(R (R Z4072 u12 12) u76 76),(R (R Z7352 u64 64) u128 128),Z926⟩,⟨Z1786,Z4687,Z1786,Z1786⟩,⟨(R u45 Z2398 45),Z5502,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3042,Z6132,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3335,Z6541,(R u1 Z99 1)⟩,⟨Z1200,Z4231,(R (R Z7831 u64 64) u128 128),Z1200⟩,⟨Z1994,(R (R Z4980 u12 12) u76 76),Z1994,Z1994⟩,⟨(R u113 Z2602 113),Z5645,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3615,Z6692,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1394,Z4446,Z1394,Z1394⟩,⟨Z2180,(R (R Z5046 u12 12) u76 76),Z2180,Z2180⟩,⟨Z2787,Z5777,Z2787,Z2787⟩⟩,⟨⟨(R Z694 u16 16),Z3820,Z7003,(R Z694 u16 16)⟩,⟨(R u29 Z1557 29),(R Z4596 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2299 45),Z5263,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,Z6008,Z2976,Z2976⟩⟩,⟨⟨Z980,(R (R (R Z4090 u12 12) u76 76) u103 103),Z7550,Z980⟩,⟨Z1822,Z4726,Z1822,Z1822⟩,⟨(R u80 Z2468 80),Z5532,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3062,(R (R Z6166 u64 64) u128 128),Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3099 u128 128),Z6268,(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),(R (R Z4112 u12 12) u76 76),(R (R Z7711 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1847,(R (R Z4919 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2511 113),Z5567,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3451,Z6578,(R u84 Z183 84)⟩,⟨(R u93 Z1299 93),(R Z4338 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,(R (R Z5000 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2660,(R Z5680 u103 103),Z2660,Z2660⟩⟩,⟨⟨Z491,Z3677,(R (R Z6805 u64 64) u128 128),Z491⟩,⟨(R (R Z1439 u12 12) u20 20),Z4490,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2218,Z5136,Z2218,Z2218⟩,⟨(R Z2836 u103 103),(R Z5806 u102 102),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z813 80),Z3875,Z7120,(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),(R Z4632 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2329,(R Z5422 u102 102),Z2329,Z2329⟩,⟨Z2999,Z6068,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3180 u64 64),Z6412,(R u65 Z34 65)⟩,⟨Z1127,(R Z4155 u102 102),Z7749,Z1127⟩,⟨Z1863,(R (R Z4936 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R Z5590 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z290,Z3495,Z6612,Z290⟩,⟨Z1337,(R Z4388 u102 102),Z1337,Z1337⟩,⟨(R u109 Z2121 109),(R (R Z5018 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2693 49),(R Z5720 u102 102),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z532,Z3729,Z6887,Z532⟩,⟨(R u29 Z1475 29),Z4527,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2244,Z5177,Z2244,Z2244⟩,⟨(R Z2887 u128 128),Z5847,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z883,(R (R Z4054 u12 12) u76 76),(R (R Z7256 u64 64) u128 128),Z883⟩,⟨Z1734,Z4663,Z1734,Z1734⟩,⟨(R u109 Z2365 109),(R Z5465 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3025,(R (R Z6099 u64 64) u128 128),Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3260 u128 128),Z6504,(R u65 Z66 65)⟩,⟨(R u24 Z1157 24),Z4200,(R (R Z7802 u64 64) u128 128),(R u24 Z1157 24)⟩,⟨Z1937,(R (R Z4968 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2574,Z5615,Z2574,Z2574⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3572,(R (R Z6651 u64 64) u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1370,Z4420,Z1370,Z1370⟩,⟨Z2164,(R (R (R Z5034 u12 12) u76 76) u103 103),Z2164,Z2164⟩,⟨Z2764,Z5750,Z2764,Z2764⟩⟩,⟨⟨(R Z563 u76 76),Z3767,Z6966,(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),Z4564,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2276,Z5229,Z2276,Z2276⟩,⟨Z2947,Z5962,Z2947,Z2947⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4077 u12 12) u76 76),(R (R Z7376 u64 64) u128 128),(R Z957 u20 20)⟩,⟨Z1800,Z4698,Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z5510,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3046,Z6138,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,Z6548,(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4243,(R (R Z7848 u64 64) u128 128),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2000,(R (R Z4984 u12 12) u76 76),Z2000,Z2000⟩,⟨(R u113 Z2612 113),Z5652,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3620,(R (R Z6706 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1401,Z4452,Z1401,Z1401⟩,⟨Z2185,(R (R Z5050 u12 12) u76 76),Z2185,Z2185⟩,⟨Z2801,Z5787,Z2801,Z2801⟩⟩,⟨⟨(R u80 Z710 80),Z3843,Z7010,(R u80 Z710 80)⟩,⟨(R u29 Z1567 29),(R Z4604 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2312 45),(R Z5286 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,(R (R Z6026 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4095 u12 12) u76 76),(R (R Z7596 u64 64) u128 128),(R u84 Z1018 84)⟩,⟨Z1826,Z4731,Z1826,Z1826⟩,⟨(R u80 Z2476 80),Z5539,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3072,Z6180,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3103 u128 128),Z6284,(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R Z4118 u12 12) u76 76),(R (R Z7729 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z4924 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z5573,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,Z6586,(R u65 Z221 65)⟩,⟨Z1316,Z4360,Z1316,Z1316⟩,⟨(R u8 Z2050 8),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u84 Z2664 84),Z5694,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z503,Z3684,Z6840,Z503⟩,⟨(R u84 Z1444 84),Z4498,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2223,Z5144,Z2223,Z2223⟩,⟨Z2840,(R Z5812 u102 102),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3879,Z7145,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4640 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2333 45),Z5427,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3006,Z6076,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3206 u94 94) u128 128),Z6420,(R u1 Z38 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4164,(R (R Z7765 u64 64) u128 128),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1867,(R (R Z4955 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u49 Z2531 49),Z5598,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3503,Z6624,(R (R Z297 u72 72) u102 102)⟩,⟨Z1347,Z4399,Z1347,Z1347⟩,⟨Z2144,(R (R (R Z5022 u12 12) u76 76) u102 102),Z2144,Z2144⟩,⟨(R u113 Z2719 113),(R Z5725 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3738,Z6894,(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),Z4534,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2250,Z5188,Z2250,Z2250⟩,⟨(R (R Z2891 u88 88) u128 128),Z5853,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4063 u12 12) u76 76),(R (R Z7277 u64 64) u128 128),(R Z907 u20 20)⟩,⟨Z1752,Z4668,Z1752,Z1752⟩,⟨(R u45 Z2384 45),(R Z5483 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3030,Z6106,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,Z6520,(R u65 Z70 65)⟩,⟨Z1174,Z4211,Z7808,Z1174⟩,⟨Z1946,(R (R Z4972 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u49 Z2578 49),(R Z5627 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3582,Z6660,(R Z352 u103 103)⟩,⟨Z1381,Z4427,Z1381,Z1381⟩,⟨Z2171,(R (R Z5038 u12 12) u76 76),Z2171,Z2171⟩,⟨Z2775,(R Z5760 u102 102),Z2775,Z2775⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3774,Z6992,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z4583,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2285,Z5233,Z2285,Z2285⟩,⟨Z2959,Z5990,Z2959,Z2959⟩⟩,⟨⟨Z962,(R (R Z4082 u12 12) u76 76),(R (R Z7397 u64 64) u128 128),Z962⟩,⟨(R Z1813 u103 103),Z4707,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2435,Z5519,Z2435,Z2435⟩,⟨Z3050,Z6146,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z6556,(R u65 Z117 65)⟩,⟨(R u24 Z1216 24),Z4251,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2030,(R (R Z4988 u12 12) u76 76),Z2030,Z2030⟩,⟨(R u113 Z2616 113),Z5656,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3639,Z6713,(R u65 Z446 65)⟩,⟨Z1407,Z4466,Z1407,Z1407⟩,⟨Z2189,(R (R Z5054 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2805,(R (R Z5791 u102 102) u103 103),Z2805,Z2805⟩⟩,⟨⟨(R Z745 u16 16),Z3852,Z7016,(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),(R Z4612 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2316 109),(R Z5290 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,Z6032,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4100 u12 12) u76 76),(R (R Z7611 u64 64) u128 128),(R u84 Z1025 84)⟩,⟨Z1830,(R (R Z4907 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2493 49),Z5547,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3077 u64 64),Z6194,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 (R u29 Z3124 29) 45),Z6362,(R u65 Z25 65)⟩,⟨Z1095,Z4124,Z7734,Z1095⟩,⟨Z1855,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1855,Z1855⟩,⟨(R u113 Z2519 113),Z5580,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3463,(R (R Z6597 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1327,Z4369,Z1327,Z1327⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R Z5008 u12 12) u76 76),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z2668,Z5698,Z2668,Z2668⟩⟩,⟨⟨(R Z507 u76 76),Z3710,Z6856,(R Z507 u76 76)⟩,⟨Z1452,Z4508,Z1452,Z1452⟩,⟨Z2236,(R Z5158 u102 102),Z2236,Z2236⟩,⟨(R u24 Z2847 24),(R Z5822 u103 103),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3883,(R (R Z7157 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4648 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2337 45),Z5438,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3016,Z6084,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3232 u64 64),Z6432,(R u1 Z42 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4180,Z7771,(R (R Z1147 u88 88) u94 94)⟩,⟨(R u45 Z1873 45),(R (R Z4960 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2551 113),Z5605,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3525,(R (R Z6628 u64 64) u128 128),(R u8 Z302 8)⟩,⟨(R Z1354 u94 94),Z4406,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2150,(R (R (R Z5026 u12 12) u76 76) u102 102),Z2150,Z2150⟩,⟨Z2742,(R Z5731 u103 103),Z2742,Z2742⟩⟩,⟨⟨Z555,Z3758,Z6909,Z555⟩,⟨(R u93 Z1493 93),Z4539,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2259,(R Z5214 u103 103),Z2259,Z2259⟩,⟨(R u113 Z2921 113),Z5859,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4067 u12 12) u76 76),Z7311,(R u84 Z922 84)⟩,⟨Z1762,Z4682,Z1762,Z1762⟩,⟨(R u45 Z2394 45),Z5496,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3034,Z6120,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z6534,(R u1 Z89 1)⟩,⟨(R Z1196 u88 88),(R Z4220 u102 102),(R (R Z7816 u64 64) u128 128),(R Z1196 u88 88)⟩,⟨Z1983,(R (R Z4976 u12 12) u76 76),Z1983,Z1983⟩,⟨(R u49 Z2588 49),Z5638,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3595,Z6676,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1388,(R Z4440 u103 103),Z1388,Z1388⟩,⟨Z2176,(R (R Z5042 u12 12) u76 76),Z2176,Z2176⟩,⟨(R Z2783 u102 102),(R Z5767 u103 103),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3799,Z6996,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z4588,Z1553,Z1553⟩,⟨(R Z2293 u76 76),(R Z5250 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2968,Z5998,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4086 u12 12) u76 76) u102 102),Z7532,(R u84 Z970 84)⟩,⟨Z1818,Z4719,Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u64 64),Z5527,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3055,Z6154,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,(R (R Z6566 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1254,Z4319,Z1254,Z1254⟩,⟨(R u8 Z2034 8),(R (R Z4992 u12 12) u76 76),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2645,(R Z5664 u103 103),Z2645,Z2645⟩⟩,⟨⟨Z459,Z3647,Z6740,Z459⟩,⟨Z1411,Z4472,Z1411,Z1411⟩,⟨Z2199,(R Z5093 u102 102),Z2199,Z2199⟩,⟨Z2817,(R (R Z5795 u102 102) u103 103),Z2817,Z2817⟩⟩,⟨⟨Z750,Z3857,(R (R Z7030 u64 64) u128 128),Z750⟩,⟨(R u93 Z1591 93),(R Z4618 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2320 109),Z5300,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2991,Z6046,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4104 u12 12) u76 76),(R (R Z7632 u64 64) u128 128),(R u84 Z1035 84)⟩,⟨Z1834,(R (R Z4911 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2499 49),(R (R Z5551 u102 102) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3082,Z6224,Z3082,Z3082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3093,Z6256,(R u1 Z9 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4109 u12 12) u76 76),Z7706,(R (R u84 Z1040 84) u88 88)⟩,⟨Z1839,(R (R Z4916 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u113 Z2508 113),(R Z5562 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3427,Z6573,Z141⟩,⟨(R u93 Z1287 93),Z4332,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,(R (R Z4997 u12 12) u76 76),Z2041,Z2041⟩,⟨(R Z2653 u20 20),(R (R Z5672 u102 102) u103 103),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z483 u12 12),Z3672,Z6756,(R Z483 u12 12)⟩,⟨Z1420,(R Z4483 u103 103),Z1420,Z1420⟩,⟨Z2211,Z5127,Z2211,Z2211⟩,⟨Z2831,(R Z5803 u102 102),Z2831,Z2831⟩⟩,⟨⟨Z776,Z3868,(R (R Z7094 u64 64) u128 128),Z776⟩,⟨Z1606,(R Z4626 u103 103),Z1606,Z1606⟩,⟨(R u109 Z2325 109),Z5312,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,Z6062,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3151 93) 109),Z6392,(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),Z4144,Z7743,(R u24 Z1111 24)⟩,⟨Z1860,(R (R Z4933 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2524 49),Z5587,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3489,Z6603,(R u8 Z263 8)⟩,⟨Z1333,Z4382,Z1333,Z1333⟩,⟨(R u109 Z2110 109),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u84 Z2674 84),Z5714,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z525,Z3719,(R (R Z6873 u64 64) u128 128),Z525⟩,⟨(R u29 Z1469 29),(R Z4520 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R Z5164 u102 102),Z2241,Z2241⟩,⟨Z2869,(R Z5835 u103 103),Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4050 u12 12) u76 76),Z7240,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,Z4659,Z1729,Z1729⟩,⟨(R u109 Z2359 109),Z5449,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3022,Z6094,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3254,(R (R Z6448 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u24 Z1154 24),Z4194,(R (R Z7795 u64 64) u128 128),(R u24 Z1154 24)⟩,⟨Z1931,(R (R Z4965 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2556 113),Z5611,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3547,Z6648,Z340⟩,⟨Z1360,Z4415,Z1360,Z1360⟩,⟨Z2157,(R (R (R Z5031 u12 12) u76 76) u103 103),Z2157,Z2157⟩,⟨Z2754,Z5744,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u76 76),Z3763,Z6962,(R Z560 u76 76)⟩,⟨(R u93 Z1498 93),(R Z4556 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2271,Z5223,Z2271,Z2271⟩,⟨(R u113 Z2939 113),Z5935,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z927,(R (R Z4074 u12 12) u76 76),(R (R Z7361 u64 64) u128 128),Z927⟩,⟨Z1788,Z4688,Z1788,Z1788⟩,⟨(R u109 Z2409 109),Z5503,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3043,Z6133,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z6542,(R u1 Z100 1)⟩,⟨(R u24 Z1203 24),Z4232,(R (R Z7832 u64 64) u128 128),(R u24 Z1203 24)⟩,⟨Z1996,(R (R Z4981 u12 12) u76 76),Z1996,Z1996⟩,⟨(R u113 Z2603 113),Z5646,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3616,Z6696,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1395,Z4447,Z1395,Z1395⟩,⟨Z2182,(R (R Z5047 u12 12) u76 76),Z2182,Z2182⟩,⟨Z2795,Z5778,Z2795,Z2795⟩⟩,⟨⟨(R Z695 u16 16),Z3821,Z7004,(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),(R Z4599 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2302 45),(R (R Z5277 u102 102) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2978,Z6010,Z2978,Z2978⟩⟩,⟨⟨Z981,(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z7551 u64 64) u128 128),Z981⟩,⟨Z1823,Z4727,Z1823,Z1823⟩,⟨(R u80 Z2470 80),(R Z5533 u102 102),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3066,(R (R Z6167 u64 64) u128 128),Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3100 u128 128),Z6272,(R u1 Z18 1)⟩,⟨Z1065,(R (R Z4114 u12 12) u76 76),(R (R Z7717 u64 64) u128 128),Z1065⟩,⟨Z1848,(R (R Z4920 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2512 113),Z5569,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3452,Z6580,(R (R Z189 u72 72) u76 76)⟩,⟨Z1304,(R Z4340 u103 103),Z1304,Z1304⟩,⟨(R u8 Z2045 8),(R (R Z5001 u12 12) u76 76),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u84 Z2661 84),(R Z5682 u103 103),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z492,Z3679,(R (R Z6817 u64 64) u128 128),Z492⟩,⟨Z1440,Z4491,Z1440,Z1440⟩,⟨Z2219,(R Z5139 u102 102),Z2219,Z2219⟩,⟨(R Z2837 u103 103),(R Z5807 u102 102),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z819 80),Z3876,(R (R Z7127 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z4635 u103 103),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u45 Z2330 45),(R Z5423 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3002,Z6070,Z3002,Z3002⟩⟩⟩,⟨⟨⟨Z35,(R Z3181 u64 64),Z6414,Z35⟩,⟨Z1128,(R Z4156 u102 102),(R (R Z7753 u64 64) u128 128),Z1128⟩,⟨Z1864,(R (R Z4952 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z5592,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3496,Z6614,(R Z294 u72 72)⟩,⟨Z1341,(R Z4391 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R (R Z5019 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2708 113),(R Z5721 u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3733,Z6891,(R Z533 u12 12)⟩,⟨(R u29 Z1476 29),Z4528,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2245,Z5184,Z2245,Z2245⟩,⟨(R (R Z2888 u88 88) u128 128),Z5850,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4055 u12 12) u76 76),Z7257,(R Z904 u20 20)⟩,⟨Z1735,Z4664,Z1735,Z1735⟩,⟨(R Z2381 u102 102),Z5470,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3026,(R (R Z6100 u64 64) u128 128),Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3261 u128 128),Z6508,(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z4204,Z7803,(R u24 Z1158 24)⟩,⟨Z1940,(R (R Z4969 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2575,(R Z5620 u102 102),Z2575,Z2575⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3574,(R (R Z6652 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1374,Z4422,Z1374,Z1374⟩,⟨Z2165,(R (R (R Z5035 u12 12) u76 76) u103 103),Z2165,Z2165⟩,⟨Z2769,Z5751,Z2769,Z2769⟩⟩,⟨⟨Z564,Z3769,(R (R Z6970 u64 64) u128 128),Z564⟩,⟨(R u29 Z1504 29),Z4576,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,Z5230,Z2279,Z2279⟩,⟨Z2952,Z5966,Z2952,Z2952⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4078 u12 12) u76 76),(R (R Z7382 u64 64) u128 128),(R Z958 u20 20)⟩,⟨Z1801,Z4702,Z1801,Z1801⟩,⟨(R u109 Z2421 109),(R Z5513 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3047,Z6140,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,Z6550,(R u1 Z104 1)⟩,⟨(R u24 Z1210 24),Z4244,(R (R Z7852 u64 64) u128 128),(R u24 Z1210 24)⟩,⟨Z2001,(R (R Z4985 u12 12) u76 76),Z2001,Z2001⟩,⟨(R u113 Z2613 113),Z5653,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3632,(R (R Z6708 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1402,Z4458,Z1402,Z1402⟩,⟨Z2186,(R (R Z5051 u12 12) u76 76),Z2186,Z2186⟩,⟨Z2802,Z5788,Z2802,Z2802⟩⟩,⟨⟨(R u80 Z712 80),Z3847,Z7011,(R u80 Z712 80)⟩,⟨(R u29 Z1568 29),(R Z4607 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2313 109),(R Z5287 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,(R (R Z6027 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4096 u12 12) u76 76),(R (R Z7604 u64 64) u128 128),(R u84 Z1019 84)⟩,⟨Z1827,Z4732,Z1827,Z1827⟩,⟨(R u80 Z2479 80),Z5540,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3073 u64 64),Z6182,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3104 u128 128),Z6288,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R (R Z4119 u12 12) u76 76),(R (R Z7731 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z4925 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2516 113),Z5577,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3458,Z6588,(R u65 Z226 65)⟩,⟨Z1321,Z4364,Z1321,Z1321⟩,⟨Z2073,(R (R Z5005 u12 12) u76 76),Z2073,Z2073⟩,⟨Z2665,Z5695,Z2665,Z2665⟩⟩,⟨⟨Z504,Z3688,(R (R Z6847 u64 64) u128 128),Z504⟩,⟨Z1446,Z4502,Z1446,Z1446⟩,⟨Z2224,Z5145,Z2224,Z2224⟩,⟨Z2841,(R Z5813 u102 102),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3880,Z7147,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2334 45),Z5433,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3009,Z6078,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3207 u94 94) u128 128),Z6424,(R u1 Z39 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4175,(R (R Z7767 u64 64) u128 128),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1868,(R (R (R Z4957 u12 12) u76 76) u102 102),Z1868,Z1868⟩,⟨(R u49 Z2532 49),(R Z5599 u102 102),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3505,(R (R Z6625 u64 64) u128 128),(R Z298 u102 102)⟩,⟨Z1348,Z4402,Z1348,Z1348⟩,⟨Z2145,(R (R (R Z5023 u12 12) u76 76) u102 102),Z2145,Z2145⟩,⟨(R u113 Z2720 113),(R Z5727 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3739,Z6896,(R Z537 u12 12)⟩,⟨(R u93 Z1490 93),Z4535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z5191,Z2253,Z2253⟩,⟨(R (R Z2892 u88 88) u128 128),Z5854,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z908,(R (R Z4064 u12 12) u76 76),(R (R Z7282 u64 64) u128 128),Z908⟩,⟨(R Z1759 u102 102),Z4671,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u45 Z2385 45),Z5492,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3031,Z6108,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,Z6524,(R u65 Z71 65)⟩,⟨Z1190,Z4212,(R (R Z7811 u64 64) u128 128),Z1190⟩,⟨Z1947,(R (R Z4973 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u49 Z2579 49),(R Z5628 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3585,Z6668,(R u8 Z354 8)⟩,⟨Z1382,Z4430,Z1382,Z1382⟩,⟨Z2172,(R (R Z5039 u12 12) u76 76),Z2172,Z2172⟩,⟨Z2778,(R Z5761 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3793,Z6993,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z4584,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2290 u76 76),Z5234,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2962,Z5992,Z2962,Z2962⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4083 u12 12) u76 76),(R (R Z7500 u64 64) u128 128),(R u84 Z967 84)⟩,⟨(R Z1814 u103 103),Z4712,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2456 u64 64),Z5521,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3051,Z6148,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,Z6560,(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4252,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2031,(R (R Z4989 u12 12) u76 76),Z2031,Z2031⟩,⟨(R u113 Z2617 113),Z5658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3641,Z6723,(R u65 Z447 65)⟩,⟨Z1408,Z4467,Z1408,Z1408⟩,⟨Z2191,(R (R Z5055 u12 12) u76 76),Z2191,Z2191⟩,⟨Z2807,(R (R Z5792 u102 102) u103 103),Z2807,Z2807⟩⟩,⟨⟨(R Z746 u16 16),Z3854,Z7017,(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),(R Z4614 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2317 109),(R Z5291 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2988,Z6034,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4101 u12 12) u76 76),(R (R Z7617 u64 64) u128 128),(R u84 Z1029 84)⟩,⟨Z1831,(R (R Z4908 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2494 49),Z5548,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3078 u64 64),Z6196,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3125 29) 45),Z6366,(R u65 Z26 65)⟩,⟨(R u24 Z1096 24),Z4130,Z7739,(R u24 Z1096 24)⟩,⟨Z1856,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z5581,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z244,Z3464,(R (R Z6598 u64 64) u128 128),Z244⟩,⟨Z1328,Z4370,Z1328,Z1328⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R Z5009 u12 12) u76 76),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u84 Z2669 84),Z5700,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3712,Z6857,(R Z508 u76 76)⟩,⟨(R u84 Z1454 84),Z4510,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2237,(R Z5159 u102 102),Z2237,Z2237⟩,⟨(R u24 Z2850 24),(R Z5823 u103 103),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3884,(R (R Z7162 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4650,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2338 45),Z5439,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3017,Z6086,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3233 u64 64),Z6434,(R u1 Z43 1)⟩,⟨Z1148,Z4183,Z7772,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z4961 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2552 113),Z5606,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3528,Z6630,(R u8 Z308 8)⟩,⟨(R Z1355 u94 94),Z4407,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2151,(R (R (R Z5027 u12 12) u76 76) u102 102),Z2151,Z2151⟩,⟨Z2743,Z5735,Z2743,Z2743⟩⟩,⟨⟨Z556,Z3759,Z6946,Z556⟩,⟨(R u93 Z1494 93),Z4543,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2265 u12 12),Z5216,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u113 Z2927 113),Z5861,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4068 u12 12) u76 76),Z7313,(R u84 Z923 84)⟩,⟨(R Z1763 u102 102),Z4683,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u45 Z2395 45),Z5498,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3035,Z6126,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,Z6536,(R u1 Z90 1)⟩,⟨(R Z1197 u88 88),(R Z4223 u103 103),(R (R Z7817 u64 64) u128 128),(R Z1197 u88 88)⟩,⟨Z1984,(R (R Z4977 u12 12) u76 76),Z1984,Z1984⟩,⟨(R u49 Z2589 49),Z5640,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3596,Z6680,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1390,Z4442,Z1390,Z1390⟩,⟨Z2177,(R (R Z5043 u12 12) u76 76),Z2177,Z2177⟩,⟨(R Z2784 u102 102),Z5768,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z671,Z3800,(R (R Z7000 u64 64) u128 128),Z671⟩,⟨(R u29 Z1554 29),(R (R Z4591 u102 102) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2294 u76 76),Z5252,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2970,Z6002,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4087 u12 12) u76 76) u102 102),Z7537,(R u84 Z971 84)⟩,⟨Z1819,Z4722,Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u64 64),Z5528,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3056,Z6156,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R (R Z6567 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4320,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2037 8),(R (R (R Z4993 u12 12) u76 76) u102 102),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2649,Z5666,Z2649,Z2649⟩⟩,⟨⟨Z476,Z3649,Z6741,Z476⟩,⟨Z1412,Z4474,Z1412,Z1412⟩,⟨Z2203,Z5110,Z2203,Z2203⟩,⟨Z2818,(R Z5797 u102 102),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z755 80),Z3860,(R (R Z7035 u64 64) u128 128),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),(R Z4619 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2321 109),Z5301,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2992,Z6050,Z2992,Z2992⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z4105 u12 12) u76 76),Z7688,(R (R u84 Z1036 84) u88 88)⟩,⟨Z1835,(R (R (R Z4912 u12 12) u76 76) u102 102),Z1835,Z1835⟩,⟨(R u49 Z2502 49),(R Z5552 u102 102),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3086,Z6228,Z3086,Z3086⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39612 ok39612)
