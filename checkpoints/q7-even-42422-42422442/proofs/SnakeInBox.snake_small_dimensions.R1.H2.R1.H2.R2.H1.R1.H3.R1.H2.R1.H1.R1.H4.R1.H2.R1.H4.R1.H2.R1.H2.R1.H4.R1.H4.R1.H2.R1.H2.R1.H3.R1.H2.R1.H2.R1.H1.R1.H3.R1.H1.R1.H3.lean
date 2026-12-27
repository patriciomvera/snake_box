import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s12903 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 7584096329) (lf 3547567) (lf 1135006070465888308)) (node (lf 6641602578041397330052) (lf 1925351) (lf 3342691) (lf 1144031961552781398)) (node (lf 12282405043) (lf 132507057873101) (lf 786499) (lf 12282405043)) (node (lf 4362575925) (lf 66528440377399) (lf 1117009263874179102) (lf 4362575925))) (node (node (lf 17985798188) (lf 1098999269653364932) (lf 3359007) (lf 1144014369366736950)) (node (lf 8486285992611741450374) (lf 16443547845) (lf 3473789) (lf 108862657576996)) (node (lf 6936804533563976614036) (lf 69826438324271) (lf 918826688060915742) (lf 6936804533563976614036)) (node (lf 175926223011896) (lf 136905775308983) (lf 92365419708456) (lf 175926223011896))) (node (node (lf 14295670933) (lf 1827037) (lf 3391803) (lf 117654187327552)) (node (lf 10994736874783114616866) (lf 66528037642313) (lf 810742494416699427) (lf 8707908129171172032550)) (node (lf 9076653869361651925158) (lf 132507124990184) (lf 918834384642424862) (lf 9076653869361651925158)) (node (lf 8412634141899923931268) (lf 136905708437688) (lf 819749696624312364) (lf 8412634141899923931268))) (node (node (lf 157236471259158) (lf 14832804045) (lf 3424597) (lf 963882476886474828)) (node (lf 1360147563759878182) (lf 7449976939) (lf 12215148598) (lf 1360147563759878182)) (node (lf 12416639157) (lf 139104664576213) (lf 13690830878) (lf 12416639157)) (node (lf 7181279307) (lf 140204243271870) (lf 9298122878036193493036) (lf 7181279307)))) (node (node (node (lf 7158066364012550996100) (lf 7718215763) (lf 3178765) (lf 963869282746941492)) (node (lf 8412526040113556504708) (lf 1990819) (lf 3457393) (lf 6789149498030877360148)) (node (lf 16308953267) (lf 132507057823949) (lf 17046986878) (lf 16308953267)) (node (lf 4094074925) (lf 66528440148023) (lf 1135024762163740702) (lf 4094074925))) (node (node (lf 3422724115) (lf 9003002017000365523092) (lf 3178789) (lf 13690830912)) (node (lf 3825541159) (lf 7986864231) (lf 3383707) (lf 8707908128071660404772)) (node (lf 9002857884217955877012) (lf 140203907735727) (lf 819749693805658142) (lf 9002857884217955877012)) (node (lf 21475369016) (lf 140204310323383) (lf 11275075624) (lf 21475369016))) (node (node (lf 47830836371475) (lf 1827019) (lf 3375425) (lf 1117024657037197376)) (node (lf 3020251173) (lf 108807456308923179341512744) (lf 1080958479508570156) (lf 129754720993336)) (node (lf 9076653868811560468630) (lf 1108019665060905138) (lf 1116992771199516702) (lf 9076653868811560468630)) (node (lf 118210990497927) (lf 1711436585663037500) (lf 11543248940) (lf 118210990497927))) (node (node (lf 352291) (lf 6510338135) (lf 3391835) (lf 1144026463994642508)) (node (lf 1974447) (lf 15906726091) (lf 1335360) (lf 1974447)) (node (lf 12416622761) (lf 139104933028053) (lf 1080976068271767582) (lf 12416622761)) (node (lf 15772246155) (lf 3162371) (lf 9298276000423524368428) (lf 15772246155)))) (node (node (node (lf 107763146588293) (lf 16309215443) (lf 3178773) (lf 100062001102902)) (node (lf 56628540203047) (lf 7852564517) (lf 3424633) (lf 91270471270436)) (node (lf 64324987412501) (lf 139104127393965) (lf 1135023665269669972) (lf 64324987412501)) (node (lf 8389107757) (lf 140204444672243) (lf 1144052852273938462) (lf 8389107757))) (node (node (lf 5704425491) (lf 1108007568553951430) (lf 3457325) (lf 14227767360)) (node (lf 7046897705) (lf 16577847527) (lf 116559171977283) (lf 134151425392676)) (node (lf 65424633258007) (lf 1974385) (lf 94564442800158) (lf 65424633258007)) (node (lf 1614019) (lf 1693419988264583272) (lf 1116985074618466344) (lf 1614019))) (node (node (lf 14429642899) (lf 6510321741) (lf 3506497) (lf 13422559304)) (node (lf 11611234469) (lf 136905372803273) (lf 918833290969448500) (lf 129754720993336)) (node (lf 35737953558569) (lf 68727329415253) (lf 524318) (lf 35737953558569)) (node (lf 598087) (lf 139104597409980) (lf 1116987273641459756) (lf 598087))) (node (node (lf 1400995) (lf 6376054815) (lf 3440993) (lf 16643981408)) (node (lf 131953073684648) (lf 62129722712141) (lf 13423370312) (lf 131953073684648)) (node (lf 172627352502314) (lf 136905641074869) (lf 14227767326) (lf 172627352502314)) (node (lf 7315497029) (lf 3227907) (lf 95663954591790) (lf 7315497029)))) (node (node (node (lf 2162728) (lf 12544308438262509879316) (lf 3391773) (lf 918834385984782390)) (node (lf 100617059360903) (lf 15638241445) (lf 3375485) (lf 8560118002699601379364)) (node (lf 64324987297813) (lf 1957999) (lf 139646433230883) (lf 64324987297813)) (node (lf 16980091053) (lf 140204444672215) (lf 783718700582027304) (lf 16980091053))) (node (node (lf 14295408787) (lf 778333) (lf 3424565) (lf 16643981376)) (node (lf 12416524453) (lf 16577781927) (lf 548894) (lf 9002839861568947552294)) (node (lf 11437512781245968597014) (lf 1657386792662171752) (lf 11677319198) (lf 11437512781245968597014)) (node (lf 125908377215173) (lf 136905775456441) (lf 810742497369554988) (lf 125908377215173))) (node (node (lf 1515671) (lf 761941) (lf 3244363) (lf 117661435084876)) (node (lf 3154468903) (lf 8855486620552901755048) (lf 98966986031156) (lf 127556503011396)) (node (lf 66524816023605) (lf 68727329169461) (lf 136347495432222) (lf 66524816023605)) (node (lf 13490503876) (lf 210015244697710) (lf 112161729380396) (lf 13490503876))) (node (node (lf 55528357437477) (lf 106994141370981130044981282) (lf 3162467) (lf 963886874932985940)) (node (lf 7717953587) (lf 62129722466349) (lf 14228414548) (lf 7717953587)) (node (lf 1564851) (lf 134705544077493) (lf 16643981342) (lf 1564851)) (node (lf 1062970472097464516) (lf 3416479) (lf 1116988373153349678) (lf 1062970472097464516))))) (node (node (node (node (lf 1106053) (lf 184725470445644) (lf 3178761) (lf 918833286473154612)) (node (lf 8412526040113757855906) (lf 1990887) (lf 3211625) (lf 1117024657037197408)) (node (lf 12148170899) (lf 139104127639757) (lf 16107462768) (lf 12148170899)) (node (lf 4362575917) (lf 69827109511255) (lf 1135023662652096542) (lf 4362575917))) (node (node (lf 2211870) (lf 990909030104334484) (lf 3408159) (lf 13422362688)) (node (lf 8486322024707295297670) (lf 16443547813) (lf 3506557) (lf 127554355527716)) (node (lf 9002857885867424759972) (lf 69826438291503) (lf 11274616862) (lf 9002857885867424759972)) (node (lf 175926223011896) (lf 140204310421719) (lf 900812290893873192) (lf 175926223011896))) (node (node (lf 954862087049461892) (lf 1810643) (lf 3506491) (lf 131948912312384)) (node (lf 11611234443) (lf 66528037642281) (lf 94562295316515) (lf 127554489745446)) (node (lf 9076653869361651925142) (lf 7986896947) (lf 12214255646) (lf 9076653869361651925142)) (node (lf 8412670170696942895236) (lf 1121531563521933496) (lf 8855256905078282829868) (lf 8412670170696942895236))) (node (node (lf 1335331) (lf 16980353237) (lf 3539285) (lf 1080976068271931468)) (node (lf 1071961176664260774) (lf 7315742763) (lf 954863187500105782) (lf 1071961176664260774)) (node (lf 136901614297269) (lf 139104664576181) (lf 954875276826345502) (lf 136901614297269)) (node (lf 1486246156249423938) (lf 140204243140798) (lf 1080958476085887020) (lf 1486246156249423938)))) (node (node (node (lf 11074183301) (lf 14430150867) (lf 3162383) (lf 1116991671688233012)) (node (lf 1368103) (lf 8929278100447367282850) (lf 3482023) (lf 134150351650836)) (node (lf 1482805) (lf 139104396091597) (lf 116554675683363) (lf 1482805)) (node (lf 499765) (lf 69826975260759) (lf 131948912312350) (lf 499765))) (node (node (lf 945853788350218387) (lf 1098999269653250196) (lf 3457321) (lf 112156629106752)) (node (lf 7046766631) (lf 16040927463) (lf 3506559) (lf 8781713118765142343716)) (node (lf 9002857885867424645268) (lf 140203773485231) (lf 94562295316510) (lf 9002857885867424645268)) (node (lf 565315) (lf 140204310192311) (lf 138549740404776) (lf 565315))) (node (node (lf 47832447049751) (lf 1728715) (lf 3408193) (lf 1135039055815114816)) (node (lf 7315234859) (lf 136905372803303) (lf 1135001672419213347) (lf 1507384)) (node (lf 1515577) (lf 2007157) (lf 1135007169977434142) (lf 1515577)) (node (lf 1035937878814244998) (lf 1711436585662906428) (lf 963864884029161516) (lf 1035937878814244998))) (node (node (lf 417827) (lf 8523620447) (lf 3318163) (lf 14227865684)) (node (lf 1417385) (lf 16040943819) (lf 117653516058659) (lf 1417385)) (node (lf 16711622837) (lf 139104933028021) (lf 1117004865827602462) (lf 16711622837)) (node (lf 1679437) (lf 3187075) (lf 810743596881182766) (lf 1679437)))) (node (node (node (lf 11208417415) (lf 14430134419) (lf 3277077) (lf 1135007169977516086)) (node (lf 100617059377319) (lf 15906709733) (lf 3449251) (lf 8560036937906308562980)) (node (lf 31339638464533) (lf 8855504637150434525356) (lf 1135024764781297750) (lf 31339638464533)) (node (lf 1024061) (lf 136905775538391) (lf 774711499179786280) (lf 1024061))) (node (node (lf 5704687637) (lf 1108007568553951382) (lf 3359023) (lf 14362001472)) (node (lf 10920940896786378440740) (lf 16040911047) (lf 98966985670686) (lf 101166210285606)) (node (lf 11437233557518980268054) (lf 62129856946281) (lf 1080958476085461022) (lf 11437233557518980268054)) (node (lf 1630403) (lf 1693419988264583224) (lf 1134999473396383784) (lf 1630403))) (node (node (lf 12282159239) (lf 8389402717) (lf 3522881) (lf 1080973869248675912)) (node (lf 15906218149) (lf 136905372803241) (lf 12080930868) (lf 134152767569976)) (node (lf 66524816023607) (lf 68727597867093) (lf 116553870213150) (lf 66524816023607)) (node (lf 598085) (lf 139104597278908) (lf 1135001672419377196) (lf 598085))) (node (node (lf 1466531) (lf 8523603999) (lf 3490145) (lf 16912449632)) (node (lf 1466419) (lf 68726792478765) (lf 13690830883) (lf 1466419)) (node (lf 1564861) (lf 139104664461525) (lf 14362001438) (lf 1564861)) (node (lf 120960038027460) (lf 3260675) (lf 11677728814) (lf 120960038027460)))) (node (node (node (lf 2162760) (lf 134704470319301) (lf 3440925) (lf 12214599734)) (node (lf 127005875364007) (lf 16443613413) (lf 3391869) (lf 8707691955289546227748)) (node (lf 93089501971846011145191444) (lf 62129856929839) (lf 1135043456478969976) (lf 93089501971846011145191444)) (node (lf 12819292335) (lf 140204444672183) (lf 810740298346299432) (lf 12819292335))) (node (node (lf 117110136283283) (lf 761939) (lf 3359031) (lf 16912449600)) (node (lf 15637881001) (lf 15503777959) (lf 116559171977246) (lf 101166210285606)) (node (lf 101717107859607) (lf 132507192107241) (lf 95663954444318) (lf 101717107859607)) (node (lf 117111478853765) (lf 136905641238713) (lf 9297969755648862617644) (lf 117111478853765))) (node (node (lf 1515669) (lf 8389369933) (lf 3244369) (lf 13690994764)) (node (lf 61026049810471) (lf 9150634525732254580904) (lf 1116991674574110772) (lf 1622086)) (node (lf 66524279119913) (lf 139104933028083) (lf 138546787123230) (lf 66524279119913)) (node (lf 127556839325892) (lf 210015244697694) (lf 918828888426643500) (lf 127556839325892))) (node (node (lf 55528894308389) (lf 1892581) (lf 3228003) (lf 1117009263874277460)) (node (lf 3691405331) (lf 68726792429613) (lf 14362632278) (lf 3691405331)) (node (lf 1564843) (lf 9150688575524852891828) (lf 16912449566) (lf 1564843)) (node (lf 129757137707204) (lf 3449251) (lf 819754094670823476) (lf 129757137707204))))) (node (node (node (node (lf 1335429) (lf 1513271053890715720) (lf 3211529) (lf 12080382004)) (node (lf 8412490009117514285188) (lf 1892515) (lf 3359083) (lf 1135039055815114848)) (node (lf 16308936883) (lf 139104127639725) (lf 16912449571) (lf 16308936883)) (node (lf 532541) (lf 69827109511223) (lf 1080981565829988382) (lf 532541))) (node (node (lf 2211886) (lf 1098999269653364884) (lf 3440927) (lf 109957605818432)) (node (lf 1384489) (lf 15369543845) (lf 3539325) (lf 129753378816036)) (node (lf 9002857885867424759956) (lf 140203907735787) (lf 1116985074618007582) (lf 9002857885867424759956)) (node (lf 175926223011896) (lf 140204310421687) (lf 112161460944936) (lf 175926223011896))) (node (node (lf 1237015) (lf 1810635) (lf 3522875) (lf 136347495694400)) (node (lf 15772016811) (lf 62129453998121) (lf 11544059948) (lf 129753513033766)) (node (lf 9076626847213796245654) (lf 13651122103080490516530) (lf 100062001020958) (lf 9076626847213796245654)) (node (lf 8412670172895966150788) (lf 136905708339384) (lf 9297978762848117375020) (lf 8412670172895966150788))) (node (node (lf 303139) (lf 16980353229) (lf 3359063) (lf 1117004865827766348)) (node (lf 1433773) (lf 13355938164705535279146) (lf 1135007172595253302) (lf 1433773)) (node (lf 12416639145) (lf 134706483601589) (lf 963882476215304222) (lf 12416639145)) (node (lf 15772262603) (lf 140203706269886) (lf 1116987273641721900) (lf 15772262603)))) (node (node (node (lf 13221666949) (lf 16309199059) (lf 3211535) (lf 1135006070466150452)) (node (lf 30239724216359) (lf 7047258181) (lf 3391859) (lf 134150351650836)) (node (lf 31339638579237) (lf 139104127590605) (lf 116559172075604) (lf 31339638579237)) (node (lf 8389107765) (lf 69826975162455) (lf 138546787385374) (lf 8389107765))) (node (node (lf 1220629) (lf 65426781003799) (lf 3244331) (lf 1080976068271767616)) (node (lf 3825541157) (lf 16577798375) (lf 3539327) (lf 129753378816036)) (node (lf 1499191) (lf 140203773452463) (lf 918828887084204062) (lf 1499191)) (node (lf 614467) (lf 9372063017957968363734) (lf 954855486422417448) (lf 614467))) (node (node (lf 1252047979033059346) (lf 122060556353738) (lf 3440961) (lf 1144052852273938496)) (node (lf 7315234853) (lf 136904835915977) (lf 11678277678) (lf 8707908139066776682552)) (node (lf 35737953558581) (lf 68727597867123) (lf 1144014369366392862) (lf 35737953558581)) (node (lf 1035945575395639430) (lf 1711436585126035516) (lf 94564442964012) (lf 1035945575395639430))) (node (node (lf 1351843) (lf 6510338079) (lf 3375457) (lf 14362083414)) (node (lf 1974445) (lf 1071986469458493610) (lf 138546787123235) (lf 1974445)) (node (lf 1116994424628740264) (lf 136905641205973) (lf 1135019264605519902) (lf 1116994424628740264)) (node (lf 630853) (lf 3195139) (lf 819750796135940142) (lf 630853)))) (node (node (node (lf 13356032135) (lf 1744981) (lf 3277079) (lf 1144014369366474806)) (node (lf 100616656707719) (lf 16443580645) (lf 3187075) (lf 8707610890496253411364)) (node (lf 64325255864357) (lf 9298240007368015970476) (lf 131948912312355) (lf 64325255864357)) (node (lf 12685058221) (lf 136905775538359) (lf 774711501327269928) (lf 12685058221))) (node (node (lf 1243039680132456466) (lf 1108003719927611542) (lf 3277107) (lf 786496)) (node (lf 11342766245) (lf 16040911015) (lf 112155286593566) (lf 8560118003799113007142)) (node (lf 11437512781245968695334) (lf 7584211053) (lf 1116987273641295902) (lf 11437512781245968695334)) (node (lf 11953940561512800755778) (lf 1693419988264484920) (lf 783720899605282860) (lf 11953940561512800755778))) (node (node (lf 14429642887) (lf 794717) (lf 3547567) (lf 1117002666804510792)) (node (lf 1062952877763674276) (lf 136904835670185) (lf 954862087988478004) (lf 129755526299716)) (node (lf 66524279136297) (lf 68727597867061) (lf 6442975262) (lf 66524279136297)) (node (lf 860233) (lf 139104060407996) (lf 1144008871808335916) (lf 860233))) (node (node (lf 1351717) (lf 17114587351) (lf 3514795) (lf 17046683744)) (node (lf 3691421747) (lf 68727060930637) (lf 13691543628) (lf 3691421747)) (node (lf 1548467) (lf 139104664461493) (lf 786462) (lf 1548467)) (node (lf 129756131049668) (lf 3293443) (lf 954858784957300782) (lf 129756131049668)))) (node (node (node (lf 13557383307) (lf 134705007206597) (lf 3490077) (lf 954863183003811894)) (node (lf 6715398561535624495238) (lf 15906676933) (lf 3416479) (lf 101166076067876)) (node (lf 93091568025198314593337364) (lf 62129856897071) (lf 819747494782369822) (lf 93091568025198314593337364)) (node (lf 17114325175) (lf 136905775440087) (lf 819747497601056808) (lf 17114325175))) (node (node (lf 12147925125) (lf 778323) (lf 3424567) (lf 17046683712)) (node (lf 3154485291) (lf 1908841) (lf 138549404860446) (lf 127554489745446)) (node (lf 135802102669479) (lf 16175194345) (lf 12080021534) (lf 135802102669479)) (node (lf 125908377247941) (lf 136905708437736) (lf 819749694476828716) (lf 125908377247941))) (node (node (lf 12349259924) (lf 761933) (lf 3342673) (lf 138552156323916)) (node (lf 7449468971) (lf 9150666052579047833768) (lf 1135006073083625524) (lf 1900648)) (node (lf 66524816023593) (lf 136905641320661) (lf 139646432968734) (lf 66524816023593)) (node (lf 15570903238) (lf 210015244632158) (lf 11543511084) (lf 15570903238))) (node (node (lf 10773348927599370608674) (lf 1925349) (lf 3260771) (lf 1135023662652194900)) (node (lf 7717969971) (lf 68726792233005) (lf 786467) (lf 7717969971)) (node (lf 1466539) (lf 9298262528114529304756) (lf 17046683678) (lf 1466539)) (node (lf 7583932489) (lf 3482023) (lf 12080119860) (lf 7583932489))))) (node (node (node (node (lf 1335443) (lf 5839167571) (lf 3326217) (lf 954862083492184116)) (node (lf 8412526037914533249156) (lf 1925283) (lf 3285391) (lf 90169885884436)) (node (lf 12282388627) (lf 139104396091621) (lf 16912769148) (lf 12282388627)) (node (lf 8389140541) (lf 66528440279095) (lf 1117010363385823262) (lf 8389140541))) (node (node (lf 1543675923) (lf 1098995421161226388) (lf 3490079) (lf 1135017065582231616)) (node (lf 2751782949) (lf 7449944167) (lf 3359103) (lf 1343524)) (node (lf 9002839869819446395028) (lf 140203907735783) (lf 1134999473395925022) (lf 9002839869819446395028)) (node (lf 21475369020) (lf 140204310323415) (lf 918826689403387944) (lf 21475369020))) (node (node (lf 30238650327059) (lf 1827027) (lf 3350935) (lf 138546787385408)) (node (lf 1417261) (lf 66527500509225) (lf 94564442800163) (lf 130853024677926)) (node (lf 9076653869361651826838) (lf 16577896691) (lf 1080963973643681822) (lf 9076653869361651826838)) (node (lf 127008023060679) (lf 136905574121656) (lf 9371765739143089799212) (lf 127008023060679))) (node (node (lf 319523) (lf 1826911) (lf 3424599) (lf 1135019264605683788)) (node (lf 1433769) (lf 16040960235) (lf 524323) (lf 1433769)) (node (lf 16711622839) (lf 139104933028069) (lf 112156629106718) (lf 16711622839)) (node (lf 13758980235) (lf 1148553160883421374) (lf 1135001672419639340) (lf 13758980235)))) (node (node (node (lf 13221798021) (lf 14295916691) (lf 3244303) (lf 12214337590)) (node (lf 56628003282983) (lf 7852630117) (lf 3252619) (lf 6789149506826970382372)) (node (lf 64324987412517) (lf 139104127590573) (lf 1117009266760155220) (lf 64324987412517)) (node (lf 499757) (lf 69826975031351) (lf 1135043453861691422) (lf 499757))) (node (node (lf 3556941843) (lf 12618104422856248672278) (lf 3391789) (lf 1144026463994478656)) (node (lf 7046766629) (lf 15638257863) (lf 1335363) (lf 130852890460196)) (node (lf 65424767508503) (lf 1080995317913796782) (lf 11543085086) (lf 65424767508503)) (node (lf 680003) (lf 66528440393785) (lf 1080956277062631464) (lf 680003))) (node (node (lf 12282159251) (lf 6510321749) (lf 3473729) (lf 918844281589432392)) (node (lf 11068532865973856059428) (lf 136904835899593) (lf 95663954444323) (lf 127555697705016)) (node (lf 66524279136309) (lf 66528306159701) (lf 112155286831134) (lf 66524279136309)) (node (lf 4899528773) (lf 139104597410012) (lf 1080958476085624876) (lf 4899528773))) (node (node (lf 1368227) (lf 8523604055) (lf 3408225) (lf 16107044960)) (node (lf 1974441) (lf 1941613) (lf 13423108168) (lf 1974441)) (node (lf 417835) (lf 136905641205941) (lf 1144026463994478622) (lf 417835)) (node (lf 893005) (lf 3219847) (lf 11677466670) (lf 893005)))) (node (node (node (lf 108862792450183) (lf 12544308438262509879364) (lf 3375389) (lf 112162400469046)) (node (lf 127005875314855) (lf 15638241477) (lf 3219847) (lf 91270471270436)) (node (lf 64325255864341) (lf 9298240007367613317292) (lf 138549404860512) (lf 64325255864341)) (node (lf 16980091061) (lf 140204444672231) (lf 9297933724652820332584) (lf 16980091061))) (node (node (lf 12147925139) (lf 1108007568553853078) (lf 3391797) (lf 16107044928)) (node (lf 15637749927) (lf 16577781959) (lf 1335326) (lf 8707691956389057855526)) (node (lf 11437512781245968695318) (lf 7584211049) (lf 1135001672419213342) (lf 11437512781245968695318)) (node (lf 117111747322053) (lf 1693419988130267192) (lf 810742495222071340) (lf 117111747322053))) (node (node (lf 14429905047) (lf 8389369941) (lf 3195205) (lf 1135017065582428232)) (node (lf 1433647) (lf 9150666052579048063144) (lf 963869287243235380) (lf 1605700)) (node (lf 35737953542185) (lf 66528305913909) (lf 131948912050206) (lf 35737953542185)) (node (lf 128106595147973) (lf 1139544861982818492) (lf 900814489917128748) (lf 128106595147973))) (node (node (lf 29140078370853) (lf 193520556818524) (lf 3539297) (lf 139654889193596)) (node (lf 3557187603) (lf 68727060930605) (lf 14227767331) (lf 3557187603)) (node (lf 1548459) (lf 139104664330421) (lf 16107044894) (lf 1548459)) (node (lf 129757137707210) (lf 3326211) (lf 1080959575597514798) (lf 129757137707210)))) (node (node (node (lf 630829) (lf 134704470204565) (lf 3522845) (lf 1116992771199860790)) (node (lf 8486322024707362447522) (lf 15906676901) (lf 3441021) (lf 107763145932836)) (node (lf 134702591025317) (lf 69826572574767) (lf 92363272028190) (lf 134702591025317)) (node (lf 17114325167) (lf 136905775440055) (lf 11274813480) (lf 17114325167))) (node (node (lf 14295408773) (lf 1558297154291384394) (lf 3359035) (lf 116554675683392)) (node (lf 7181033515) (lf 57731139051561) (lf 11275624488) (lf 1359910)) (node (lf 7010591510958326464662) (lf 16175177961) (lf 100059853537310) (lf 7010591510958326464662)) (node (lf 117111747289221) (lf 1121531563521933496) (lf 7527091331768779194412) (lf 117111747289221))) (node (node (lf 156136825651220) (lf 1024093) (lf 3391829) (lf 139651667968076)) (node (lf 7449468967) (lf 9150666052578913616040) (lf 100059853537315) (lf 7449468967)) (node (lf 101717107974313) (lf 136905641320629) (lf 13422362654) (lf 101717107974313)) (node (lf 15570903236) (lf 140204243271902) (lf 954857685445673004) (lf 15570903236))) (node (node (lf 99517413499013) (lf 1876131) (lf 3309923) (lf 1144030862041153620)) (node (lf 92487031301390908245950482) (lf 139104396091627) (lf 1335392) (lf 92487031301390908245950482)) (node (lf 104466222563498) (lf 2023543) (lf 116554675683358) (lf 104466222563498)) (node (lf 7584096333) (lf 3514795) (lf 98962489475124) (lf 7584096333))))))
set_option maxRecDepth 524288 in
private def p12903 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe7c14546b382a2023435946f984d21be23a2c19d0e8903fe03580fe818301a406041e3835a078a3b2c27307b51d6e0cb875a8e6b095c39a41fb801e07ea044c00f011108ce37384a704e60f6c030837f008a08ca3b1c4010e1110c60c9825f0dfa1bac02f84310ddd1216049849284df09bc242476183060682097c2730dce129c030812f07b51d7e13582768ebb09a415044398872018238ac2770e2a0f6a24ac37109291d6e1b583d08eb3061c245439787320f02188c3110e350a5e1cb82968e5f0a6c397475786d20f4a05dc0bb05b70ee416d40878546021a15dc25f03260f3200ac015057512a612f84a888ab115401a42d985260b623aac35b06911d4e02b805c8033101400c472f85ce1cba395c169024110f613181970e550c260b4805c86030c04184828a853b0a7414d822085d710f4226424d85d609323a8c30705fe0a2a36cc36306ea0a2a0e6c1df03b20abc0e64421884209da2aec26b04da15720eac1d50db11d3e35480ab0d291d360cf874b873209d41f1474986521d1a3a2c3ab0e890ece0ac83b28e8f067c1f242b98572027a16fc25305bd1d1602b81428e8709cc1ee410d821a0d1a218c02d08611d0612d83cc8e7f0e6c1f142a584d60a92390c25b0e411cf61b583d2845f0114117473b8132124a39cc3f508811236137848c8e6f0d2c3774735831a0d641e54733863e0f720fbc24903ed1cc637d83ca8e070dfc02281448953068c24ec6f1079912560208224884b10f4212448f841e00aa231c41f08c512361c183da87670d5c1d944318696049211ec431019d085e11e82168917095c1a983ca890f0d4c3774485871e0f6a152c38507b50716022837f0285020e14c80828103020c040827b000602820e1c449034d047e15281c281730a9400781c4810f02e408f80868387003c0e14147801a051a240c041024907960f282ec88ff04040a142bb8576028222bc3e90593102401041ab8356115c164447d8202066c0a1447b80821bb223ac051005511ce14c808483f70a9404241f583ea09140fd446b86b60a2a11fc277047e11ba234c1010241116e15c80a0881f0424106403b807600aa10fc025081e0fc20f9c223049607ca0a3c21f028d079e0f3801c88b3066c381445588260002150c25504ed01f60d882a080cb019403e441f88aa107a223c47508e50fde22383f6880f111c20343f588d60fd2215c48b08550d1624e8344847f127411f43f3893a0fca172c4a905c910ee254843a81ff121c07f41e3891e078a060c48f0181110e247845a87d312541f44345891a0d12172c48505c909e62408278888311fc13c443588fa09e2216c47b04f108fe234823e83c711640f14171888605c21f9c44102e103fe21a80fe818310b4060400187e600021f8c3f100010fa61f4800087eb0fd400043f787ee0002044c06d0111028603780a0813f01bc04f408780da021a041c06d010502160368084813b01bc04e41c583620712040c06d01011bbe0c986ee8e4b067439240a3802a028a0e0c1b103811c0613287008e0f082c11841cb8566072a09ec06f027a0ae404f445f842e11bc24e845e892f1bfc0d0443f802a125a205c26104490eb624a840a868f12a421f817086770d1c1d6431385260b9c19d831284570e840a24227844e090c1154391874208d20e1c1b103850b6e15682d6852f0e4414541d7855e075c14b82da846f1bf42114235846a091c11b44ad802a1c1a20ac20b04650a861a382a10515051e0d884ac828b05140bc8146881f123c207412b890e1052093c12b02ea049a255c4ab00c118062dd8601032216da2ddc1870302060c2dd44a1848206741f1431787361c4218ac26d0e5109f618b827d062910c6250848b0861022615280888927066c09f444582e21154222443d892610f2106c20d069101c603880c300111cbe03782b50515118624984608e5b0aac16b449b82e21124254843e87f3126c1fc849188de09da1fdc18503490f261fd8490836b061c1e441ab835606d2395c37707a51ca638f82768e4f09840db81f28e4b09d41d583e28e470dcc1b0828a8e43064417e83cc8e3f069c38ec47308ea114221cc22f0872109238dc26507a90fbe1e983d5068e0a6c14543ed80020fbc1f6471987220f8c12383488e2f0f7438ac4a708d91c4e0cf83e68e2306741f0470f852a0b5a386c26103ed1c2e08081408e13061c0d341c1854a003c0e041cb8366072a383c1b30e11108638384208e130aec0e54707895211b201fc039007e0022382c261044507360d981cc892f06cc15d81cc814701bc15d80a28907082c1144413890e104a232c4a908c910be24e842e88cf1bac237443987f6119a20dc4390926106a20cc3f90832017a22bc457092e120a16fc355031a0f2a16ec2dd04f60b7a244c3ff09450ff61fe84888deb063c37a4703829205f4071417f80e201cc0bf470183320c441eb46ff88961bf624e84188df71bc40d14437893a10da37cc207045d1bde016834b04491bd612f82f707991bce12f805e8de31bac22546ef84be0f2a256c2a1038511e6256845383461006200845287d70fac23c8278886712a421946ed84160892375c49d09351ba622486e789521082255c4ab084f11d421344a78952129a372c1a70dc7129c2548448883b09b42bc43ff87fe1072370c255030a017a36fc26d00c1) (ReplayFast.packedGroup 6 0xa5e08a82968e5f0454397439f822a0e7a01fc115007d1d4608a87508603045418046d9822a1b62038c11500e11c8e08a872287df04541f7428b822a0a2a004c11500111f4613a839907bd116e129826b0fa1027622d81430139126e24d81a2824305f40bb81208dab07bc0f686d48faf09a432a447d82c211f23eac15d03511f4e0c287288cab061432a46f986fe1be23e7c2530f9d1f461fc83cc83ab074c0ea47cf830e1ca23e6c14d03021e12188c31108951b5e0b386d68f3b1c740d2446382a606a210cc7a308c6086211bc061046e1e8a3b4c26505451cc61b586db832e049236bc101033a1e72346c35309e104de07a814f071204da278c1870e6106ce0a881a083630dc43b4411589e206cc0d881148d0709b432ac2a1034d194e034806b07e513c627881b3036207622d1c25f04ed0bde1bb8480858f064417b825307990b1616385b10d060b1432a42c7858e16bc16085a2858f0b0c1638652875f094c1d742a188a2111c150429182a60682032c29100c9073e0e886da814702a40514115839e1b6a089c113022a1a320e7c1cf0dad1dfe3bf81268f971df437043b987721b2a3e0c7c103410886125824504411f1613082208ebf0b0c0aa83b6875f061c3af852508de11dc37584010f2e0ebc0d2448182020584240449d830e0bdc24e83c68f1b0c2c3d54771833e0f823b6c18102b211e20f2c30303c91d9e186837307ad1c5e0c5805e80ff061403f471583321f1235ec0c50ee100ee0dd803b00111ad6135871704ed11ce0c883ca8723015c1c8420f80820dc4239803680ff063c107401180fe004201bc16b0f19003e01b800e8d47063c02f4475832e0f5a107c1930ba500ee107803a8427047c0fa400d801a07d2007c21308e90036007800c8a6b065c36c83d68a4b09ac38a451f808a1082081c101033a04fa01dc103007511d608184748a3b05e4106403d8a3e14d429281530a39004601e8010884309b421080608d3309a413b46938d261a8c05786988d4702c4349469981561a3a349c693015a029c35a46938d3202a434946918d4602bc05586908d471a8c05386bc801b065400687668de31bc40d44549830e1db43cb453f8eb2061c37d453582ba05442a4451f8a3e15640aa853e8a5314a40a985348a6f1c241e3853686db1e8c11b876a86bb0d741b646ff8dfe0f1a23cc47909191eae13187aa8f9302f407047c784c61c8c1e9441b86ae106a099c43b068e0364099409980a602640a2429385260a6c1df415b82ae056c32247c5861e0d9c1e8477981ea04da342c14d0c3512ae05e818907e50c463758740821f10bc1f9810f019d0be618886670bce0be4342431186220bd43bc43118956178a175c199062104d607a81a105d604d23d2c19906b60f4a379c7a50de5106e0c5841b0f451ef61cc84148f770eac20a4739870a1ce22fdc7bb0bfe1ef42fd47bb8f8a1ef43dd47c58c8a053c30847bf83021efa3e1c185034d036e07a80da8f531bcc377802d0f511cd637e87a289131e8c24487348f831bfc3d14425884a112a3abc2630ead106e019841a81b70e1406d47bf82b206923dec14d02a6182a3ddc1590c3d1ee606583468f5f09943d747b782b219c23dac2710d011ece1b483c08f63056431a47af861a0d9c1e74795833a1e52235c2650e360f4c181830d08d51eb60ba81428f570da41e747a986961bb2212c19308491e9e1d080570456005411a42e380ee17720b8c17104961c9a060c2e301811e9608c86ee8f47062c12c803300bd1a2608c8688884b1bf437586f3022e1bba09bc04b04e204dc21280608f43061c3cdc79b0341106e20d811c86db0db414547398e7211223cfc183019d1dd619587748cc7065c00583d6845309cc03041f984c207e4125822889570bf43314299838e077214ac4ab05320a54093473f83f607d2382c20b02e306dc3824085824205c4042473d841609840db8220884f09cc3b2813100c10a8e0cb873c838b09cc37384a703890a7e0ce873e82e3048415181248247109c0b8400b82460a7c0054739894e1d92048c0910e71036e253843b01b60d1a3cec39b02851e6e37886ee887309c421c4799832a0dd418783d087e3064c379435f84220e4c1af8104818303041f8472d820204fa255c2d70e5a0ab41f0426f84e209bc02584aa857300b402e40a38d7602b434b40138572028c04e801304691e5e0c383ca8f2b0eac1f34793832e1e223c8c1970621106620c844a8f1f08e402f43d984b2017a06dc0db07b11e361b88041024d0f1e0c181a686270c4c1e3478b873612841e9422f86fe08ba3c4c30b0e35114e02a81c9046907163b281c500c107de12081f6825f1264252812f08a5070e0c381c28f0f1df4379477f8e1200b40c3877f08951e1602582710dd306840b7c6e900c1036e0b780db02691e0e12f819300be1224377478182a6186a2cec7810b3a16c23c0c15d02a2187a3bfc6fd0de5028600980a08b3b054c2ce477d8dfe069a0e1c6e703851dee093847383f6089a16ac2d508e510c60808430820b04141a4400b8246049400580848ef30bdc2ed47778eda0f32094c34b02511dce1d487728ecf1d9c0944775865a0a2a3b9c3a5051512a60c384a88ee30cac0f2476f830e1c843b6c4a50802069a3b5c04b04e201823a0c2f50e811da602082268ecf05f406a439f872a)) (q (ReplayFast.packedGroup 6 0x7120dfc261037e07ca0d6c1ad09710a36145828d0461093613a820b04c60f3c1ea837302e60c0412683e489c70dac0cb8124835b140412a81ac89a70b2c03944cd84c6010c1e744c98e5e0512262c1090ea90e761af875b06d605ac039839d07810f7e151875b032e0dac1218241060e0bfc0bf80a702f20d241ef832700e50e4e002830705fe0e741c98036897700b425d44bf88b2052425ec109018112de16180770165083613183d3079e05d4186830301760ac410680c0836f06dc0ef44b1830a1e1220dc2110209053e07a814f083505ee192817a895f010c39e41fb8d2603b40fd449b836e0cf223dc4230ed511ae1938376835f1bec39041ad835e06b4136823e86ab0c9c3e8425b86aa056412d84f084330d5c10c435d820205843a24221836e0d741a582210e4d0bd617a84e088730eac11a43e385ea0aea1c4c389009610e21dec19706d61e2a094c07502510eee05e818309350ee636780a90d850e7e08086da86bb09843c1802d03e50cf616881de84571124253826b0d6208aa174c2f50a190a6e14d82e9006d001600283bc860300141f142e7800a0d72159c00509610ac6002847a851b00141464297800a13ea145c00505610a1e00282b28077001401d4285800a14d213fc0050f8d05a6002846a818300143ba40bb800a1dca053c005052d01f6002839e807f001401f4073800a1d42037c005060101b600286d880c7001403e4043800a1c8a01bc005051500260048005800a03bc25f8005006e0cfc1dc4037806e01bc3628037000a018c19e80a700de01b434a80430d55018e037806d0e9e02bc05386c0806f001401b84e3067a0ee201bc06f00da00dc34b8043800a03a42664037819a001407684c4800b140c274807300c601b40c28005095e12fc05d80370086055c0d4844908961b9c37e80c109fe1b8401684b70fba0172060c06d006e010c02c877701810016039800500da09fc0b4850684ff01bc03684bf017605ac05140bb850a09fc16b83b880e7018c037806d00e612fc25e8691014602ec1dd816b02ce016c1438247048209d411282e680e701cc03684af030a13fc3e584c9005a065c39544c98f9613e401984d2897b0a1413f806f00da12fc16b8690895f03ac0c284ff09921f2c01684f50da605c4277406389d214240c284ff04d6018c0d38449095e12dc37384a70f961b7c39984bc89cb07bc36844c983fe007c26444bd804e087a060c167018212f4289876b09c9028e05186bb014e1a721dcc06f00da1a4205dc285014a09fc036806f0d220b5c05d80a30771143612d84e089c701bc03686c7014e1aba11ec1910e420bf411e44cd81be133226ec6e7094e08a4381876489b709941eb44d9804e0fa226bc3950212050a1dec26306d21eac18382ff07a60ef40ba82cb041a0a2a26ac16b0e61134613a84d086bb0c5c0b3839b064a0c9c1ae83c0826b060409a44d180ae1eea25dc2630dd90bde0cb82f6823309943b3406582320192087c189021d12ce0c987a88123019c0484135829a04d2109c0d3042512c613a8713018a13ea1f1c27509f60f8a1bec79d04ed0d660c280330f950cbe0c287ca851309640198159083108ae12984e0834b059c3d34117830a097402f4113832606ca060c185029603040d2411182ce08aa060c06d08961bf437586f30d4d010e00284d909ba09540c281a709c2112c22886fd0dd6111c021875d09ad010e3d4826103de1342003c18506290016060832f000a136426e84d50f2e128c22381f104da12ca002c0c1000e0014021832f04fe0a241be84db022205640c2850e822300cc34540c184fe0a241be818500de1434060851109ba1e8c37e844b08de1d7428981a50296053411584e48183030426940d9830a1a0a060c007000a010c03684890182138c0b380d906b2044c08b86868183122425d818500de01b40a681a101ea1f6c25484490896011c37e86eb0de6030434b40d9830a145c0d08489030a112422586fd0dd61b843cb82bb005e0444060c4b100c60d1c06c80cb0181145e037806d0d1e1a2435c450d8a2e1364244850c8a1f1e6c28844db8a36136c244850e8a0f1dfc28347c382de1f0a3efc25f09391bc637886f48127057c049477f8fbe0d2c3bf47df84be15223eec0450fb709b4374479784a61e5a3ecc26b07b91ef612985488f4b11241e346d3840213fa358c33507b90d663c186d30d6200b4089432f865e146c26e83570a210cbe19784d506a6136a197c35506b2143a143c287050a0f8c19783de8ef305340d4432f833e0cba115c05704551bb61b486ec8eef09d43de471184e205ba37bc26d04e619d2176c14d0ef105ee17f817b07ca090412483d502ee0bb20bdc17302f60f5412282ec88f71dcc3884377874e0fba0f2c37708f5024e049870a838306c40e08036824b04040b08124818b03140f244fb874e0e8c14544e1830e1dda20cc18508320fea22ac0450dce1b7a1f7c27507bd0cce37e86eb07e21bdc1e5421984b200cc10c42e789c213e427d84b706da134a0bfc3d304820f8c0bf829683f3049c0fd81f8856706643d2871507aa0c1414542b185620f5417383ee851b0b9c159828a83e3093c13b41ab88aa0fc208ac28d054e0ccc0f881aa8077045401d4535822a14d23e3c1150f8d0d7608a835c88d704542354775822a1dd23b9c1150ee5) (q (ReplayFast.packedGroup 6 0x11fc0c183d480c711243738185005a112c37e878f00c20114019826500b602dc04b80e700c602660ad84130c15018e22486e7030a00b422586fd0f1e018402280e704ca016c05b8437033a018c0a1809901e605f40f3803f0212051e1ec86068213047408d80770b620d5c2d6406384ca0ea41458183018a0f5c03181f4812f00cc13284490dce0614016844b0dfa1e3c030804500b602dc21b86050ce2056404b40b7833a0e6c3c584d7062e13241ea4097833a00b401980b7028605140798109023a0d2c26d8303061a00dc04b80f0816f0674016826503060f5c1a5811d01e604fc21f80f1016e07d40ee814683070c0c18680ba82f31bdc0c1848b0ce9045e0bd82470a1a0c0414b83610a3901ce0bd84cd00860c1c207807281ff11ac2d140df82f60ac425083a9071900ce32d80330c6901960ab8604806705e431a803300ca037c2ba80d701ca007c0c28595098e069c104844b02ba055c0a886fd0bca16e42e082d3022d037e10885150b1617dc00085ae80f706141d24001830a069c3be84490896113c08b86e7094e10ac11487430eca009c0d683230642037406f83f50002100c1f984b90686110407f807b02ae02cc15f801a842315d41398185034e122c224844b099e1b9c37e82290a1e045a032c0e700c90826139818504ba1ba4287841880cb00cc075820900ca06142458273003e14c2104c01f0b69056e0ad81590b61066605e840c82ff0674385847f056a0f9a00cc3ed003100ce31a803302f319bc12e82f50ce5019600f85e2806718d433a866f0aea04d4019820900ca05fc3a5839902f2061430d866b03321bf422581a1029605341e0836b0c09066608b87a3005a1354302417f841219b430d866b0ed60db421186050dfa05fc0b5811702f200b43984065853e0e6c18b816704820a1c15583c4806704d4072813500ca19c414985f30c36118c0a9844f07fa00cc3cc80eb0b520ee4161808d055e1b0c35d831905b60fba019c27503320844302803304c6093413f824705060a341bb40658e4a0192149c6710cda10d430d4065830a17cc33884fd0cda09c40d384490896113c22686e70dfa10ac1fe83c900c2045c0d6842900ca057407585a880cb031c07585a905860abc1db80df00ca02ca123c20b0539053e0608746826b007c2ee40bf853e0e6c18b8167048e0904196832b072a00dc1b38293079d00ce08585fb05ca00cc231814f05121124225850b017e1bf408b813501d616b2019c1850066125c08b42e5830a1f0430e427f83320934182827e826b1de4227842b029a0b0c046813501650a262fc85f5051217aa157c2c3055d078602383ed080a07f400d4135805e04d403d8381070e13c205fc1e106360bc405f82e4888b007c2e6443582a612c2207c0bb081d08661038218882705742cd40338c1600cc33d406b882600d2034c06900d60d1a218c0ff0001103611e810d09310cce0c983328777057429f40db81b611221d2c7a302ae125a1c9c14d01ea0eea19cc7390f7d0abe0f7833883b3077c15781d88357009c0d542b182f6146c13dc27b05610e361d280bb00e60e4a158c32705610bfe292844507160e34206407d82c610c2005c19706d61d6c0b18101060e0bfc005807d09b104860af872c81a30344090417f832a0dac3ad8715060a05fa206c0ff08690b4e01684e282830fb4206412f8f56001418382ff00f902861e2814302820b4c16580a081971e940c3812f0972032c15d46018c020a422ecc65d093a176214ec263053a0932347c43904ed1a2e00f852e8d1307fc2bb4687811a1f22262c19108cd09ae135857c856b0ad405042118416084209dc13b00250e561ca84c48127066c04946018dc60a922d1c17b032e146c036824307a20c1c039829702090df612a818506f914d600f85c88a37065c03683d28a2f18dc289c1ff0c51144600f85d48a1f009c10f44138826000221cc26d0aa10e4e0cb837507a10dbe1c987aa835f061c0d7435f86be0dbc01b418b8316180209ec1a5002504ee00a813d027608d218fc31f0d69088e13081bd044501c603882d6877300540098057087101c60e382ad046900ae0be802b00e1072613a87948187030c00e40178392005a167c3b9059e02ac35d450d82f60a5c01b832707dd079613181e48a1309d43a442b7856e0ab40ee450786ba1502281c5710af61d642bc450184ca0a1227fc3530a9113ee0168704861f0304159423184ea0a7a02ac20b04ea0e643bb805507dd072e3d185fc80ab08c402a81ca84230664121821107a60c3c1ea439184da1582088c391095a044227ac4f500110b3e05883b8859b0b34167803689f306f43e244f580e2079a1a4c21106910dee02b847c80a30154028430f861e0dea1a7c24f04a2158a1a2c20b04c21252028c051001108260cc8756814f029c3b8412b80620fdc13c834f04120e041a2404d809a04ac00044f187ea1102277c26d0ae5136616983be835b06b426c421f835a087a0d5c1ad035502460d68090800306b400043f7835a0fda1f4c1ad07d110b60d6842c888306b42204279835a09e221ac1ad08690fae0d683ea87eb06b41fa43ed835a0fb20dac6eb021e06d2245c6e50e65119e245846703e1115e37e86eb08ad13a623685a288af06b40c983f10e82009c22b44b98dce129c2138346845708ac38441f382e6) (ReplayFast.packedGroup 6 0x23603b86ad013a1174203801a8113020c0b682cb013e1a9c03b85b50b82023435f407981d203bc0768089000a00540ee81cf00f1026e2e6807700e50226076809b0112029a039c5cd00e618aa053c00503aa077c03c409b81da03bc002814b013502760f7820481371a4404cc5b30b2a16840d785a680f701ec05880a90d81022e04580ad015e1b32045c69b01621aa203dc6cd01561ada03cc6570bae193c3b7862480e717c4323805b817a08f202bc60d0b72180c0d785fe804705040114005800a03b400282eb006501360d682c8803301e402f4005800a00643c98056800b1814026805b003200141bf878d025e0dbc03984450c5501ce09a85670cc20bb430c405b803203bc31a85a900f619aa02bc1350cb501362ee86050c6a0064074801900ae016c039806d009a187c1c985f880db0c2c0bd8789099a05cc19383e1055a0d02026c05b0bf619d4026867500b617b419c853a809b06240d1844b0ca61124373847900da12ac2a280f7009901ce00c808b026a19942b38339026e01cc08b866080b7016c00c809781d217ca02dc6710f62015c02d86348073041c01c848e80b7006402d8675017a04b40c484790ec2112422586e7068e194c07b8575009b013411440578c0a18d40c4877d00ad022e09a861880e704d4334406d8312036c3b0405b82f609ec03940198c6a19bc00c85dc808709940b08101008611d433181830125010e0cb819f06ea010a01fc19d08661194070808b020608bc38540198aea006437b805b078e112c22484a70dce01b401f80d7030a018404b83db0ca60dfc1bd861b008f011c10f40978032016c1e384490dce018422586fd00da00fc06b81850a32079433f82590a1e017a02dc0190dee01b401f8033030a025c1e3844908961b9c25386fd00c20f741ed804506320dfc3028057046a026430d80f5029a0e1402d84bb0ce102660628459013612bc2564097803219d2036c03f003200cc132809700da0f1c22486e7094e0184022809907b60dfc23e866d04de186a04cc6810ed618840cd8161020211f4073872d0cc6026c1b5833a812f09cc3da406d807e006401986050cea0f1c336844908961f343b686e7094e1bf430d867100c20f741ed80570336039c0b38369008a0c641bf81c509ba135c06283c302ea026c38d82cd05b100fe00c81790be5006601f8033003201b404ac09506060c34187829706c6106a04ac26508ea1af42808375065a0aca036c18500da1d342fd81a10892112c37386fd00ae09d41058097005a017c11c8061008a025204bc20b04ca08941118361061d025620a83a3061e0dcc27c406d84ca07241d5832b065a0254080806d050a0d24186830e812b0f1c22586fd09a2015a03cc0310099015e30287a30cd5006601f803304ca061402b8019054618143a5809502e606843ab844b0e6a19aa00cc0970ce21e041e3844b089a0f24227842b0892186c2f981e50cd6096437e805f006210cc27e83f7013204cc07e80190b520b0c343808d06360c74059807904f1006605280188133096437e805f086613f404c85a905861a1c04683b506360c74059813100f204aa04cc045005a0c2204bc6050c360e4c2f9405b886e046c08e80cd0192043a02bc03f04620d741e384490866072418c83ab09a2015c14480bd01c2022c053814480870d8c05d80c10e16031404d806c807f00fc02d83c6807f00fc01981850086025c0a5805d008a0f1c22486e701e1025e0cb81a108921b9c04b80bf00c20114092847d06ea02ea04bc4490dce058404b804501e1025e0808197033a025c042872d0006027204bc197033a04840af80b508d1010e019809700c6010c0738098808702fc0c281a102de025c0c281a1089a0f24227842b08961bf405b8605008a00cc08c817701ce05d4031819d0b621e8c03b867b021202cc045814901c608341d4832b008504660ba8045006606741328119058601dc1db80b30696022c0a48183079d046607385a8816f18140228185034211341e4844f0856112c37e8033012e046405b866c8233039c031819d0b621e8c03b867b02320424059808b097e02ee132828b018a02ea05bc04501ce067410c80b70b520b0c03b83b701660d2c04584db08b2052418684bc82130af40db82c4816f09941d4828b030603141eb834b00860edc16185ac812f00cc04b814b016e0114084839b053e18143d98267046e19aa084c0450ce205641e387110c1102de0a5819d04ca04241cd80b682131edc30240b78f5a02da078c061017f09c43364097830a068422486e7007e19b41388061012e029e0b280f0812f011402e4063833e1ebc04b816902ea018c06080c5006d018e1ad8718807f00fc0c280630065025e140832d014d018e016826500c602541518041012e096437f805e812f19ec30e84350cf10256342860480c7068402dc4490dce19b43b5861a807f0f1c04a8063032e039c05f8099012a0614016803300c6065c22586fd08921b9c3c7806102ee02fc022844f085605d402d80e7005a0614249873b011600fc0a380970f4619ea04bc7a3096e16b204ac063032e05dc0ba80330c0a0f1c336827108921b9c0308045089a0f240ce805b027e050c1bf839b0ce20ecc335803f012a03c201fc1e7007d018e1e38033005a0614224844b0dce1bf43c78061008a018c0ce826502c2)))) (q (q (ReplayFast.packedGroup 6 0x10e0608031014e03040188255016202542a1835d0086015c00f856a80af015c34c858503fe159202bc16108da11dc2328401003e15942b180570faa148204ac095083a195204ac15306fa007c01180950ac1030601885508177065c1b583d304860f441df810509a500961e3832f08921b9c36f8027006a00941d68410806302ec318818f04aa09b413b846f0dfa1a8c018826d04ee11bc06b8653043d02ee0c7868280c7067c0b5836b0546018c3ad824106260f92058c0b10a5e03642e480b181d202c405d855104aa12742bb40bb8af602c607480b0816b09b413b846f08da194c2188346816302c412a826d04ee11dc20083c70c7502c612a819104da09dc23786eb062a0b1c31b409387420dea02bc1010126015c242409b8dd61cdc039409186961dea044c04b071208ec21040798a2218ba03bc24f0eba081c22f406f84ee11b4373846f0d6a1494114865305c20aa41c5822d085a078c11f40678652098413a871307460e9c03786bd052e0de40de848280af011437c402384d213ba00dc18f04aa017a00cc6270402192a000c001003201dc04885728033000400c86588003006400d80810046015c044808d073a01e4077809b00ce141400085aa8137019c33b405780ae02263148561073a022413680ef0c2e197404d85a48123094400340238046036403bc019003618a402bc0ed0a69008e00d802301da1a2a011c0190102006c2a88023042a01dc2b584b5075e15bc1ae854100ae03b42964057830e0a4422586fd07e2054c3d0834d09520a3c224843b00ae0bcc07d8035012210440d683eb070e04e2011c0770162008c20e87ce8047008c2b840b18ad6158c1d7853f0ade054c28340778af603fc0f2834f04d609dc23b840100ed008e243849f08c20d4c0c9825108ce07b410b40198046036431980b10036006404080230ed2023412a826d04ee0224236846f0c7a18ec30786e7094e1f640c9842701ba0fca058c0d90045006601180d90046006c05a8019017602c200cc26d087a18c412781f1084211b423784a70dfa18e4273863d054a006407685c8816b008c00d80ff016a02ee0768215016f09541368277084211bc31d84e70dfa01fc04140b581fe02c6076826d015f18e431d8631098a1722011c5730036008c2a88079811a01e403bc0ed00ed01e613582a080ef0f1c29740238ae601e4105807700460104205834b0f7a15ea03cc02300ee03b429b844b0dd6140a03bc0230ab6094c03b820b04c20ccc237868e80ef064c2ac85530872119a011c55101fe029a00dc023003615cc05786328047008c31b80d90aed008e00d8081004601dc03c826d016202d406381ff0cba13cc01940b584aa07fc2ec40b184da05ac1b58397030a122c0ff865e80ef01dc057c16b030a069c0578455089102be15c832e80ef0d140b58769015e02c40c2857b034e08ac15080eb0afa099c03b8523027a1acc2a140b18af6127429740af84a6093c2c140238a2e006c2a88769015d006e011801b01b218ca055c25504da108413b846f0dd602aa00dc0230036036405840b38fbe00ca058c637015f09b412a842104ee11bc375863b09ce02ae37a84568037008c06c801a815313dc035401b8c6e0204011801b0102095418f84210c52139c31e835d03c2183a00dc01b0c71028610086228037095418f863d09ce09b413b8471079211bc37e842106ba183c05081ad0806080400d40a180be063c2e4870101d60d2c3af859e804715cc01185510aee01e412a857b0af2152427f834b0ae21cf404e4023810215442bb802300f307fc2b040238f2215dc0f28197014e0d74050802308a2160420e8078814f09ac32a402381421124225844d086610bc1e485710a5e150c0c2832f017a054c0168031068e008c0798335066e1e7c09483b681430f1c29481a8813f15dc04ec2010abd026e1508112813309b412982770842115c237409782020e6c0ce80a0811f0b440ee408d82d60d541cb87d1064a0d7a044c0ef0349020e0d5805e8033063c00c40818a7209b432a85ee80f3111c0f8407782c60e6c0bf40738dd61bf40c983f1079a00b417781f8805302f40c782550eba1ad4292845b08da11bc23b8321071e0bec1a386fd0ca60bfc014805e80cf09540f784e080470384033802280cb0e0c292405b88de1d7202bc7a50f7212a2010c0210c6900ce384844908961b9c22b8060804318140108056805f0bbc386402180b600cc0c081a708961bf406381eb0ca60fc4017802107d2102202dc05b030219bc03286f10bb9016e302863501de016c2d44065884a069a02dc0050ce603b42ee8157000a03b42dd81a3089e10ac2258449086600cc19881eb00ee025c05e81b505e60bec02d8653095603e410184430859016e04780e1054e02ca02bc0050ce500ce01980e901de03b4002805b067e020c02b85b30b2a166c2d385990132063439082fd017a126408686ac80af03b4077805b01060cfc03c800500ae019431a405780ae1a7403b84e50bb5016e07480ef01da0014040805b0b6616542cd85a70b3206340cc872080b702b403981570c1a16e4301805b0bd5020603c80ed01de03a4002805701320b8c34e8081059d01e60a580e901de03b4198800500f20cfc04180570132026c0448167013a01dc04681d103a61a840eb869e813b179c2ed825b0bc9) (ReplayFast.packedGroup 6 0x85424d82e700aa02dc2f7860f0c6602f407a81230ed5009e011800b004600640148551004e09542ae863d007a082c2e4818f007e0bbc185845b0c7500fe12a827708da07dc119403d8c7a09dc23684a70c66123431c402780520064011801b0aa2001c3c6818b09361e3412a826103d6157431e85ef0b9218ec05e803f0c66044430784b9082e126425940258aa2008e06c868b0ac20064014803d003603640368255004a010c13b802309a2009a021c477080214da01ec0d9014d009e29785390726150a00dc0e90033006431b801b0032144a00dc1eb004e006401a801b0c6d00d6136825504ee11bc37e8007098616dc38b804d0841006e013801900520954136827708de1bf400d802d02e20282018c43f03b5009e2a8801980320364013803103fe14b2018c01f07221952013c0950a65006601480190aee00a412a802503021c7c13b809d004613ec197401984aa0854136827708ee100423786fd08420f1c00c800709821b84013806a805300a4318802904aa001c2a8826d04ee11bc37e81ca8053036401283590ae10096003853c8033060418a400b8a6a18a2003c25502160064012804304aa002c003810b003200d40008269084209dc022804b08ee1b5c018400b800e002c085801901020004014812d007900fe22d82fb00dd00f6134827708ee10041e3846f0dd61bf42368421009202f403f805b007a19343778351016900f62108049007d00a6085801900020204005800704d2108413b804b08ee10041e386150052184a003c035007a001c28f86d6800f00f4005810b003200d40b5800104d209dc003846f08da04042e985d5008f07cc03e403d8016042c00c800104d2108413b804b08ee17143b185bc801709540858019000200d40058269084209dc025846f08ee1bf420083c70d4600b4271860e8017042c00c803502d60004210804b007a0f7c05d800b06fe14942e3403d806a1da40858019000209a413b846f0dfa0204210804b006a00f41de84e3005a1b842e7831f00f100f62df81ff0b8500d601e810b003200d412a804380021a6423b8401008500f6297803584aa042c00c800104d209dc23b840108de1bf4210804908da00f401a8215008e015a02dc07f01061a8c276806a80af042c03f808300be132c0354047878e02da01ec43d006b042c00c8001006a1d7423b8401007a010e1e38550807b042c00c800104d219542954035804a042c00c8035000209a43ae847708020f1c0574035806a04b4012818f0216006404080bd04aa00043ae842108ee012420083c7007a037c31e803f8a4a0e2c05a403d832e042c01a8161004a095400c80010eba11bc37e86a3005a11a403a839f069604040408421008a11dc20083c708e20f24217846d094e01240c780bd04d200f431e819d02860dfc31b80a9040e01dc067803f0c720ec416082c3022900f618f848d0c9100d6012810b00320954000875d084211dc025803188020f1c30740258216006400082690caa172200cc031004a00c400c82550086011c01e816101ce02c401a858f0b0e007c2b5809b00b500d6018803d0162039c0b080470086095401a801900ae007c030802301361242030c56500c2148202bc58900c2149a01ec035003200f402b87d70b0d015e2a1825508c61144223802304ed00f600c85790062082c0238043006a061412a8019008200f403184630c02007c2258057066609842b040638082152c00f83af0a82019c2a640578b22019c2b6403d808e010c01a801901ce00f402b854b0de2151a02bc043006a00c41058047030a006402084630c02007c22586eb00ae102c2b686f10ad1015e1a5837906ca1bbc0318590808f006429740358aa200660188019004b039c107401981d200c408580e7003200d402382f702c2015c10a80d7004901863ea871d0d31015e12a81850216010410a80570ef60d2c03083cb0122030424c40618d32178202bc255030a11b423784770dce1bf420086df00ae0fec2f4815d0b2d011e01a810b0062085406b8025006a042c0188043030a039c10a80d704aa011c03286df0122015e136808309d100d6136825504ee00c40738019006a0bdc0b0819b00ae095423786eb0c7611cc163834b0e4201cc316405784aa01042c985d100ae173c16182950db900d612a803100320224136827708de1bf423686e704da0854085818f00be0184013803508220fa426f804b09d50066085803101ae07940588019019a0322048c0410dfa107c22584a507f61e5c0a58090819b085401240c9830a095403286df008e085438480c58892112c37e8082808f019436f85c50996011a058c041013305843a940198062079412a820b0082085404c8019032202c424c84a307fe042c12a80c184da1b9c030808380d2020a058c4730e420b1c1a5840b0c5902662e785d309860262044c5d10b7a02242e540658dce11240e185e908c61712031c275029d006600c864b0e0a144a021c43d006300c4021852e80af17442ea80650b95010e13682550fa61724018c04300620954058805700c605ac3b483df01760dfc292801f0add018e031818f04d61ca2031c18f032e1e2428480df004609dc23b8401003e15ac148854080af065c3c4801f0a9d010e01880b10086018c02b4095803e15a2031c063014d015e021803101621da42a781ff0aad)) (q (ReplayFast.packedGroup 5 0x440148061006a01240c3825901660eec00b80230dee13842a4803d0086003c1cc82ef0696114c00684f48003039407580ed00aa0084002800102d600440638019014604f402680250052018400980348033034c08f82130daa010a00bc3110e11004e0118032802300440208020802303b407580690022004c12282610042065400b805d008a030c028801906e2120402b40198216098410a803f003208740924017802600840858261048a01a410a80ed01d603940b5816100b200fc06180190276005c01d4019844e076438781de802700840ca8069003206e400880ed01d6039402f820b001e089424a83650132004c01b8059010e005c038802b01aa002414c829b003900de068805d00a2007412481e9006e0adc0e3870680bf001400c806902e2017c112834b006a097c2a4802880bf00840ca810b042a03b4075821b090200fc0b5805d008a015e00280ed009a015c02f80230f8500fe002804d006a017c0118029015200fa00cc06901da03ac113802103620de400c401183760044010406980d203b4075826101020082034c00501da01340128029006a061c0d38449089601a412f80b30666082c01140818382000616e80010db901f6384804782c604042248047089501de39f812680af01f403c809d010211ec00280570dd60f8c076807680bf017c03e82e900fd01d604e815500e9027e04f815100c5000600082c48157000417c40a980021672053c0010ccd029600086648143000433c409f8002186204ec0010c21026e000857e812b000430e4091800218fa044c0010cf9020e000867e81030004320407f8002159a03ec0010aa901e6000862a80ef0004321407580021912039c0010bcd01be00085cc80db00042ef406b80021652033c0010b41019600085ac80c700042d34061800213f202fc0010b19016e000866880af00043234055800216a2027c0010bb90136000866e8093000433540438002196a01fc25f030a0fec06286e8807b0004338402180020082002c001000900e60008650806b00043394029800218d2013c257093900960008574800f05dc0f34001804a009c000826d04aa001c076803504ee00a431d403585d6001a014c19308da01a40558636804b009c0128516804f0364000c00701ca03b40138551000e0614175809f034e00a4228853d088e1d740004027800e03b401340298af612241108570804f1a242b0402581da001a011c26d017d00060858000803702940fd401983b20b5c0ef400b809e00e2003c023001600940138023003200a40f5806d0036001c01e8034800f095413680070bfa18ec31c83f905bd00f6003806d0316) (q (ReplayFast.packedGroup 4 0x3c00880050026007c0534013804e0132008c01f00f1003e006800b01de00a4008800f0ede027a007c011035e010a005c005006a002c016800100261e1c014400b8002002c02680ef000e00840148257001e052c0b5868d0079003e270854905de0d2c03b400b801e00a2003c005006a00a400380ef001e0132003c00700910026002801f00e5001e00080070086007c0274007802a00840008041002e1b2c00c8101001601740df8053010a001c00440178296004400980290022068c00b844a803302a400d8066802b008c0108001002a001400c820f0112024403680950136032c04140238042008c0028001004a013410780890fbe01b2011c021000a000407480230052058c04b8185041e069c0448083008e026a011c0010042008c012c20f0121008e0088013041e026c04a8065014209c4025816f0365006e0548074802b0084014808d009a001401a800f8fbe0036000804e8007000400182d1067a023c07480150036003a001c005000209f4055800f0006022c03d80b90061000e0028001001e02ac13e800d015a1a9400080b905aa000c0e6401d83fa00e200cc0930349005e130825f0dd60ccc15d824b005d004e0c3819100dd00460028034801f01ac00f8062801b09f405586c8800303b4026802501d6008402a80050002) (ReplayFast.packedGroup 2 0x16001400180a700020022001c00d0052002c00380050002000c00880ab05fa03bc03183bb0149000e010800f02c2002c0038215002603a40738093009a000c00e8042802700840078161001a00a400580050002004405582fd012e01fc03e805a802300a4003825709c1003e003800b001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12903 : (runProg 5 (evenMask 217) (s12903,get4 s12903 0) p12903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h39 h44 h64 h72 h76 h80 h88 h103 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u4 := (R (R (R (R (R Z6868 u44 44) u64 64) u68 68) u108 108) u128 128)
  have u6 := (R (R (R (R (R Z7021 u44 44) u64 64) u70 70) u108 108) u128 128)
  have u7 := (R (R (R (R (R Z7157 u44 44) u64 64) u71 71) u108 108) u128 128)
  have u40 := (R (R (R (R (R Z7802 u44 44) u64 64) u104 104) u108 108) u128 128)
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u5 := (R u7 (R u6 (R u1 Z195 1) 6) 7)
  have good : Claims4 f s12903 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u40 Z2047 40),Z3339,(R Z5606 u96 96)⟩,⟨Z930,(R u113 Z2511 113),Z3774,(R Z5856 u112 112)⟩,⟨(R u93 Z1281 93),Z2763,(R (R (R Z4631 u39 39) u103 103) u112 112),(R u93 Z1281 93)⟩,⟨(R u29 Z1501 29),Z3003,(R Z5295 u79 79),(R u29 Z1501 29)⟩⟩,⟨⟨(R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8),(R Z2183 u108 108),Z3460,(R Z5701 u112 112)⟩,⟨Z985,(R u113 Z2556 113),Z3877,(R (R Z7538 u64 64) u128 128)⟩,⟨Z1354,Z2802,(R Z5199 u79 79),Z1354⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z3035,(R (R Z5368 u96 96) u112 112),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩⟩,⟨⟨(R u76 Z501 76),(R u109 Z2313 109),Z3591,(R (R Z5738 u96 96) u112 112)⟩,⟨(R Z1065 u5 5),Z2645,Z4317,Z7618⟩,⟨Z1408,(R (R Z2887 u104 104) u128 128),(R Z5249 u79 79),Z1408⟩,⟨Z1761,(R (R Z3101 u108 108) u128 128),(R Z5449 u112 112),Z1761⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R u109 Z2360 109),Z3710,(R Z5802 u112 112)⟩,⟨(R (R Z1170 u24 24) u31 31),(R u49 Z2682 49),(R (R Z4482 u39 39) u103 103),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u76 Z1442 76),Z2978,(R (R (R Z5277 u39 39) u79 79) u103 103),(R u76 Z1442 76)⟩,⟨(R u45 Z1879 45),(R (R Z3259 u125 125) u128 128),Z5497,(R u45 Z1879 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z2089 45),Z3372,(R Z5638 u112 112)⟩,⟨Z934,(R u113 Z2519 113),Z3829,Z7216⟩,⟨(R u93 Z1293 93),Z2772,(R (R Z4646 u39 39) u103 103),(R u93 Z1293 93)⟩,⟨(R u29 Z1505 29),Z3009,(R Z5301 u79 79),(R u29 Z1505 29)⟩⟩,⟨⟨(R u1 Z414 1),Z2187,Z3488,(R (R (R Z5717 u39 39) u96 96) u103 103)⟩,⟨(R u4 Z997 4),(R u49 Z2586 49),Z3881,Z7552⟩,⟨Z1358,Z2822,(R Z5210 u79 79),Z1358⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3043,(R (R (R Z5392 u39 39) u103 103) u112 112),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩⟩,⟨⟨Z525,(R u109 Z2319 109),Z3614,(R Z5747 u96 96)⟩,⟨(R u6 Z1101 6),Z2651,Z4354,(R (R Z7713 u44 44) u108 108)⟩,⟨Z1412,(R Z2942 u125 125),(R Z5255 u79 79),Z1412⟩,⟨Z1800,(R (R Z3180 u61 61) u64 64),(R (R (R Z5456 u39 39) u96 96) u103 103),Z1800⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2383 45),Z3735,(R Z5810 u112 112)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R u113 Z2713 113),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u76 Z1453 76),Z2984,(R Z5281 u79 79),(R u76 Z1453 76)⟩,⟨(R u109 Z1917 109),Z3317,Z5506,(R u109 Z1917 109)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R u109 Z2121 109),Z3412,(R (R Z5658 u96 96) u112 112)⟩,⟨Z954,(R u49 Z2531 49),Z3860,(R (R Z7494 u44 44) u108 108)⟩,⟨Z1317,Z2780,Z4666,Z1317⟩,⟨(R u29 Z1509 29),Z3026,(R Z5312 u79 79),(R u29 Z1509 29)⟩⟩,⟨⟨(R u14 Z466 14),(R Z2236 u108 108),Z3531,(R (R (R Z5725 u39 39) u96 96) u103 103)⟩,⟨(R u4 Z1009 4),(R u113 Z2612 113),Z3947,(R (R Z7565 u64 64) u128 128)⟩,⟨Z1376,Z2840,(R (R Z5217 u79 79) u112 112),Z1376⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z3073 u44 44) u64 64),(R Z5409 u112 112),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u76 Z542 76),(R u45 Z2331 45),Z3618,(R (R (R Z5763 u39 39) u103 103) u112 112)⟩,⟨(R u88 Z1122 88),Z2671,Z4434,(R (R Z7726 u64 64) u128 128)⟩,⟨Z1418,Z2952,(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),Z1418⟩,⟨(R u40 (R u4 Z1825 4) 40),(R (R Z3206 u125 125) u128 128),(R Z5461 u96 96),(R u40 (R u4 Z1825 4) 40)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2395 45),Z3760,(R (R (R Z5829 u39 39) u103 103) u112 112)⟩,⟨(R (R u88 Z1249 88) u96 96),Z2737,(R (R Z4560 u39 39) u103 103),(R (R u88 Z1249 88) u96 96)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z2988,(R (R (R Z5285 u39 39) u79 79) u103 103),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u6 Z1943 6),Z3321,(R (R Z5537 u96 96) u112 112),(R u6 Z1943 6)⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8) u12 12),(R Z2159 u44 44),Z3452,(R Z5675 u112 112)⟩,⟨Z979,(R u113 Z2552 113),Z3873,Z7516⟩,⟨Z1327,Z2787,(R Z4705 u112 112),Z1327⟩,⟨(R u93 Z1535 93),Z3031,(R Z5335 u112 112),(R u93 Z1535 93)⟩⟩,⟨⟨(R u76 Z489 76),(R u45 Z2297 45),Z3566,(R (R (R Z5729 u39 39) u96 96) u103 103)⟩,⟨(R u88 Z1026 88),(R u113 Z2616 113),(R (R (R Z4223 u39 39) u79 79) u103 103),Z7585⟩,⟨(R Z1385 u31 31),(R (R Z2862 u24 24) u64 64),(R (R (R Z5227 u39 39) u79 79) u103 103),(R Z1385 u31 31)⟩,⟨Z1752,Z3087,(R Z5438 u112 112),Z1752⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R u45 (R u14 Z2336 14) 45),Z3665,(R (R Z5790 u39 39) u103 103)⟩,⟨(R u7 Z1160 7),Z2677,(R Z4450 u112 112),(R (R Z7758 u64 64) u128 128)⟩,⟨Z1426,Z2965,(R (R Z5265 u79 79) u96 96),Z1426⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z5473 u39 39) u103 103),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩⟩,⟨⟨Z896,(R u49 Z2505 49),Z3765,(R Z5838 u112 112)⟩,⟨(R u29 Z1261 29),Z2750,(R (R Z4622 u39 39) u103 103),(R u29 Z1261 29)⟩,⟨(R u93 Z1489 93),Z2992,(R (R (R Z5289 u39 39) u79 79) u103 103),(R u93 Z1489 93)⟩,⟨(R Z1975 u70 70),Z3331,(R Z5578 u112 112),(R Z1975 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u40 (R (R Z2054 u8 8) u39 39) 40),Z3351,(R Z5620 u112 112)⟩,⟨Z931,(R u113 Z2512 113),Z3794,(R Z5863 u112 112)⟩,⟨(R u93 Z1286 93),Z2768,(R (R Z4634 u39 39) u103 103),(R u93 Z1286 93)⟩,⟨(R u29 Z1502 29),Z3005,(R Z5296 u79 79),(R u29 Z1502 29)⟩⟩,⟨⟨(R (R (R u7 (R (R Z322 u3 3) u5 5) 7) u8 8) u39 39),(R Z2184 u108 108),Z3462,(R (R (R Z5709 u39 39) u96 96) u103 103)⟩,⟨Z988,(R u113 Z2557 113),Z3878,(R (R Z7546 u44 44) u108 108)⟩,⟨Z1355,Z2805,(R (R (R Z5200 u39 39) u79 79) u103 103),Z1355⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z3037,(R Z5377 u112 112),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R u109 Z2314 109),Z3595,(R (R Z5743 u96 96) u112 112)⟩,⟨(R u93 Z1076 93),Z2646,(R Z4325 u96 96),(R (R Z7622 u64 64) u128 128)⟩,⟨Z1409,(R u49 Z2908 49),(R (R (R Z5250 u39 39) u79 79) u103 103),Z1409⟩,⟨Z1762,(R Z3102 u108 108),Z5450,Z1762⟩⟩,⟨⟨Z830,(R u109 Z2361 109),Z3715,(R Z5807 u112 112)⟩,⟨(R Z1200 u71 71),(R u49 Z2688 49),Z4486,(R Z1200 u71 71)⟩,⟨Z1443,Z2979,(R Z5278 u79 79),Z1443⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z3260 u125 125) u128 128),(R Z5499 u112 112),(R (R Z1894 u5 5) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z2110 109),Z3382,(R Z5644 u112 112)⟩,⟨Z936,(R u113 Z2521 113),Z3830,(R (R Z7275 u44 44) u108 108)⟩,⟨Z1307,Z2774,(R Z4653 u112 112),Z1307⟩,⟨(R u29 (R u14 Z1506 14) 29),Z3011,(R (R Z5303 u79 79) u112 112),(R u29 (R u14 Z1506 14) 29)⟩⟩,⟨⟨(R Z455 u77 77),(R Z2188 u108 108),Z3512,(R (R Z5720 u96 96) u112 112)⟩,⟨(R u4 Z999 4),(R u113 Z2602 113),Z3885,Z7557⟩,⟨Z1359,Z2828,(R (R Z5211 u79 79) u96 96),Z1359⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3044,(R (R Z5395 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨Z531,(R u109 Z2322 109),Z3615,(R Z5748 u96 96)⟩,⟨(R u6 Z1105 6),Z2659,Z4361,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1413,Z2946,(R Z5256 u79 79),Z1413⟩,⟨(R Z1814 u103 103),(R (R Z3181 u61 61) u64 64),(R Z5458 u96 96),(R Z1814 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2385 45),Z3756,(R (R (R Z5818 u39 39) u103 103) u112 112)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R u113 Z2719 113),(R Z4529 u96 96),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u76 Z1455 76),Z2985,(R Z5282 u79 79),(R u76 Z1455 76)⟩,⟨Z1924,Z3318,(R Z5516 u112 112),Z1924⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u109 Z2122 109),Z3417,(R Z5661 u96 96)⟩,⟨Z967,(R u113 Z2549 113),Z3861,Z7495⟩,⟨Z1321,Z2783,Z4686,Z1321⟩,⟨(R u29 (R u14 Z1510 14) 29),Z3028,(R Z5316 u96 96),(R u29 (R u14 Z1510 14) 29)⟩⟩,⟨⟨(R u14 Z478 14),(R Z2238 u108 108),Z3536,(R (R (R Z5726 u39 39) u96 96) u103 103)⟩,⟨(R Z1011 u24 24),(R u113 Z2613 113),(R Z4202 u79 79),(R (R Z7581 u44 44) u108 108)⟩,⟨(R Z1381 u31 31),Z2841,(R Z5218 u79 79),(R Z1381 u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z3075 u44 44) u64 64),(R Z5410 u112 112),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u76 Z546 76),(R u45 Z2332 45),Z3619,(R Z5779 u112 112)⟩,⟨(R u88 Z1134 88),Z2672,(R (R Z4438 u39 39) u103 103),(R (R Z7731 u64 64) u128 128)⟩,⟨Z1420,Z2958,(R (R Z5261 u79 79) u96 96),Z1420⟩,⟨(R u40 (R u4 Z1831 4) 40),(R (R Z3207 u125 125) u128 128),(R Z5462 u96 96),(R u40 (R u4 Z1831 4) 40)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2398 45),Z3762,(R (R (R Z5830 u39 39) u103 103) u112 112)⟩,⟨Z1254,Z2743,(R (R Z4589 u39 39) u103 103),Z1254⟩,⟨(R u93 Z1484 93),Z2989,(R (R (R Z5286 u39 39) u79 79) u103 103),(R u93 Z1484 93)⟩,⟨(R (R Z1972 u70 70) u104 104),Z3323,(R (R (R Z5561 u39 39) u103 103) u112 112),(R (R Z1972 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z163 u2 2) u3 3) 4) u8 8) u12 12),Z2170,Z3454,(R (R (R Z5682 u39 39) u103 103) u112 112)⟩,⟨Z980,(R u113 Z2553 113),Z3874,Z7517⟩,⟨Z1328,Z2791,Z4722,Z1328⟩,⟨(R u93 Z1590 93),Z3032,(R Z5347 u112 112),(R u93 Z1590 93)⟩⟩,⟨⟨Z495,(R u45 Z2298 45),Z3572,(R (R (R Z5730 u39 39) u96 96) u103 103)⟩,⟨(R u88 Z1033 88),(R u113 Z2617 113),(R Z4226 u79 79),(R (R Z7587 u64 64) u128 128)⟩,⟨Z1394,Z2867,(R (R Z5230 u79 79) u112 112),Z1394⟩,⟨Z1753,Z3093,Z5441,Z1753⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R u45 Z2337 45),Z3691,(R (R (R Z5791 u39 39) u103 103) u112 112)⟩,⟨Z1161,Z2678,Z4458,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1428,Z2973,(R (R Z5266 u79 79) u96 96),Z1428⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z5476 u112 112),(R (R Z1868 u68 68) u108 108)⟩⟩,⟨⟨Z898,(R u113 Z2506 113),Z3769,(R Z5844 u112 112)⟩,⟨(R u29 Z1266 29),Z2752,(R (R Z4626 u39 39) u103 103),(R u29 Z1266 29)⟩,⟨(R u93 Z1490 93),Z2996,(R (R (R Z5290 u39 39) u79 79) u103 103),(R u93 Z1490 93)⟩,⟨(R (R Z1976 u70 70) u104 104),Z3333,(R Z5593 u112 112),(R (R Z1976 u70 70) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u40 (R Z2056 u8 8) 40),Z3352,(R (R (R Z5627 u39 39) u103 103) u112 112)⟩,⟨Z932,(R u113 Z2514 113),Z3801,(R Z5864 u112 112)⟩,⟨(R u93 Z1287 93),Z2769,(R (R Z4641 u39 39) u103 103),(R u93 Z1287 93)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z3006,(R Z5299 u79 79),(R u29 (R u14 Z1503 14) 29)⟩⟩,⟨⟨(R (R (R u7 (R (R Z323 u3 3) u5 5) 7) u8 8) u39 39),(R Z2185 u108 108),Z3463,(R (R Z5712 u96 96) u112 112)⟩,⟨Z989,(R u113 Z2558 113),Z3879,(R (R Z7547 u44 44) u108 108)⟩,⟨Z1356,Z2815,(R Z5205 u79 79),Z1356⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3038,(R (R Z5382 u39 39) u103 103),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨Z512,(R u109 Z2315 109),Z3596,(R (R Z5744 u96 96) u112 112)⟩,⟨(R u93 Z1083 93),Z2647,(R (R Z4338 u39 39) u103 103),(R (R Z7626 u64 64) u128 128)⟩,⟨Z1410,(R Z2916 u61 61),(R (R Z5253 u79 79) u112 112),Z1410⟩,⟨Z1763,(R (R Z3103 u108 108) u128 128),Z5452,Z1763⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2363 109),Z3716,(R Z5808 u112 112)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z2705 u61 61),Z4506,(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u76 Z1447 76),Z2982,(R Z5279 u79 79),(R u76 Z1447 76)⟩,⟨(R u109 Z1905 109),(R (R Z3261 u125 125) u128 128),(R Z5500 u112 112),(R u109 Z1905 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 Z2115 109),Z3384,(R Z5645 u112 112)⟩,⟨Z941,(R u49 Z2525 49),Z3835,(R (R Z7291 u64 64) u128 128)⟩,⟨Z1309,Z2777,(R Z4654 u112 112),Z1309⟩,⟨(R u29 Z1507 29),Z3016,(R (R Z5305 u79 79) u112 112),(R u29 Z1507 29)⟩⟩,⟨⟨Z459,Z2205,Z3521,(R Z5721 u96 96)⟩,⟨(R u4 Z1003 4),(R u113 Z2603 113),Z3886,(R (R Z7560 u64 64) u128 128)⟩,⟨Z1360,Z2831,(R Z5213 u79 79),Z1360⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3046,(R Z5398 u112 112),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R (R Z536 u3 3) u12 12),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3616,(R Z5752 u96 96)⟩,⟨(R u6 Z1114 6),Z2662,(R (R Z4390 u39 39) u103 103),Z7718⟩,⟨Z1414,Z2947,(R Z5257 u79 79),Z1414⟩,⟨(R Z1817 u103 103),(R (R Z3182 u61 61) u64 64),(R (R Z5459 u96 96) u112 112),(R Z1817 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2386 45),Z3758,(R (R (R Z5823 u39 39) u103 103) u112 112)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R Z2731 u125 125),(R Z4545 u96 96),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R Z1461 u96 96),Z2986,(R Z5283 u79 79),(R Z1461 u96 96)⟩,⟨(R u40 (R u6 Z1937 6) 40),Z3319,(R Z5527 u112 112),(R u40 (R u6 Z1937 6) 40)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2136,Z3427,(R Z5662 u96 96)⟩,⟨Z970,(R u113 Z2550 113),Z3866,Z7496⟩,⟨Z1322,Z2784,(R Z4693 u112 112),Z1322⟩,⟨(R u93 Z1531 93),Z3029,(R Z5322 u112 112),(R u93 Z1531 93)⟩⟩,⟨⟨(R (R Z483 u2 2) u12 12),(R Z2239 u108 108),Z3559,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112)⟩,⟨(R u88 Z1016 88),(R u113 Z2614 113),(R Z4217 u79 79),Z7582⟩,⟨(R Z1382 u31 31),(R u40 Z2843 40),(R Z5219 u79 79),(R Z1382 u31 31)⟩,⟨(R Z1735 u2 2),(R (R Z3077 u44 44) u64 64),(R Z5426 u112 112),(R Z1735 u2 2)⟩⟩,⟨⟨(R u76 Z547 76),(R u45 (R u14 Z2333 14) 45),Z3620,(R Z5780 u112 112)⟩,⟨(R Z1146 u70 70),Z2674,Z4442,(R (R Z7749 u44 44) u108 108)⟩,⟨Z1422,Z2959,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1422⟩,⟨(R u40 (R u4 Z1837 4) 40),(R (R Z3208 u125 125) u128 128),(R Z5463 u96 96),(R u40 (R u4 Z1837 4) 40)⟩⟩,⟨⟨Z883,(R u109 Z2420 109),Z3763,(R (R (R Z5831 u39 39) u103 103) u112 112)⟩,⟨(R u29 Z1255 29),Z2748,(R (R Z4590 u39 39) u103 103),(R u29 Z1255 29)⟩,⟨(R u93 Z1485 93),Z2990,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),(R u93 Z1485 93)⟩,⟨(R (R Z1973 u70 70) u104 104),Z3325,(R Z5567 u112 112),(R (R Z1973 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),Z2179,Z3456,(R Z5688 u112 112)⟩,⟨Z983,(R u113 Z2554 113),Z3875,(R (R Z7521 u64 64) u128 128)⟩,⟨Z1330,Z2794,(R Z5196 u79 79),Z1330⟩,⟨(R u93 Z1592 93),Z3033,(R Z5358 u112 112),(R u93 Z1592 93)⟩⟩,⟨⟨(R u76 Z499 76),(R u45 Z2302 45),Z3575,(R (R (R Z5731 u39 39) u96 96) u103 103)⟩,⟨(R u29 Z1044 29),Z2628,(R Z4246 u79 79),(R (R Z7612 u44 44) u108 108)⟩,⟨Z1395,(R u88 Z2873 88),(R (R (R Z5239 u39 39) u79 79) u103 103),Z1395⟩,⟨Z1755,(R (R Z3099 u108 108) u128 128),(R Z5443 u96 96),Z1755⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R u45 (R u14 Z2338 14) 45),Z3696,(R (R Z5794 u39 39) u103 103)⟩,⟨(R u7 Z1164 7),Z2679,Z4462,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1431,Z2975,(R (R Z5267 u79 79) u96 96),Z1431⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z5483 u39 39) u103 103) u112 112),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩⟩,⟨⟨(R Z908 u2 2),(R u113 Z2507 113),Z3771,(R Z5845 u112 112)⟩,⟨(R u29 Z1267 29),Z2754,(R (R (R Z4629 u39 39) u103 103) u112 112),(R u29 Z1267 29)⟩,⟨(R u93 Z1493 93),Z2997,(R (R (R Z5291 u39 39) u79 79) u103 103),(R u93 Z1493 93)⟩,⟨(R u40 Z2042 40),Z3335,(R (R (R Z5600 u39 39) u96 96) u103 103),(R u40 Z2042 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u45 Z2084 45),Z3359,(R Z5633 u112 112)⟩,⟨Z933,(R u113 Z2517 113),Z3823,(R (R Z7214 u64 64) u128 128)⟩,⟨(R u93 Z1292 93),Z2771,(R (R Z4642 u39 39) u103 103),(R u93 Z1292 93)⟩,⟨(R u29 Z1504 29),Z3008,(R Z5300 u79 79),(R u29 Z1504 29)⟩⟩,⟨⟨(R u1 Z408 1),(R Z2186 u108 108),Z3465,(R Z5715 u96 96)⟩,⟨(R u4 Z992 4),(R u49 Z2576 49),Z3880,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1357,Z2818,(R Z5206 u79 79),Z1357⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3042,(R Z5385 u112 112),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩⟩,⟨⟨Z524,(R u109 Z2318 109),Z3613,(R (R Z5745 u96 96) u112 112)⟩,⟨Z1095,Z2648,(R Z4349 u112 112),(R (R Z7629 u64 64) u128 128)⟩,⟨Z1411,(R u113 Z2921 113),(R Z5254 u79 79),Z1411⟩,⟨Z1799,(R (R Z3104 u108 108) u128 128),Z5453,Z1799⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z2382,Z3719,(R Z5809 u112 112)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R u113 Z2708 113),(R (R (R Z4521 u39 39) u96 96) u103 103),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u76 Z1449 76),Z2983,(R (R Z5280 u79 79) u112 112),(R u76 Z1449 76)⟩,⟨(R u109 Z1906 109),(R Z3263 u125 125),(R Z5501 u112 112),(R u109 Z1906 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z2116 109),Z3385,(R (R (R Z5655 u39 39) u96 96) u103 103)⟩,⟨Z943,(R u49 Z2527 49),Z3854,Z7490⟩,⟨Z1316,Z2778,Z4662,Z1316⟩,⟨(R u29 (R u14 Z1508 14) 29),Z3018,(R Z5310 u79 79),(R u29 (R u14 Z1508 14) 29)⟩⟩,⟨⟨(R u14 Z465 14),(R Z2212 u44 44),Z3528,(R Z5724 u96 96)⟩,⟨(R u4 Z1005 4),(R u113 Z2604 113),(R (R Z3943 u39 39) u103 103),(R (R Z7563 u64 64) u128 128)⟩,⟨Z1370,(R Z2836 u103 103),(R (R (R Z5214 u39 39) u79 79) u103 103),Z1370⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3056,(R Z5408 u112 112),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u76 Z541 76),(R u45 Z2330 45),Z3617,(R Z5756 u112 112)⟩,⟨(R Z1117 u24 24),Z2668,(R Z4401 u112 112),(R (R Z7722 u64 64) u128 128)⟩,⟨Z1417,Z2949,(R (R Z5259 u79 79) u96 96),Z1417⟩,⟨(R u40 Z1819 40),(R (R Z3205 u125 125) u128 128),(R Z5460 u96 96),(R u40 Z1819 40)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2394 45),Z3759,(R (R (R Z5828 u39 39) u103 103) u112 112)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z2734,(R (R Z4558 u39 39) u103 103),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u29 Z1477 29),Z2987,(R Z5284 u79 79),(R u29 Z1477 29)⟩,⟨(R u40 (R u6 Z1940 6) 40),Z3320,(R (R (R Z5534 u39 39) u96 96) u103 103),(R u40 (R u6 Z1940 6) 40)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z2157 u44 44),Z3451,(R (R Z5672 u39 39) u103 103)⟩,⟨Z971,(R u113 Z2551 113),Z3868,(R (R Z7500 u64 64) u128 128)⟩,⟨Z1323,Z2786,(R Z4702 u112 112),Z1323⟩,⟨(R u93 Z1533 93),Z3030,Z5325,(R u93 Z1533 93)⟩⟩,⟨⟨(R u76 Z488 76),(R Z2240 u108 108),Z3564,(R (R (R Z5728 u39 39) u96 96) u103 103)⟩,⟨(R u88 Z1022 88),(R u113 Z2615 113),(R (R (R Z4222 u39 39) u79 79) u103 103),Z7583⟩,⟨(R Z1383 u31 31),(R u40 Z2846 40),(R Z5220 u79 79),(R Z1383 u31 31)⟩,⟨Z1749,(R (R Z3078 u44 44) u64 64),(R Z5432 u96 96),Z1749⟩⟩,⟨⟨(R u76 Z548 76),(R u45 Z2335 45),Z3633,(R Z5781 u112 112)⟩,⟨Z1148,Z2676,Z4446,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1424,Z2962,(R (R Z5264 u79 79) u96 96),Z1424⟩,⟨Z1847,(R Z3209 u125 125),(R Z5468 u112 112),Z1847⟩⟩,⟨⟨Z894,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764,(R (R Z5837 u39 39) u103 103)⟩,⟨(R u29 Z1260 29),Z2749,(R (R Z4621 u39 39) u103 103),(R u29 Z1260 29)⟩,⟨(R u93 Z1486 93),Z2991,(R (R (R Z5288 u39 39) u79 79) u103 103),(R u93 Z1486 93)⟩,⟨(R (R Z1974 u70 70) u104 104),Z3327,(R Z5577 u112 112),(R (R Z1974 u70 70) u104 104)⟩⟩⟩,⟨⟨⟨(R u14 (R u6 Z267 6) 14),Z2182,Z3458,(R Z5699 u112 112)⟩,⟨Z984,(R u113 Z2555 113),Z3876,(R (R Z7530 u64 64) u128 128)⟩,⟨Z1348,Z2796,(R (R Z5197 u79 79) u96 96),Z1348⟩,⟨(R u93 Z1594 93),Z3034,(R (R (R Z5365 u39 39) u96 96) u103 103),(R u93 Z1594 93)⟩⟩,⟨⟨(R u76 Z500 76),(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3589,(R (R Z5733 u96 96) u112 112)⟩,⟨(R u29 Z1057 29),Z2644,(R (R Z4282 u39 39) u103 103),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128)⟩,⟨Z1407,(R u88 Z2879 88),(R (R Z5247 u79 79) u96 96),Z1407⟩,⟨Z1756,(R Z3100 u128 128),Z5445,Z1756⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R u45 (R u14 Z2339 14) 45),Z3708,(R (R Z5795 u39 39) u103 103)⟩,⟨(R u7 Z1167 7),Z2680,(R Z4469 u96 96),(R u7 Z1167 7)⟩,⟨Z1441,Z2976,(R (R (R Z5269 u39 39) u79 79) u103 103),Z1441⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z3258 u125 125) u128 128),(R Z5489 u112 112),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩⟩,⟨⟨Z926,(R u113 Z2510 113),Z3773,(R Z5846 u112 112)⟩,⟨Z1278,Z2762,(R (R (R Z4630 u39 39) u103 103) u112 112),Z1278⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z2999,(R (R Z5293 u79 79) u112 112),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u40 Z2044 40),Z3337,(R (R Z5603 u96 96) u112 112),(R u40 Z2044 40)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12903 ok12903)
