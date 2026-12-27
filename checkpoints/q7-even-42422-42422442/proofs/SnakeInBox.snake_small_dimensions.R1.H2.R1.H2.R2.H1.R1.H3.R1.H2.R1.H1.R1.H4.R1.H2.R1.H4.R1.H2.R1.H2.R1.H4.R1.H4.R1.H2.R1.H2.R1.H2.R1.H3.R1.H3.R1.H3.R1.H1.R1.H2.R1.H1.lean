import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s39992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 9445525689442251440164) (lf 90117)) (node (lf 1368103) (lf 810737553593761820) (lf 1368103) (lf 1368103)) (node (lf 4094074925) (lf 954846691403137048) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403))) (node (node (lf 83572078723204) (lf 3326247) (lf 8707800048277673082928) (lf 83572078723204)) (node (lf 130304007577771) (lf 98966986162228) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681115943860034904130) (lf 8265060173910305767468) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 1062957274601717828) (lf 1892547) (lf 1892547))) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 140753327095916) (lf 83418980732527781374738436)) (node (lf 12886352044) (lf 94568469331996) (lf 12886352044) (lf 12886352044)) (node (lf 1679563) (lf 1008916275210747976) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 10940039198) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206729) (lf 828747553117241358) (lf 15101206729) (lf 15101206729)) (node (lf 7852564533) (lf 7305649324896429572116) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 141304291655872) (lf 114360215797796) (lf 1335443)) (node (lf 8486322024707295297670) (lf 810737553727979550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523358271) (lf 9371729701549977747484) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 1130538757541249062) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932939) (lf 3359031) (lf 9445615772429915291704) (lf 42333143932939)) (node (lf 1433647) (lf 105564055928896) (lf 1433647) (lf 1433647)) (node (lf 8412670170696942895236) (lf 1144009971320356910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 16846028880) (lf 7852564517) (lf 7852564517))) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638464533) (lf 105563719991326) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827885064449117683724) (lf 792718755695558664) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 108860778528776) (lf 1957999) (lf 1957999))) (node (node (lf 85837127663780156267462668) (lf 12885450816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543159) (lf 117661971955796) (lf 4362543159) (lf 4362543159)) (node (lf 12544200348022960848916) (lf 792718756500865044) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 9002803832771928522790) (lf 11074117765)) (node (lf 7046733833) (lf 1144001175226966046) (lf 7046733833) (lf 7046733833)) (node (lf 17114325151) (lf 774706004842872862) (lf 17114325151) (lf 17114325151)) (node (lf 17114603743) (lf 1130533260654116912) (lf 17114603743) (lf 17114603743))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 97318524510351) (lf 963886874261880899) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535120453701) (lf 1144013269855240244) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 17181925504) (lf 7047274567) (lf 7047274567))) (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707800064226900869260) (lf 1130534357481406472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946225) (lf 8560036924712169029644) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 999903581552459918) (lf 15033172035) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12416622745) (lf 702645112269930520) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 882790749182656534) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248985321) (lf 8707655918795945803798) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 140748629475366) (lf 9597689991)) (node (lf 1417261) (lf 107213927350316) (lf 1417261) (lf 1417261)) (node (lf 1153027620231151800) (lf 963857189192777758) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668572) (lf 1130531062167699512) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1543675923) (lf 3391821) (lf 140750776959046) (lf 1543675923)) (node (lf 1450033) (lf 139651063988336) (lf 1450033) (lf 1450033)) (node (lf 128107132035271) (lf 1008906379606097974) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 82472499068936) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 3506557) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 112162266251316) (lf 65424633258023) (lf 65424633258023)) (node (lf 1071978771065159878) (lf 936833944040112140) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 111225898279995991999184944) (lf 6051198666989325418510) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1351843) (lf 819744752580083736) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 810731503327019032) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 11007123492) (lf 761883) (lf 761883)) (node (lf 1711438234930348092) (lf 6494001601647080685604) (lf 1711438234930348092) (lf 1711438234930348092))))) (node (node (node (node (lf 1106053) (lf 8658083905) (lf 8707691955289546227748) (lf 1106053)) (node (lf 3691307015) (lf 864776894858919964) (lf 3691307015) (lf 3691307015)) (node (lf 499757) (lf 6346391615862070296604) (lf 499757) (lf 499757)) (node (lf 9224371956932425629850) (lf 1130517866820010022) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 109961364447366) (lf 3440941) (lf 135251742343216) (lf 109961364447366)) (node (lf 130304007577765) (lf 954863187500105782) (lf 130304007577765) (lf 130304007577765)) (node (lf 97926681115943859833552900) (lf 1008900882047959084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1130537660042870852) (lf 1925283) (lf 1925283))) (node (node (lf 99516339626131) (lf 3391835) (lf 9445831973799331790956) (lf 99516339626131)) (node (lf 12148170899) (lf 105563585773596) (lf 12148170899) (lf 12148170899)) (node (lf 1663115) (lf 1008918474234003532) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 96766150443016) (lf 7584194637) (lf 7584194637))) (node (node (lf 828746454143238280) (lf 11543273516) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167571) (lf 10403037198) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 6789149498030877360148) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 872488965) (lf 3219847) (lf 134151425392676) (lf 872488965)) (node (lf 7046750245) (lf 864780749256523806) (lf 7046750245) (lf 7046750245)) (node (lf 4228243487) (lf 9371765730346996776988) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1130504673351368752) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797121270128132100) (lf 3506487) (lf 114361557975096) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 1144021520621748288) (lf 26941189316623) (lf 26941189316623)) (node (lf 47833655336967) (lf 819754095744565300) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241477) (lf 1130537660848177232) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 3228009) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93089501971846011145191444) (lf 117658348077086) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724082885) (lf 882790748243132424) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503521126143666995246) (lf 127552476479496) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 990878240020267148) (lf 13423370312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 123159664394326) (lf 35737953542169) (lf 35737953542169)) (node (lf 117112149942421) (lf 1130512368053829652) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783927) (lf 140747421515796) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221798021) (lf 3244301) (lf 8707691956389057855526) (lf 13221798021)) (node (lf 7046897673) (lf 819749701120606252) (lf 7046897673) (lf 7046897673)) (node (lf 8657575993) (lf 783713204097630238) (lf 8657575993) (lf 8657575993)) (node (lf 14967038111) (lf 1107982275759226928) (lf 14967038111) (lf 14967038111))) (node (node (lf 1215988393071165446) (lf 3227973) (lf 127556503011396) (lf 1215988393071165446)) (node (lf 131404458762415) (lf 1144030862041055299) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535120453641) (lf 8265006136212335362102) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1130534363923857512) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834823) (lf 3277173) (lf 100615582834823) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 100067235512366) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027415751) (lf 698139315498287116) (lf 14027415751) (lf 14027415751)) (node (lf 70926084202577) (lf 8707691942095406694412) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6509813789) (lf 1597552) (lf 6509813789) (lf 6509813789)) (node (lf 499755) (lf 7379409281792660979736) (lf 499755) (lf 499755)) (node (lf 12618104419007622332438) (lf 1044920335768289302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753999134952) (lf 101165136543766) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 9445804913718660546598) (lf 10134610055)) (node (lf 26941055082509) (lf 864786796906020910) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1130537659237564472) (lf 843877) (lf 843877))) (node (node (lf 14161191059) (lf 3178833) (lf 135253889826896) (lf 14161191059)) (node (lf 4362477615) (lf 95667712540696) (lf 4362477615) (lf 4362477615)) (node (lf 114912455598217) (lf 7822338327135587500096) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 6789140484234552836104) (lf 7584161865) (lf 7584161865))) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407855638) (lf 12080513076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1071978771065127054) (lf 1130531059214909452) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1990771) (lf 9445561706144642564110) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 918817891968114712) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 7379562404179991855128) (lf 1466539) (lf 1466539)) (node (lf 679963) (lf 1062939682415673380) (lf 679963) (lf 679963)) (node (lf 70927023792239) (lf 91270471270436) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1597573) (lf 8657969249) (lf 7305793448880598712356) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 954870333855924252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559197) (lf 711654510547943452) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 1130531060959739942) (lf 794717) (lf 794717))) (node (node (lf 9597722763) (lf 3440943) (lf 8781713125362212110384) (lf 9597722763)) (node (lf 130303739076749) (lf 1144014369366499382) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111478853765) (lf 9371765740242601426990) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1044943975603830854) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117108525703317) (lf 3318163) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308920467) (lf 117658213859356) (lf 16308920467) (lf 16308920467)) (node (lf 42336231399437) (lf 1144037459111051360) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 9445525674049088651272) (lf 7315497005) (lf 7315497005))) (node (node (lf 253979) (lf 13087653934) (lf 253979) (lf 253979)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 1130533258372415502) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 8707655917696434176020) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 8781695104366632828964) (lf 4630618117)) (node (lf 3825524745) (lf 954852741804097566) (lf 3825524745) (lf 3825524745)) (node (lf 12953575599) (lf 900805694897848348) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 1130512369932877872) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3391803) (lf 134152767569976) (lf 95118293049477)) (node (lf 61026049810447) (lf 109964249923656) (lf 61026049810447) (lf 61026049810447)) (node (lf 15503794375) (lf 7527172400960118521908) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 16846258284) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836387863) (lf 3195245) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 130306155323589) (lf 9127026696) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 135249057988616) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 139653010145376) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704470204565) (lf 1044920335634071572) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310192311) (lf 7305649325995941199894) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 9002893904764476096550) (lf 1543577607)) (node (lf 3154468875) (lf 900827139401121836) (lf 3154468875) (lf 3154468875)) (node (lf 141300197744825) (lf 9371765731446508404766) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297))) (node (node (lf 10671480971) (lf 3227975) (lf 135253084520516) (lf 10671480971)) (node (lf 131404458746023) (lf 117660831318102) (lf 131404458746023) (lf 131404458746023)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 116559910174766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040730823) (lf 1130494775330652172) (lf 16040730823) (lf 16040730823)) (node (lf 62129722695761) (lf 7674737324360576057356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 4362313753) (lf 17047249022) (lf 4362313753) (lf 4362313753)) (node (lf 417835) (lf 774702706307989528) (lf 417835) (lf 417835)) (node (lf 135804116066455) (lf 747687708499165220) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753999036600) (lf 107762206408726) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 13355901063) (lf 3244321) (lf 8707691961886615994416) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 1008901984982138926) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1614019) (lf 7527136367765052981292) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1130512371275055172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3375445) (lf 129757942218856) (lf 1220629)) (node (lf 7583703085) (lf 109961363914776) (lf 7583703085) (lf 7583703085)) (node (lf 936859236700815496) (lf 9371900858127027437632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 8781388844198808289288) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 31337759301641) (lf 3539327) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107957927) (lf 112162400469046) (lf 101717107957927) (lf 101717107957927)) (node (lf 62127843418185) (lf 1130534357749841932) (lf 62127843418185) (lf 62127843418185)) (node (lf 16443662515) (lf 127552879132686) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 89620399128600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056363) (lf 9371810764144247308312) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1130537657895387172) (lf 1810635) (lf 1810635)) (node (lf 14093889002892771967038) (lf 9445480653445977653284) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 1597575) (lf 17249067233) (lf 108862657576996) (lf 1597575)) (node (lf 819750800901554310) (lf 85769423708188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564735) (lf 774704905331245084) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3424565) (lf 9445840948013237714992) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 963875879145463872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 125908377182341) (lf 900815590502498350) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626117) (lf 3514795) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864371) (lf 94568603549726) (lf 64325255864371) (lf 64325255864371)) (node (lf 59928820162573) (lf 738675560167014408) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 9445561702846107680776) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269907) (lf 12215148598) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 117661435084876) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 1130493676355878932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 8707691946493453205524) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 9445831934216913190948) (lf 10000343173)) (node (lf 3288637449) (lf 1008913529518686238) (lf 3288637449) (lf 3288637449)) (node (lf 12819292319) (lf 963856089681149980) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 1044931880975925296) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3350935) (lf 9445777902016500924472) (lf 774704907278172292)) (node (lf 91277957880799342247591950) (lf 112161125695564) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15503909063) (lf 8265096207105371308084) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 16846323828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702322573461) (lf 109962706092076) (lf 134702322573461) (lf 134702322573461)) (node (lf 130305886822541) (lf 1130531058946473992) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 8707529812508821061644) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 105014031999119) (lf 14362001475) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953526455) (lf 6641530511643681980440) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 738675561106538518) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896633) (lf 8560036930209727168534) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617368583) (lf 3391763) (lf 127554489745446) (lf 2617368583)) (node (lf 15772000427) (lf 963864889196724268) (lf 15772000427) (lf 15772000427)) (node (lf 141300197728433) (lf 7822338308443889827870) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490641) (lf 936849887965347896) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11745222791) (lf 3375433) (lf 127556637229126) (lf 11745222791)) (node (lf 8781442908838841073806) (lf 123158389456992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12101532530700077023240) (lf 918834387058524214) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911047) (lf 6789068426640514777096) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508531) (lf 139649654702126) (lf 65424767508531) (lf 65424767508531)) (node (lf 13624729743) (lf 882790748511567884) (lf 13624729743) (lf 13624729743)) (node (lf 70926084153393) (lf 129751768203276) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1297089473536032792) (lf 774708756306296856) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548467) (lf 6715425574329711493144) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 1130504672546062372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056427) (lf 127553416003606) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4899151881) (lf 3326245) (lf 8707746005082144538672) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 864790095440904244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 46731190542357) (lf 3539285) (lf 140753058660456) (lf 46731190542357)) (node (lf 105564995961004) (lf 123155503644696) (lf 105564995961004) (lf 105564995961004)) (node (lf 1044949476249731208) (lf 9371954901322555981888) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 6789149491433807593480) (lf 15906726091) (lf 15906726091))) (node (node (lf 3825410057) (lf 13087473688) (lf 3825410057) (lf 3825410057)) (node (lf 135802505339063) (lf 12214730806) (lf 135802505339063) (lf 135802505339063)) (node (lf 1513271052884082760) (lf 747682759824424974) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9224480056519836713138) (lf 82473304375316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682631049378) (lf 878288799225069596) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575925) (lf 9371846792941266337816) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130500274633703462) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 8560081973902582349860) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 286725) (lf 2105473) (lf 7305739405685070168100) (lf 286725)) (node (lf 3691372583) (lf 810733699330375708) (lf 3691372583) (lf 3691372583)) (node (lf 4094074909) (lf 9371900836136794882072) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 891803996086911014) (lf 1728667) (lf 1728667))) (node (node (lf 900803497552822404) (lf 3244331) (lf 127555160834096) (lf 900803497552822404)) (node (lf 95119232770189) (lf 1144013272338382900) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926090784102505085681668) (lf 918828889500385324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515))) (node (node (lf 86321931657363) (lf 3490135) (lf 140753461313646) (lf 86321931657363)) (node (lf 1466419) (lf 95667980976156) (lf 1466419) (lf 1466419)) (node (lf 15772262603) (lf 9371954905720602493000) (lf 15772262603) (lf 15772262603)) (node (lf 7584194667) (lf 9002758780282980319240) (lf 7584194667) (lf 7584194667))) (node (node (lf 828746454143238280) (lf 10603749406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418983) (lf 117660629778496) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556937) (lf 882790748645785614) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3162371) (lf 127554355527716) (lf 1597587)) (node (lf 3288653861) (lf 810734798842003486) (lf 3288653861) (lf 3288653861)) (node (lf 4228309039) (lf 7379508363183486566428) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1153012774474874918) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932933) (lf 3408183) (lf 108863999754296) (lf 42333143932933)) (node (lf 26941189349415) (lf 105560633008192) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172895966150788) (lf 7084369478396991160372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1044949473161969744) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822122132367603810436) (lf 3342691) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64325255864357) (lf 109961766567966) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947084) (lf 1130500272620437512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574827) (lf 114358336749576) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 103914386137229) (lf 13087801408) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558553) (lf 123159530176596) (lf 35737953558553) (lf 35737953558553)) (node (lf 12544308438262509879316) (lf 828747553519894548) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880247) (lf 127553281785876) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221601413) (lf 3227913) (lf 9445525690541763067942) (lf 13221601413)) (node (lf 3825606665) (lf 783720904101576748) (lf 3825606665) (lf 3825606665)) (node (lf 9371810785588483047582) (lf 6715398556030482104350) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321375) (lf 1071953478740197424) (lf 15101321375) (lf 15101321375))) (node (node (lf 918828892453707908) (lf 3547567) (lf 108864805060676) (lf 918828892453707908)) (node (lf 105015240155303) (lf 1008922875703066708) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729259987013) (lf 7379562420672666271798) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1062977065811017832) (lf 7047274535) (lf 7047274535))) (node (node (lf 87421443301511) (lf 3408241) (lf 87421443301511) (lf 87421443301511)) (node (lf 103915996881045) (lf 11543642156) (lf 103915996881045) (lf 103915996881045)) (node (lf 8707854109071898132620) (lf 1130537656016338952) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202601) (lf 96766418878476) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526425) (lf 6346391613663047041048) (lf 12953526425) (lf 12953526425)) (node (lf 12618104422856248672326) (lf 891797948437413910) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985273) (lf 9445525681745670045718) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10134560903) (lf 3440925) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 26941055131685) (lf 1144008874291871788) (lf 26941055131685) (lf 26941055131685)) (node (lf 1153027620231151792) (lf 9371909846634584522782) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 1130533261190987832) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 82814444134824463330082835) (lf 3440973) (lf 127557308317776) (lf 82814444134824463330082835)) (node (lf 3288719405) (lf 85772107743256) (lf 3288719405) (lf 3288719405)) (node (lf 114912455614601) (lf 1144014369366868022) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 8707538817509052563464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 999913480043151502) (lf 10403020812) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 111225898279995991998988336) (lf 6789077437138304417806) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1368227) (lf 819738699561877528) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 7084369463003828371480) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 16845668388) (lf 778315) (lf 778315)) (node (lf 1711438234393477180) (lf 6789149506826970382372) (lf 1711438234393477180) (lf 1711438234393477180))))) (node (node (node (node (lf 1138821) (lf 70927023743073) (lf 8781478931584518651940) (lf 1138821)) (node (lf 6912663591) (lf 878307490923020316) (lf 6912663591) (lf 6912663591)) (node (lf 499741) (lf 6420178592157042720796) (lf 499741) (lf 499741)) (node (lf 1810525) (lf 11141341222) (lf 1810525) (lf 1810525))) (node (node (lf 109961364447364) (lf 3457325) (lf 140749300564016) (lf 109961364447364)) (node (lf 103915728511117) (lf 1008906383028650038) (lf 103915728511117) (lf 103915728511117)) (node (lf 117111747322053) (lf 1144008871808729132) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 13288128539) (lf 1990851) (lf 1990851))) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 109961632350236) (lf 16308936883) (lf 16308936883)) (node (lf 1679437) (lf 1144026463994773580) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 8560081958509419560968) (lf 7584194605) (lf 7584194605))) (node (node (lf 101165338640520) (lf 13087637548) (lf 101165338640520) (lf 101165338640520)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933395) (lf 16845488142) (lf 5704933395) (lf 5704933395)) (node (lf 16443547861) (lf 8560036929110215540756) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 135250937036836) (lf 2483101701)) (node (lf 3825606695) (lf 864777994370547742) (lf 3825606695) (lf 3825606695)) (node (lf 8523341871) (lf 7379562406379015110684) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 882802294390292528) (lf 14832738461) (lf 14832738461))) (node (node (lf 95118293049483) (lf 3522871) (lf 8707800052675719594040) (lf 95118293049483)) (node (lf 61026184060967) (lf 918844280247222307) (lf 61026184060967) (lf 61026184060967)) (node (lf 12027736542807803314182) (lf 7527136372163099492404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 15570526312) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309060) (lf 3309929) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568025198314593337380) (lf 123155906297886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724082829) (lf 1130511267736879112) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718443) (lf 129751499767816) (lf 17114718443) (lf 17114718443))) (node (node (lf 990895282651873428) (lf 13691543628) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 3825639449) (lf 14362214486) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319253) (lf 936833944576983060) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 9445795896623801139220) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7231862348606289805445) (lf 3260685) (lf 9445561719338782097446) (lf 7231862348606289805445)) (node (lf 1400875) (lf 864785697394393132) (lf 1400875) (lf 1400875)) (node (lf 8657575985) (lf 9371729702649489375262) (lf 8657575985) (lf 8657575985)) (node (lf 2089183) (lf 1130538758212337712) (lf 2089183) (lf 2089183))) (node (node (lf 1215997189164187654) (lf 3293509) (lf 129755526299716) (lf 1215997189164187654)) (node (lf 131403519221903) (lf 1008923970718318659) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729259986953) (lf 864791191529979958) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1153059508886437992) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879239) (lf 3309941) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 105564793733166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040730827) (lf 698140415009931276) (lf 16040730827) (lf 16040730827)) (node (lf 70926084202545) (lf 107761535320076) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 4362330137) (lf 17046683683) (lf 4362330137) (lf 4362330137)) (node (lf 516147) (lf 711652311524687896) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 1130531059885998102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153056760913526968) (lf 8560117995003019984918) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 9445831935316424818726) (lf 11208351879)) (node (lf 59926672416805) (lf 900827139535339566) (lf 59926672416805) (lf 59926672416805)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1107986673805738040) (lf 876645) (lf 876645))) (node (node (lf 12013723795) (lf 3211601) (lf 140751448047696) (lf 12013723795)) (node (lf 7583703087) (lf 98966247473176) (lf 7583703087) (lf 7583703087)) (node (lf 128106595131529) (lf 918839884616663104) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 90169080578056) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 31337759301653) (lf 3441023) (lf 31337759301653) (lf 31337759301653)) (node (lf 93696104703966975552176150) (lf 139650057355316) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1071978770662473870) (lf 1062934733606715404) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 107761669537806) (lf 7986913395) (lf 7986913395))) (node (node (lf 3557138469) (lf 954846689523949592) (lf 3557138469) (lf 3557138469)) (node (lf 1466523) (lf 7527136356769936703512) (lf 1466523) (lf 1466523)) (node (lf 12765570287955020955674) (lf 1130533259848810532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14093889002893308969054) (lf 8560036937906308562980) (lf 14093889002893308969054) (lf 14093889002893308969054))))) (node (node (node (node (lf 1138823) (lf 8657969217) (lf 107763145932836) (lf 1138823)) (node (lf 100617059360903) (lf 1008895937198424092) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 9371657643955939688476) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1062940781927301158) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3457327) (lf 9003074054247129382960) (lf 11476770955)) (node (lf 130304812884109) (lf 918839888039215168) (lf 130304812884109) (lf 130304812884109)) (node (lf 125907571875973) (lf 7527136368864564609070) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1130531063107223622) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 3375457) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928551710733) (lf 698134917183275016) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 101164197019656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 221203) (lf 12080930868) (lf 221203) (lf 221203)) (node (lf 9076626847213796245654) (lf 13422690376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 1071941932995690510) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 9445525680646158417940) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 9445777891021384646692) (lf 4630683653)) (node (lf 7046897703) (lf 954849988058832926) (lf 7046897703) (lf 7046897703)) (node (lf 12953575583) (lf 7822338307344378200092) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 936845489918836784) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093893) (lf 3473723) (lf 135252279214136) (lf 112710479093893)) (node (lf 61026049777679) (lf 1144024269602144328) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512007) (lf 7822320306140008218676) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 15973179502) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447000599) (lf 3244397) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724033677) (lf 10402988040) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 140746616209416) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563215) (lf 14227767363) (lf 2080563215) (lf 2080563215)) (node (lf 101717107974297) (lf 17046683760) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653364932) (lf 1071941933398343700) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372058511608756486326) (lf 90170020102166) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3293455) (lf 108862791794726) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 918828887084204067) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 141300197744817) (lf 7379562407478526738462) (lf 141300197744817) (lf 141300197744817)) (node (lf 8657838175) (lf 1130511270958104632) (lf 8657838175) (lf 8657838175))) (node (node (lf 11745222795) (lf 3260743) (lf 140750642741316) (lf 11745222795)) (node (lf 131403384938639) (lf 1144031961552699459) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1153059509154873452) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615985488007) (lf 3187075) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857885867424645268) (lf 117659421818926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027382927) (lf 792718755963994124) (lf 14027382927) (lf 14027382927)) (node (lf 62129722695729) (lf 108861046964236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6509797401) (lf 702645109250031640) (lf 6509797401) (lf 6509797401)) (node (lf 352283) (lf 7084333434206809341976) (lf 352283) (lf 352283)) (node (lf 1108007568553951430) (lf 792723704772952100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753864818872) (lf 8707745990788493377558) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 13356032135) (lf 3277089) (lf 9002839867066505691184) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 95668451278894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630403) (lf 864785693971841068) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 936856485035114564) (lf 1892581) (lf 1892581))) (node (node (lf 29139004465171) (lf 3391829) (lf 130857453863016) (lf 29139004465171)) (node (lf 62126769446957) (lf 112160387203096) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560226109437932765320) (lf 963875880890449984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227))) (node (node (lf 1677893641) (lf 13087146019) (lf 1677893641) (lf 1677893641)) (node (lf 101717107957911) (lf 116560447045686) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192781) (lf 1098963530625744908) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 140747018862606) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517413499013) (lf 1144003925751349272) (lf 99517413499013) (lf 99517413499013)) (node (lf 2056347) (lf 7822320290746845429784) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 14093884494345342271550) (lf 6789194542823244169252) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1204363) (lf 17249067201) (lf 8560181053094384680996) (lf 1204363)) (node (lf 1035927981531652258) (lf 1144000075715338268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592311) (lf 6715398554930970476572) (lf 4362592311) (lf 4362592311)) (node (lf 761933) (lf 1098969578946330662) (lf 761933) (lf 761933))) (node (node (lf 7453250302387237781643) (lf 3473717) (lf 107764488110136) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1008911880586788928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172896167502018) (lf 9371846805035894243374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 1130537660177088582) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525670533) (lf 3162467) (lf 117108525670533) (lf 117108525670533)) (node (lf 29140480991253) (lf 95668115193886) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928551661581) (lf 1130493675550572552) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833036972) (lf 107761266884616) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1269899) (lf 12214362166) (lf 1269899) (lf 1269899)) (node (lf 35737953558581) (lf 123158993305676) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 747682760227078164) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 107762072190996) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 6789194543922755797030) (lf 11074084997)) (node (lf 7046832165) (lf 89620801781790) (lf 7046832165) (lf 7046832165)) (node (lf 17114325175) (lf 6420241643651337650206) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1130531061630828592) (lf 8523603999) (lf 8523603999))) (node (node (lf 918820095354028164) (lf 3375425) (lf 9445795916415010439224) (lf 918820095354028164)) (node (lf 91277957943850287122169870) (lf 112163273179212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430036103) (lf 954862084565925940) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 16510050422) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3162479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 112161729380396) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306960629901) (lf 1062934733338279944) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946281) (lf 82472767504396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 855771350710796430) (lf 14362894422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416639129) (lf 6715317487938654404632) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 747682760361295894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001705) (lf 8781397859094644441110) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 129753513033766) (lf 4764852231)) (node (lf 11745452171) (lf 963877534184423468) (lf 11745452171) (lf 11745452171)) (node (lf 141300197695665) (lf 918821192918990878) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345474257) (lf 12349300792) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11745353871) (lf 3408201) (lf 129755660517446) (lf 11745353871)) (node (lf 8781505959783715651726) (lf 1144037461594194016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455614661) (lf 954863184077553718) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 16040681615) (lf 1130511268005314572) (lf 16040681615) (lf 16040681615)) (node (lf 62129454063665) (lf 135249326424076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 783715955561054232) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 7084360455804573614104) (lf 1548459) (lf 1548459)) (node (lf 1108007568553853078) (lf 882795697320525860) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658002029) (lf 129752439291926) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 9740205143286557491204) (lf 3162407) (lf 108863462883376) (lf 9740205143286557491204)) (node (lf 90673421238059478307602444) (lf 864790088998453300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734412161093) (lf 900814490990870572) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131))) (node (node (lf 46732801155093) (lf 3359063) (lf 130857722298476) (lf 46732801155093)) (node (lf 11879694508) (lf 10201464856) (lf 11879694508) (lf 11879694508)) (node (lf 1663051) (lf 1144019866925006912) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7674593206973476683784) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 10940022812) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 1513271053890756680) (lf 1130494775464869902) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007157) (lf 8707538824106122330132) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 774708756574732316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575917) (lf 7822338305145354944536) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 828753601303609382) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 8707655926492527198244) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155659) (lf 8658083953) (lf 101166076067876) (lf 155659)) (node (lf 3154436103) (lf 819740898585133084) (lf 3154436103) (lf 3154436103)) (node (lf 499765) (lf 9371909843336049639448) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395))) (node (node (lf 109960357789828) (lf 3375405) (lf 129754184122416) (lf 109960357789828)) (node (lf 103915728511141) (lf 864791194952532022) (lf 103915728511141) (lf 103915728511141)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1071964473856475204) (lf 1990891) (lf 1990891))) (node (node (lf 99516071190675) (lf 3539287) (lf 135256305746036) (lf 99516071190675)) (node (lf 3691421747) (lf 98966515908636) (lf 3691421747) (lf 3691421747)) (node (lf 13758980235) (lf 1144024264971518024) (lf 13758980235) (lf 13758980235)) (node (lf 7315742797) (lf 9445480638052814864392) (lf 7315742797) (lf 7315742797))) (node (node (lf 84122707067016) (lf 13087522846) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968418967) (lf 123158187999296) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159329734856) (lf 1130511268139532302) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 9445471637450629873684) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 129753378816036) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 819744752982736926) (lf 3825524773) (lf 3825524773)) (node (lf 4228309023) (lf 810733702350274588) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1153059504457252902) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3424567) (lf 8560181064089500958776) (lf 42334217805837)) (node (lf 26941189349391) (lf 1144019869408149568) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630279) (lf 7379517383576880857140) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1062963871671484496) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957885309074) (lf 3178857) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 112160789856286) (lf 64325255864341) (lf 64325255864341)) (node (lf 100344827939107644646129676) (lf 828747552714588168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574823) (lf 8560226073697495678984) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 121506572181645) (lf 13423108168) (lf 121506572181645) (lf 121506572181645)) (node (lf 3825655833) (lf 14227996756) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726246480931749908) (lf 1130504671472320532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 129752305074196) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 101166210285606) (lf 11074183301)) (node (lf 7046897713) (lf 878297596391964716) (lf 7046897713) (lf 7046897713)) (node (lf 1581121) (lf 7084333437505344225310) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1130534360165761072) (lf 1827031) (lf 1827031))) (node (node (lf 1171471) (lf 3178821) (lf 114362363281476) (lf 1171471)) (node (lf 97318524477583) (lf 116559172206676) (lf 97318524477583) (lf 97318524477583)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1130533264412213352) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985504407) (lf 3457393) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702859460757) (lf 139649520484396) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854107422429315212) (lf 1130538755527983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 8707655913298387664908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080612377) (lf 1335408) (lf 2080612377) (lf 2080612377)) (node (lf 864792845495992472) (lf 6420178589958019465240) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12617996332616565440534) (lf 10403102742) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443580601) (lf 7305739397988488773654) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 9445777892120896274470) (lf 11208302727)) (node (lf 24741897609229) (lf 810743601377476654) (lf 24741897609229) (lf 24741897609229)) (node (lf 1153027620231119024) (lf 1144001175227334686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 1071957876786708536) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 10134659219) (lf 3457357) (lf 129756331606096) (lf 10134659219)) (node (lf 35737416622125) (lf 86871619387416) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147913) (lf 900825486107148352) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 6125057697579801018376) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 117659824472116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1071971074081079438) (lf 16845471756) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 111225898279995991730552880) (lf 90169483231246) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1400995) (lf 864780748853870616) (lf 1400995) (lf 1400995)) (node (lf 1564827) (lf 7379517368183718068248) (lf 1564827) (lf 1564827)) (node (lf 778267) (lf 1044925283906158628) (lf 778267) (lf 778267)) (node (lf 1711431637323710524) (lf 7231871364596804927524) (lf 1711431637323710524) (lf 1711431637323710524))))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 9002839860469435924516) (lf 1204357)) (node (lf 30239724199943) (lf 918820090991370268) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559221) (lf 6641539521041959993372) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 16845684774) (lf 6510321749) (lf 6510321749))) (node (node (lf 1138699) (lf 3359023) (lf 9003056039848619868208) (lf 1138699)) (node (lf 130304812916909) (lf 100066497790006) (lf 130304812916909) (lf 130304812916909)) (node (lf 125907840344261) (lf 7084369475098456277038) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 13288824902) (lf 1990819) (lf 1990819))) (node (node (lf 86321931657349) (lf 3473755) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 112160655638556) (lf 12282388627) (lf 12282388627)) (node (lf 44535388921925) (lf 963886876006727764) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 8707655911099364409352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101165338624136) (lf 11678277678) (lf 101165338624136) (lf 101165338624136)) (node (lf 7010591510958326464662) (lf 116561655005256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 1044920335231418382) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 96766955749396) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 140748495257636) (lf 4630585349)) (node (lf 3288653833) (lf 878307491057238046) (lf 3288653833) (lf 3288653833)) (node (lf 8523341855) (lf 7527172387765978988572) (lf 8523341855) (lf 8523341855)) (node (lf 1008927826794610844) (lf 1130511270421233712) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 112710479093899) (lf 3277113) (lf 127555697705016) (lf 112710479093899)) (node (lf 61026184060943) (lf 918844288233209928) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217821732469624815622) (lf 8265006135112823734324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 16846225512) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 10604118046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 112713566560397) (lf 1130512367248523272) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 130851011411976) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 990895282651873420) (lf 13690830915) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543129) (lf 139652339056726) (lf 4362543129) (lf 4362543129)) (node (lf 134705007206597) (lf 10403086356) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 9445804903823055896596) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 3162383) (lf 107763280150566) (lf 1105927)) (node (lf 3154485291) (lf 864785690951942188) (lf 3154485291) (lf 3154485291)) (node (lf 96718788228421268288241712) (lf 7084369466302363254814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1826975) (lf 1153018270220419099) (lf 1826975) (lf 1826975))) (node (node (lf 1215997190170861574) (lf 3162439) (lf 130855037943876) (lf 1215997190170861574)) (node (lf 131403384971431) (lf 117658683834454) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1071986461069115419) (lf 6912794663) (lf 6912794663))) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027415695) (lf 738675560435449868) (lf 14027415695) (lf 14027415695)) (node (lf 62129856716849) (lf 8560172032700990390284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6509813785) (lf 17046986878) (lf 6509813785) (lf 6509813785)) (node (lf 516139) (lf 7084324427007554584600) (lf 516139) (lf 516139)) (node (lf 118211661586583) (lf 1071941933532561430) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134904) (lf 8707691947592964833302) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 101166881374256) (lf 13355835527)) (node (lf 59926672416781) (lf 954858789453594670) (lf 59926672416781) (lf 59926672416781)) (node (lf 614467) (lf 8264952087519248678956) (lf 614467) (lf 614467)) (node (lf 942183) (lf 1153059505665212472) (lf 942183) (lf 942183))) (node (node (lf 14161207443) (lf 3244369) (lf 8707908152260916215888) (lf 14161207443)) (node (lf 62126769446959) (lf 100065759117336) (lf 62126769446959) (lf 62126769446959)) (node (lf 128107132035209) (lf 9371864829330008408128) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 8560027915313891016712) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910025) (lf 3473791) (lf 1677910025) (lf 1677910025)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712209) (lf 1130533258238197772) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 8707745986390446866446) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557072901) (lf 963853888912908312) (lf 3557072901) (lf 3557072901)) (node (lf 2056371) (lf 7822284261949826400280) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1071946881670430756) (lf 1827037) (lf 1827037)) (node (lf 14093889002893308969022) (lf 8707610890496253411364) (lf 14093889002893308969022) (lf 14093889002893308969022))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 8560172045895129923620) (lf 1204359)) (node (lf 127005875364007) (lf 1008913529384468508) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685058205) (lf 7379472334386467536924) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1130533259983028262) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3375413) (lf 9445795912016963928112) (lf 13624254603)) (node (lf 6936768500368374268044) (lf 918839882200670272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 125908377247941) (lf 864786793483468846) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235077) (lf 3408225) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 10469900316) (lf 1482805) (lf 1482805)) (node (lf 59928820162629) (lf 1130480481410842632) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307833233612) (lf 8560117987306438590472) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1286299) (lf 12080144436) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651826838) (lf 139651399532616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 1130534357884059662) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260759) (lf 101165002326036) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 9003074047650059616292) (lf 4630814725)) (node (lf 7046750217) (lf 963857187447791646) (lf 7046750217) (lf 7046750217)) (node (lf 17114341567) (lf 918820093407363100) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 11812429872) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3506491) (lf 140749837434936) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 954875276826345539) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127008023060679) (lf 900818889037381684) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 16846274670) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836371475) (lf 3260781) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025331) (lf 100067101294636) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306155323533) (lf 16845438984) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 8707908112678497615880) (lf 16040911023) (lf 16040911023))) (node (node (lf 6375596047) (lf 14228676692) (lf 6375596047) (lf 6375596047)) (node (lf 12416639157) (lf 6346382606463792283672) (lf 12416639157) (lf 12416639157)) (node (lf 990909030104334484) (lf 1130537656821645332) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001717) (lf 8707601875600417259542) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 114360350015526) (lf 4764803079)) (node (lf 11745468587) (lf 918828892922937388) (lf 11745468587) (lf 11745468587)) (node (lf 106115557171377) (lf 7896071241543333707806) (lf 106115557171377) (lf 106115557171377)) (node (lf 8657838161) (lf 891813891691561016) (lf 8657838161) (lf 8657838161))) (node (node (lf 96217938911367) (lf 3293511) (lf 114362497499206) (lf 96217938911367)) (node (lf 7010555477762724118670) (lf 1144031966183538774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12101532530700077023300) (lf 900819988549009462) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257831) (lf 76974940848136) (lf 15638257831) (lf 15638257831))) (node (node (lf 118208171532423) (lf 3219847) (lf 118208171532423) (lf 118208171532423)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 14966988943) (lf 1130500272888872972) (lf 14966988943) (lf 14966988943)) (node (lf 70926084186193) (lf 114358605185036) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 6510092317) (lf 734173610880778264) (lf 6510092317) (lf 6510092317)) (node (lf 11584834534455200006170) (lf 7527055291976643887128) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 999917328870719638) (lf 1130500274499485732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089211) (lf 108861718052886) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 9445561724836340236336) (lf 7305658333200028598407)) (node (lf 90673421184014633310388236) (lf 1144009973803499566) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1663171) (lf 9371810775139363586092) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1130517868833275972) (lf 1925349) (lf 1925349))) (node (node (lf 46731190509587) (lf 3424597) (lf 134155988795496) (lf 46731190509587)) (node (lf 7583834161) (lf 116558433779736) (lf 7583834161) (lf 7583834161)) (node (lf 1044945627757707400) (lf 9371909865326282195008) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 9445471630853560107016) (lf 7449976939) (lf 7449976939))) (node (node (lf 3825410069) (lf 10939990040) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669491) (lf 117659958689846) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192777) (lf 698140415144149006) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880243) (lf 6051207677487115059220) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229502117) (lf 1143997876692082712) (lf 125906229502117) (lf 125906229502117)) (node (lf 9224227824150015983770) (lf 7896107267041817853976) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 1153059504323035172) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 7305703376888051138596) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335435) (lf 141304358772929) (lf 8707755005684329529380) (lf 1335435)) (node (lf 1035923583015338118) (lf 774708756708950046) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592303) (lf 7527055294175667142684) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1130537658029604902) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3506485) (lf 8707746009480191049784) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1008911876090257472) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7822338331541218279556) (lf 918829989012013102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1153059506604736582) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136348821) (lf 3195235) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 100344827939109294114947140) (lf 747682759421771784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 8560172030501967134728) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1286173) (lf 13087719478) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 13691125836) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 1130494775867523092) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 8560172037099036901396) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 96768163708966) (lf 13221568645)) (node (lf 3825508361) (lf 86868935335966) (lf 3825508361) (lf 3825508361)) (node (lf 12819226783) (lf 7084324430306089467934) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 1062946276330831899) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891447050372) (lf 3408193) (lf 9445804923614265196600) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 1144026463994478659) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8486466154191170060422) (lf 1008905280094470196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 16846340214) (lf 7449944167) (lf 7449944167))) (node (node (lf 87421443301523) (lf 3244399) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447573) (lf 116559775957036) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854109071898132676) (lf 1130533257969762312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202605) (lf 7305649320498383061004) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 999886538786652302) (lf 15033172003) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288703129) (lf 7379400274593406222360) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269653250196) (lf 792718756635082774) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001657) (lf 9445480645749396258838) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 134151559610406) (lf 4764917767)) (node (lf 15772016811) (lf 1008900885470511148) (lf 15772016811) (lf 15772016811)) (node (lf 869299194305118384) (lf 954849989938020382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564942032) (lf 16845832248) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783713206178758790) (lf 3457353) (lf 130855172161606) (lf 783713206178758790)) (node (lf 8781505959783715618958) (lf 1144037463741677664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147973) (lf 963870383332311094) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 8707529810309797806088) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 3441021) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 14966907023) (lf 891797947766325260) (lf 14966907023) (lf 14966907023)) (node (lf 70926083956785) (lf 140746884644876) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 319523) (lf 810737553325326360) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 7379508360984463310872) (lf 1548443) (lf 1548443)) (node (lf 9076798001593970114710) (lf 891802896575283236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711438234930479196) (lf 134150485868566) (lf 1711438234930479196) (lf 1711438234930479196)))) (node (node (node (lf 110511187370119) (lf 3211559) (lf 9445624775231123537968) (lf 110511187370119)) (node (lf 97318390292645) (lf 963869282075697204) (lf 97318390292645) (lf 97318390292645)) (node (lf 55531042086981) (lf 7822338316140471222316) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 1044942876092203076) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465157) (lf 3408215) (lf 134156257230956) (lf 29139004465157)) (node (lf 105564995961004) (lf 139648178307096) (lf 105564995961004) (lf 105564995961004)) (node (lf 7181279307) (lf 918844282663174216) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462613) (lf 10469531676) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 109964048269376) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027432137) (lf 792718756098211854) (lf 14027432137) (lf 14027432137)) (node (lf 7852679253) (lf 9002686729286012026900) (lf 7852679253) (lf 7852679253))) (node (node (lf 1026919682161262724) (lf 878296495806578716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362575901) (lf 918817894384107544) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 9002803831672416895012) (lf 9445881521099733975230) (lf 9445881521099733975230)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8658083937) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 864780749122306076) (lf 6912598055) (lf 6912598055)) (node (lf 4094009373) (lf 1143997876692451352) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 936839992360697894) (lf 1663131) (lf 1663131))) (node (node (lf 900803497552822404) (lf 3391789) (lf 134152230699056) (lf 900803497552822404)) (node (lf 97318390243469) (lf 864791188510081078) (lf 97318390243469) (lf 97318390243469)) (node (lf 97926681115941660810297348) (lf 954857686519414828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1130534361507938372) (lf 1925315) (lf 1925315))) (node (node (lf 117108257235091) (lf 3359067) (lf 140753863966836) (lf 117108257235091)) (node (lf 12282405043) (lf 100066027552796) (lf 12282405043) (lf 12282405043)) (node (lf 1925323) (lf 954875278705459276) (lf 1925323) (lf 1925323)) (node (lf 7584194661) (lf 6789194527430081380360) (lf 7584194661) (lf 7584194661))) (node (node (lf 101165338640532) (lf 11544059948) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015642742935) (lf 12885819456) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 1130512367651176462) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 6494001592850987663380) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1089541) (lf 3195139) (lf 130852890460196) (lf 1089541)) (node (lf 2617548809) (lf 819741998096760862) (lf 2617548809) (lf 2617548809)) (node (lf 8523341879) (lf 7379517370382741323804) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 828759098861748272) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797112474035109892) (lf 3473719) (lf 9445624779629170049080) (lf 9887797112474035109892)) (node (lf 61026184060971) (lf 1144019866924638272) (lf 61026184060971) (lf 61026184060971)) (node (lf 56630687899719) (lf 8264961099116549947444) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443580645) (lf 1098992668690514000) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 3211625) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64324987297813) (lf 116558836432926) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114897932) (lf 1130504670667014152) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 8707800026287440527368) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 846763051944411276) (lf 13422362691) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362543157) (lf 139652204838996) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319301) (lf 891797948303196180) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783959) (lf 134150351650836) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 8560118003799113007142) (lf 13221666949)) (node (lf 7046832137) (lf 810742501865848876) (lf 7046832137) (lf 7046832137)) (node (lf 4362543153) (lf 7527055295275178770462) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 1098975073886666779) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448981879698046982) (lf 3195205) (lf 8707800059272789360708) (lf 9961448981879698046982)) (node (lf 131403519221927) (lf 116555749425219) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874311) (lf 7822284278442500816950) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1071984265065775208) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 98967723868206) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898083468) (lf 1153059502443986952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 8560117989505461846028) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 4362330141) (lf 917571) (lf 4362330141) (lf 4362330141)) (node (lf 499763) (lf 6641539518842936737816) (lf 499763) (lf 499763)) (node (lf 12618104422856248672278) (lf 16845553686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248886969) (lf 7674674279463350894614) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 9445795906519405789222) (lf 13355786375)) (node (lf 59926403964965) (lf 819750800632234030) (lf 59926403964965) (lf 59926403964965)) (node (lf 1153027620096901296) (lf 7084360466799689891884) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652176) (lf 1130534360702631992) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 12013707411) (lf 3490125) (lf 134154378182736) (lf 12013707411)) (node (lf 62125695688749) (lf 94568200896536) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161895) (lf 6493992579054663139336) (lf 7584161895) (lf 7584161895))) (node (node (lf 1677910037) (lf 3383707) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 123157382692916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1071978771065159822) (lf 1044920335097200652) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 111225898279994892218925104) (lf 8707655914397899292686) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1466531) (lf 864774695835664408) (lf 1466531) (lf 1466531)) (node (lf 2056383) (lf 819738702581776408) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 1130531060825522212) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 7305658340891777351716) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 9445561718239270469668) (lf 1335429)) (node (lf 56628540203047) (lf 954848888547205148) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559213) (lf 7379409283991684235292) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 1044926383417786406) (lf 6510321741) (lf 6510321741))) (node (node (lf 1006739467) (lf 3408175) (lf 9445777897618454413360) (lf 1006739467)) (node (lf 130304007577741) (lf 1144014371850010678) (lf 130304007577741) (lf 130304007577741)) (node (lf 125908377215173) (lf 7822239238048180518958) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 16845946950) (lf 1597603) (lf 1597603))) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308953267) (lf 116558702215196) (lf 16308953267) (lf 16308953267)) (node (lf 59928551710789) (lf 1144030862041284692) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 9002803816279254106120) (lf 7315693645) (lf 7315693645))) (node (node (lf 237595) (lf 11677491246) (lf 237595) (lf 237595)) (node (lf 9076653869361651925158) (lf 117661166649416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309199059) (lf 1130531059349127182) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 8560081965106489327636) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 8707908128071660404772) (lf 1409392645)) (node (lf 7046832167) (lf 918821190502998046) (lf 7046832167) (lf 7046832167)) (node (lf 12953575607) (lf 7822320292945868685340) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 891809493645049904) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835723) (lf 3359035) (lf 129754720993336) (lf 112711552835723)) (node (lf 25841409253391) (lf 963880277192015939) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430052551) (lf 864790092018352180) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 15838961772) (lf 15906676933) (lf 15906676933))) (node (node (lf 30238650343447) (lf 3178861) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025196665124454420) (lf 139648580960286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510062301381) (lf 936833943771676680) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 134149546344456) (lf 16040943791) (lf 16040943791))) (node (node (lf 8117414155484147122316) (lf 13691805772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11511056563710617616408) (lf 15033303136) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510330671253) (lf 16845537300) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 6493992586751244533782) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 8560172046994641551398) (lf 1006706695)) (node (lf 7181017131) (lf 900814488306475052) (lf 7181017131) (lf 7181017131)) (node (lf 106115691389105) (lf 819742001116659742) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114587295) (lf 1153018272033013808) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938911371) (lf 3211591) (lf 134153572876356) (lf 96217938911371)) (node (lf 131403384971407) (lf 117655261069379) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535120437257) (lf 7527172402059630149686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 1130534364192292972) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985488019) (lf 3309943) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 112161863598126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14966988999) (lf 747682759690207244) (lf 14966988999) (lf 14966988999)) (node (lf 70926084186217) (lf 8707745985290935238668) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6510092319) (lf 17046683715) (lf 6510092319) (lf 6510092319)) (node (lf 516123) (lf 7379472332187444281368) (lf 516123) (lf 516123)) (node (lf 135804116164759) (lf 1107970730551590934) (lf 135804116164759) (lf 135804116164759)) (node (lf 135256306679992) (lf 9445561710542689075222) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208417415) (lf 3211553) (lf 8560118009296671146032) (lf 11208417415)) (node (lf 59926403915789) (lf 963865988708352046) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 810742498443296812) (lf 680003) (lf 680003)) (node (lf 843811) (lf 891820488761327684) (lf 843811) (lf 843811))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 8781713142954398154832) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 105563317338136) (lf 4362477613) (lf 4362477613)) (node (lf 1044949476249747652) (lf 954868681635692608) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 8707601867903835865096) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410071) (lf 3506559) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 109963377180726) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53331750395977) (lf 1071941932861472780) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 108861181181966) (lf 16443662547) (lf 16443662547))) (node (node (lf 55528894341157) (lf 1008895936929988632) (lf 55528894341157) (lf 55528894341157)) (node (lf 1400987) (lf 864774698855563288) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1130534359360454692) (lf 1810643) (lf 1810643)) (node (lf 14093889002893308837950) (lf 9002758795676143108132) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 1335431) (lf 70926084087873) (lf 9002893903664964468772) (lf 1335431)) (node (lf 127005338427527) (lf 89620667564060) (lf 127005338427527) (lf 127005338427527)) (node (lf 12684992669) (lf 7527046286976412385308) (lf 12684992669) (lf 12684992669)) (node (lf 761941) (lf 1071947981182058534) (lf 761941) (lf 761941))) (node (node (lf 11476787339) (lf 3391797) (lf 9445831940813982957616) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 954868679756505152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117111747289221) (lf 9371810776238875213870) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 1071965573368102982) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136316053) (lf 3490145) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 139648446742556) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388872717) (lf 1130484879457419272) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233580) (lf 8707691939896383438856) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1302683) (lf 13087703092) (lf 1302683) (lf 1302683)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309182611) (lf 738675560972320788) (lf 16309182611) (lf 16309182611)) (node (lf 69826975260727) (lf 8560117993903508357140) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9445795905419894161444) (lf 9463472261)) (node (lf 3825606693) (lf 1008895937332641822) (lf 3825606693) (lf 3825606693)) (node (lf 12819292335) (lf 954848890426392604) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 16845766704) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3522875) (lf 8707908139066776682552) (lf 112711552966797)) (node (lf 91277957943850287122169894) (lf 1008918473160097859) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118210990497927) (lf 918833287546896436) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 16375832692) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306960629957) (lf 1044920334828765192) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 81373255860236) (lf 17114718383) (lf 17114718383))) (node (node (lf 86441664369572064459407374) (lf 14362001443) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719513) (lf 6420169582758764707864) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364884) (lf 1107970730417373204) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896681) (lf 91269531746326) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3358995) (lf 8560226090190170095654) (lf 1543626759)) (node (lf 11611234443) (lf 918841537910636588) (lf 11611234443) (lf 11611234443)) (node (lf 141300197728441) (lf 864777997390446622) (lf 141300197728441) (lf 141300197728441)) (node (lf 12987084341976450695248) (lf 1130512370469748792) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10671480967) (lf 3342663) (lf 8707800060372300988486) (lf 10671480967)) (node (lf 8781505959783715651750) (lf 123156241973344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12101424440460528091144) (lf 9371846809433940754486) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 78074452492296) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772796967) (lf 11677859886) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040730767) (lf 828747552983023628) (lf 16040730767) (lf 16040730767)) (node (lf 62129722499121) (lf 127552744914956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6510092313) (lf 711652308504789016) (lf 6510092313) (lf 6510092313)) (node (lf 1564861) (lf 7822203197156533583896) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951382) (lf 828752501791981604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056435) (lf 114359276273686) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3309861) (lf 107763951239216) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 819754099167117364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 13153894427) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3490133) (lf 135255500439656) (lf 29139004497941)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (node (lf 1044949476249747592) (lf 1008911877164236864) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 6494001586253917896712) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759285257) (lf 10201096216) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091751) (lf 123157516910646) (lf 105015777091751) (lf 105015777091751)) (node (lf 1513262256791060552) (lf 738675560569667598) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16309182643) (lf 6789077440436839301140) (lf 16309182643) (lf 16309182643))) (node (node (lf 810742502000967812) (lf 711654507528044572) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1548349) (lf 900803495874592792) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 792724804284579878) (lf 1827027) (lf 1827027)) (node (lf 141304358887615) (lf 96768029491236) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1597579) (lf 17248821441) (lf 9076689887159191650340) (lf 1597579)) (node (lf 1035927981061849222) (lf 783715955963707422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592287) (lf 783712104586002460) (lf 4362592287) (lf 4362592287)) (node (lf 761885) (lf 1107976778201088038) (lf 761885) (lf 761885))) (node (node (lf 24740957888523) (lf 3522869) (lf 9002893914660080746552) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 1008913531800387648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412634141899923931268) (lf 9371900848231422787630) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 13959913552) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136283269) (lf 3260771) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987412501) (lf 100066161770526) (lf 64324987412501) (lf 64324987412501)) (node (lf 100344237589254090412032012) (lf 1130494775062216712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307430383788) (lf 8707745983091911983112) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1946329101) (lf 12886237248) (lf 1946329101) (lf 1946329101)) (node (lf 31339772813337) (lf 139651667968076) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544308438262509879364) (lf 792714901499109396) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783987) (lf 108861583835156) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 8560081975002093977638) (lf 10000375941)) (node (lf 7046897701) (lf 1144003926154002462) (lf 7046897701) (lf 7046897701)) (node (lf 17114325167) (lf 7527046288075924013086) (lf 17114325167) (lf 17114325167)) (node (lf 1843423) (lf 1062946279485440048) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 3473729) (lf 9445831945212029468728) (lf 918828892453707914)) (node (lf 97318524510375) (lf 1144026468625399884) (lf 97318524510375) (lf 97318524510375)) (node (lf 1646665) (lf 9371954894725486215220) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 17181139072) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117504253868195217548) (lf 1071941932593037320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 90169349013516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 999903581552459926) (lf 15033720928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526453) (lf 7526974227183351070744) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 828747553654112278) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 96767089967126) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 135251071254566) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 94568939651116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9445602264933595545776) (lf 9371900839435329765406) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709958095056) (lf 1044936279022436408) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1204243) (lf 3375437) (lf 134153707094086) (lf 1204243)) (node (lf 8781505959233624260750) (lf 139648916504688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 110514274869385) (lf 9371909859828724056118) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 6789077433839769534472) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 16040648847) (lf 1130512367516958732) (lf 16040648847) (lf 16040648847)) (node (lf 111225898279995991999184976) (lf 9445795892225754628108) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 352291) (lf 810731500307120152) (lf 352291) (lf 352291)) (node (lf 2056381) (lf 7527082313574408159256) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130512369127571492) (lf 761931) (lf 761931)) (node (lf 1711438234930479164) (lf 140747555733526) (lf 1711438234930479164) (lf 1711438234930479164)))) (node (node (node (lf 110511187370117) (lf 3309863) (lf 114361021104176) (lf 110511187370117)) (node (lf 97318390292621) (lf 1008905283517022260) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734412128261) (lf 7896125292435443646508) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887))) (node (node (lf 46732801187861) (lf 3424599) (lf 135255768875116) (lf 46732801187861)) (node (lf 12886352046) (lf 86871887822876) (lf 12886352046) (lf 12886352046)) (node (lf 5167996939) (lf 9371909869724328706120) (lf 5167996939) (lf 5167996939)) (node (lf 9224444023324234301610) (lf 8560036922513145774088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 101715094462601) (lf 13087506460) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101206733) (lf 1130500273023090702) (lf 15101206733) (lf 15101206733)) (node (lf 7852679221) (lf 6493992585651732906004) (lf 7852679221) (lf 7852679221))) (node (node (lf 8412526040113556504708) (lf 783715955829489692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532541) (lf 9371864807339775852568) (lf 532541) (lf 532541)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 9076590807967389319204) (lf 9445881521099197104318) (lf 9445881521099197104318)))))))
set_option maxRecDepth 524288 in
private def p39992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17642fb85daa4e316342eb526f807a0212936c76d0d661a42896c471225949ae36485c109590e5636e806709790e4e1c983e1072949a601b923290a325344285267801a00240ac52658012056a1a9c7a70f5205721a7c35307b20d3a931c645095e174a930c62124bf18f432f518580e6461292ec1470c92175a92dc1110c5216da92cc63f0cc5462e21f918a98cf0ffc2048c66a4af00dc0408161802602f20aec161002a05722d6c7a90b5949560f0804103ed2f8e1d5839d074e2f8a929c5010ac549460728120a273188432f471f803602b489c471b8e3e19d438d524f84ee49364af888b928e222a925c5a90c11492637b8738a48f024405c41c187ba0f5c32181c086f30344012437586f20dd41fa52458e42158288fc70b223d490e21b838ca48303940ad523f8ce619d439c523d903e1992911c5fb0ac544ae89582ba910f488c443523b8d5e45c291cc0e5024d48de04880dca46b19143045233812202f28fac3d523ea255a911c95b12d1454e0cb91530c11042e0859222a463078c110c6df044148b62f6922ca45f18fc32f922d8be21582333c4710c42188c25141bf8c9a06fa332c6670bda1992915c62523b548a64b888b787aa230c45b522786d248964b588a592a22292911c6292219488640c8739231b10f48c641ad832a06b23fbc7f7243f10c439c521d8c86197a90dc091017548660cd81950175485e0f28257004948565728ae303922be2909c43108b9484600b8690a41f1b34255c46b0955252649f8948a41b0c1c1fa520b808e048a904c1e30db61a42903c63f0ac5481636d80650439480e4aa884091df24444774e69919a23a26dace69064236d2900c0610ac547fe2cf91fd92ba23d64a888f4a3f700f425051f9970e2c540e38b2ca3ef1a443eb87730c1147d64b388aea2f3076c8bc81f0a3e7107422651f187fe1f7a8f7c6110fb912162348484919b254c4664bc583922f12615c5f50c0e14fa607cc2b181e072c5de51ed80c6020a8f5c17302da05e47bb51e995ca071c57751e780c2019c2b151e595ee2bb409c8ae4a3c710143ef476f8fae1dba8f0c4690d32133424251df8a0214fa8eec28107e9476e31f865e8edf1dbc30451d981ca048a061c64f08821ffa05fc0bf0016030a897c439225d475e313848b0a7d47563ea86470f621ff28e9c4350faa1e7c40d87fc9a23102438887e28bbf065c0df45278c823442290c5210bbe149a8e8c60d0cad473e30d8709223d34463ea881d19f310d43ff446788ce33e44028cf688cf204c4048d108257141c3ec864b0e561ffc1f186fe824b0494006812a88cb078401d86b5068207f2045c46707ae1192044c08b001202228e6c0630111472e023849c9053154c2ea4827800e20a4413452b812a14ac05e51c9a22e244a8b2c2f722c9471e21f8800a38b1aa424d51c38d561bc28e0c1e3043946f60f191bca37f078c370821ca37b0dec10f45ad88761fea2d3c5a70b5a18228ddc1e30daa08728dcc30f07e946de3138542a36b1e3c3e751b3860e0e3a8d8c047024d46be072815e90031f5440048ad927e22b210cc1e3043146a623891a8a35b11c40f08049004946ae2c68608a353128c2be84a08a6f1abc29b849a9b2b1abc29b84a29297189c304485b92aa216a49dc953127520be417894a8a9f15242a785cd0c11364e6ca8d930c11469e35b8049093d469648888ca90f3039c1fa4833906621e204dc19b01350b0e16182bf07e9468e31185010afe14fa8d0c5530aa20b6a8cfc6df043d46760f18220a33703940ac51998b06197a887c625221d465e20b81aaa32b046c0858024a327041c08a8024a323095416d41ab8c5206aa8c7c6270b694636326819701b607028bec19522f9462e3ea864b0e6e1ffa8c4c1e30dc208828bdc8c9109325344244933832a45ea44fc94d126520f641e889ea30f255446351858dc2087a47dc96711f5460e4ad8886a303446c48a49039232240a41bc83711fd45fe4818919115145f6315917b882206b28bcc8cb122221da8bbc40f22b5444631591108ff71f543fd5175918e2554493517385da2d328b8c6f70e2d45be4b28762a2db22644a8895ca2d7095416b49599076258241ac9590e1620d44a1876692cb25944b38940a2d3047c24b85bc928b1d8c41cc8391289451e2039146a2cf445c4ab5165881e11728b1c3bd222945861f482dea2bf02cc0d6515d83ca079c1fa515b84aa0a6a8acc0c505bd21ee43d8953118945068a08b92a26b106c89a486192b621828abd13f0899455606a81c0a2a703b40df489792b6225a8a8c47508ee18228a7c5890b4545362c485c6a29702d40f9829ca23b44743b351498e1609da8a3c61f0e161f8a8a2c3072287095420983f4a2830bcc59c513fa23622f289ec415021e443289dcaf103a22c2a89cc1ad03521054093513785760f441b45135860a0da2899c61f0fc144c608b818ca25f065c0a281bea25b1acc250491b92e21134460c83d11812096412891b0ce144ae89387f0a25305240c5512792da224e4a38892911b259c446512581ca0092891c197038144862c685b6a23f1d8c3f1911d9286446e4ad895890d7259c435511992de21b648c886ca22f259c4b25115881a1172889c413052d44460ca80b7221f105c0d6483b9076219a0d5c195022206aa886c1950355442e37f83ef0c11) (ReplayFast.packedGroup 6 0x4c5647688c8a2934524033894d2026133481152efa5de3d92989c64303794bbe9779011a0224c4a969cf3f25a63eca989d30f25fa2c8a988c9250dd544b62d8912ca61f06cc7d9530b80ce2532977d26f00ce4c2c977530d8c9e070a985c6a9123e1592977d02124de019c97745058a0a026a984cddd1bbe182297ec64d03794a8e9518484a0234bf40319011129a4aa401c803726154bf60319011129a4aa401e91492041400e97e9002a0234c2481092a9001a00f401b901100724c2e8a281a916163cfc0cf8f82a6134aa40068063261140460319011261325444ad817f260b401489ad13520454046982901b099a4042734c6c10eb612ac734857aa0631d6c3a69030a60f145c8f0476d8fa61db43e85305898e130480a53038d5e127a980c5f70bfe158a97fc437071d4bf67fa824520354bee1228ff6a5f3207c045487392d2446c8a3484b8c86448a053c08f033e00bc05381d910e6212a97bc8190cc94bd631281a8a5df40642639022a553018c042526da4da3fe41158feaa4db08cc1228fe0a4d7476c31f92e2a2d315948afc2c722ab1b6c8e05149a0321304809513584663fa2885c35502b9259e32684412245256e0ad815f08722556326912292a71f0404549518dc212f24a6c6d309791dbe8a8876e928f1f64885493f88124522491c47125dd248601b8080923f1b3c37849198e824aa248bc47124d92446235926a921f189c8b4490d8c56457a0f8c1db03e106860c781a0890311a4240448388d2120a244c4690911242e1cd9134836f06440db421183ba0842256c46b0959230e21e91549157230c4554869918621a2441c919110523de48c891691cf246447b48b99232239a418c8b91061215645c8854908b22e4422482d922220b246ac91111a9214e488885291cb251c47248dd928e237244cc951113121664ad885890af256c42b482b92b620aa470c95b11c122c64b388b081c7259c07148a192ce2282439c93f10e5094e4a6825291db25344764871929a21c2423c955108d208e4a988228ce3248c3384909924219c2483c91f0ce117ae48585ea916724342f548b1920e17aa441c90f0bd5216648485ea87ab22cc1ea485791620f52129c88304a5038e42b80e29057216407140079056001a411c823000d20b64168006906320c400352f38d0a1c5a948c19525214a2602d9288a41f189490e439588e60e52902c1e32409017e02f920ea39711c48e551658862459267cc7d519f114de23885369b2b11c46ca51c588e247128dec06f23794bc636a91c2a21f065488740ef833203ba3bcc7d70ef1097e0f2825e8ff31f543fc47fd8faa1ff23ffc7d50ffd086e0f1821a834f06540d341a9832a06a20d7c195035d07fe0f081fe83fb07840fe41f983c207e20fdc1e103f51276238849c894711c425146ff8fb21bfa25ec47309790c4e0f383128b3311dc2cc41f783c207da0dec1970379070e0cb81c28377065c0dd5133881644ca24fc471093d126e238849a871701bc1c552b78c964ada959c6dd256549de037927685830794160528d80d64a328eac43b23a9030e3ea80c2a31301cc8c451a788e2469a977c533093d4bb61f483e3071d0876012868104394bae2c685d2a5d304f401251cd82fe4732973c33907e94b9603281e3058a087214fc5090c110a6614c83db053d4b8e2f88566a5c31cec37552df80ce021296ec08f01954b6e00d80b8a28b17b42f88562916b0bfc8a1830090cf10dc8a242d190ce0f5448c88b4843f01940f192050db60b34168821ea5b3019493f48819172220296bc06301014b562f785d2a5a706cc04780c8843f087c1b8c37107e94b460cf80a6a59f14042a152cd8c8e471a8cfc06501090e2e0f1838b233d4b2e0f1837d0dbe086a964c64d258f14042b0471f8c561c7a93fc1e324fd23ce4ad88f28edf1dbc30480ed0b314b1600d8128a49703a430445af8b5e492a37dc59d090f11a424342c18df60b02110c06f03c60e2c11052c38d8212aa8c2c1e323094b06069802491ff17ac47f8951121546161bd9184a57f0254304527f8dbe49fa95ec6f90c114aee35692b98dee1c5295bc737238d4ad60c0929a8abb157430452b388e601c42e884bca563189c2db52af8f5e4a82498c955126115a628086088acb15942fc8568a55b1a7c2ce8784a55706c40ad484d92a6213249ec94d12794aa6136869d0a364a3a953c1b3019922be4b388af07a94a9635286f70e314a8e33484aaa543078c8c2529fa532061a2dec17b010d16e62dc85ef0b794a7601c8080a53700e404352998072021294bc7af0bb1128623884a0a52b12ac065929390a22342948c62903514a062ff85f90ba5231e463895500be4a0242ec95310b9253e2ff85d28f3b23544a7879c867b0a843944333867a0ccc1fa4ce19992204c670528f8dea1c4a0dfc1bf246d4a3616291baa5171a043418024a5131b1c25542c185820a0404b825ea50f05340c543898f3e1a421c1c38307120fd2942c4dd0de124764aa891d0ce1253e488894e9197078c10f482f905e232a941d20300f54a06467920ea4ff0df410f527d88d200b424351af82fa46ba93dc25d07e9480e90188c6a4f3068c09452778daa46f2145c4410c9e177a13fc28b04fe0fd293ad187119d47ee46a91fb0dd549ce1478539017947ee488892a8bb711cc26f91fa8bb3)) (q (ReplayFast.packedGroup 6 0x4d8e32087fc925b167449642d380d60b4a9b0c8af110a09da9afc04103f54d7645789570fbd4d6e35a81f8a6b3114c1fa52858d524a129a5c6b726954d160229344a6af192489147718ee20c4a93cc03f24f14d5602286b5068e07f29a9c8fd0b854d46021849ca69f1adc02484a284bf1bf412f534d868207f29a5c04909414d2635484e7124544b6023912c9247010c49153478a46157647288b28ab315642ae53458d564d0e19f81fca6831a8c242533f89ce1bc2998c6d30de14c9e1838390a64b137424f531584fa0fd2987c8ed0af14bee47a85eaa54f1ad40fe5293860e10dc1c8526f8bda175a8adc41322b548d60a080eea3f71aac0fd51698b1a48d28aac5f70cbd40ae0cf8b00a04f1e3c2dc501f8d6e07f280ec2e515cd4046207845d20070f8c14d4ff5a4521fb27d9c1b316493ec627686f09f0700f427480849f031adc0fd4f65850e07ea79fc06302fe020279ec03b03ed377e033926e927b018c0bd808091a719142e948ad80ce1394042485d8c9a177a42dc10f082a151e315910c8a8315042f8854685a70b4c8aa4855a64a3eca34fc025029e0372335c439072100060008f648af70edc22e43af860e0d22149c6df2381016612e8690805f249c37540058f1e1e342514001805e000496c805900b6019480884bf000a1b5493b902b23823ecc1508292800b00bc02c8065000a4042149d2a72526244210fd1fb095504062fe86070ac5001602d9021094a12fc27790230d8212ac46689251046409435790210d82016c25588cd124a208c81288d1127a23b425291691fee1d6c37585790cd6142c00292b9204d001615687288003016481084a5005e404425f821f200a00040028ff7088e1594080902d0cca022c3ae8cf68203016c3dd902b0d9212ac46888ed0af615dc3ab850b204a033635292b8800b129442a4001805e087c80884eb2026401402c9021097e195481682931fee111c32a902d00ca1b54465835523820a8402d81e30d3e233c46888d310b6214445692a7019a032c7d981cd039202340008005011e0ebc79f8315006e02040bd813f1f06009408083250d1619e42cd879120511a7e02d84ab0d924c9a149c0650daa4704150805b05c20a4c94488cf11a2461c42880cb011a00040478f3f006e4cc434f421fa046016410f802e90ab01948b442939fee457c813421f894a0194802916925f504ee2d884a2818f19f438a4059a02201649878ff510aa377c6ee90210eb61a640178065097e400c96c901f0d7e1bac4938925230e213442e93071e7a00dc2b286db240a087c46582a106aa0dec7d880570366031c0468001000a478409d850b0a2a059c80e8f810526068c06050038dca0b848014855a04200bc80886e10eb61a6403284bf048a40148c292d91f66470481582a10d7e4a9c42a86eaa54f015c9534ff5a0223fd4987d01909ca408a7fad01100b200bc032930f22d23fd2987d011005e019425f90210dc23fdc8e0806522be409c15087450d7a1a643758927124a24a48c3893b11da4c1c39485791e7e1bd42859025051e1c6a8bad3070a2e0322885c50d1161406e8ba86ea805f00bc7b248818866118a017cfe9005e406c02d9315202212fc366805f11a2235c42888811fee0aa4066930f221603328bdc69d011e00c413680a922f6121299ec7c70cc94cde2198954a21706c48858210a62b3fa480d805b005e404425f805f11a2214498a817f1fee3ecc15492a6a62b00bc7fb822b2009406e7f49011203600bc7fb92d3845e408a939c62b265521c628a91e081bf4784064d3150af1016680c84df202500be7b28fe901be49cc80884bf2042017c46888ed10a2233c423918700b24cf40178871002600240318fb325a606cc99880c90aee000432a933f205921c649080811e7e00e49688f82805f12fc02f88d111da21c442888cf108e461c46b846b00b2077403f802f1f664b4c0d980c9011a0004998933f0aee1954816402f82ca00bc0bd90051f0600cc9688f3f267e40b432a84490aee07642858515033a4cdc812533f8d3e14549989025011a0a3c06582a105f51a7e242869f0f8240a2968c033011e145c968533d89d6404a982c6230cb949ce80880df2037139480c40df81be3d9237dc43b07e9037e37d9011204213bc25f803d1fd2408c80c81dd20360164235805f11a2235c4668851124a208c8129305005e3ecc96981b324e60234064402f80c605fc4908f3f011e03240d8815b2482037c7c1802f10614cee357871490ff21fc10848238d2a1d4437546fb9fd23d940ee901109be019c8108059260a408c80986990df6248479f93071046231442692d28df712fc0bf81811f0600cc7d981b300b24bf41dd8b1f04060d8c066902b109e1ee48c386fb2051208e234808f260e00c441188c4a55710c42304823909a208c06480df25554ce631085b4a66f0a3c05f53358c9e448a999c6230a794cc62858515017a0a3c812530780624c1a496c69f090d215642a892ca5df4bbc065532f807a4cb6354849ea0371b0c366901aa65710448865329886606ea993c7bb20554c962e0902aa64710e40dd4095812a02ea990c30901dd4c7e01b8084a63b2de409c8baaa6370c34077526da4da401c7f1822f1fe54c6631581a8a5df21440035011a0223d928a4c5f90cbd404681092ef2292404298bc2c72409) (q (ReplayFast.packedGroup 6 0x2ce4385880528fe4f2aa3ec43128f951fe3128623017e1c6c5858b8b103e02947af547d882251ee1e1947aa8870f0ca21547b903e1182a22c63b085a1e64a2254798c4a5122a3bc40d077a1182a3ac06b043151ce9598951071d50bea17895ca8e31c9ca37c42d0c761fc2a36c509013551ae08781a6a8d31c24a33c57318a5510635881faa87b187c385880528821f8a434c407271a1e0c43489632879519630d87e2a6c309349b047738ee61662a31c2e727a951762068460a8ab48943f9544582721fcc88cd119036d22265918889103e2bc40e68b909a070274a224885915e22141394889928a515459c841111120b8417182f108c610c464c488997262c8c57881cd28aa10449da945d16de10440d6870b221a03c404e83a5025e22246818b4d16be10c4a2fc3bf08c1340e212824d0406517c15b87210e4e340c2938b949a07340ca30c64b19f1517e447889123062294a1f83c706c951760e68625172122262008888a8b7022c230843105f52226182839d03d60ca4444827aa8b31ac40fc5455a8aa2c8aa2bc7a90ff9515657881c51615514e20893b486370c6c0d0516da2da0caa4acd43d12b20682a28c621271d513e40d918aa89b148c2f18656a8970bc40f5827307a20caaa24c81d288f1904330544581e2069aa21c41108c15106126895712be22344458839056e09cc11487608bd30cb444a889d115e239c2f485a2a87f09341738276a87b1c4430d87e4a877190440c8660a873186c68854378a0214f2444c899111150d618294338f065002a18c44d07960cb2a17c8f50b45490e1099242a85b20b4484542b88421fbaa14c3a723e515ee217857aa5f30f0c97c542780c2021aa12c4050f061f824a2c9451645508e9c385c6a8431c9c8e749a5830e00dc9544945928a2df40e389a5161550761d382f50899506e39387f0a82b0c1c1a65413916223d4286c50d0b3d501635784a09793220c4b049a5838e105ca088625181e4434a0d810f282626945b78305073650524d2c1c717925044607941b082e1894886810f232e2e34a099111134a26a4a02841f283a0c0c6078149171618541fc818b00ca490c1c683a7169a10ec1748b951012507e8ab87e0a83b504c1d39414a82f20f447c5411839e2e425e4d411039e2e44a088c0f2822071c5e49417060a506c1e08c22a837105c312910d021e2d7aa0bc3c1282d5066226913f0fc5505ea0881c70732504ca0acb0b16be105c88891970c4a44345c58b8d01e21854a008803101219843208b94a8272c2c5af91970f062e32a08c94516f9503e9c2851ca81b48943f7540b822e16da3afc9650ebd50263129404a80f1c2428e5405a21e443401f80ab02060092a01c305280310149d987e0a7ef1acc24f4be98db6086a5e4c94517922fa460783bb16dd2fa69fb8be8a7ff445c3f853fd8c82197a9fdc59101dd4fe6113903ea7ef0eec66153f3878611729e2d3f1052925169e2894527e54fd631293c8a7e72e549f6c43510364fa288ed11d0fb94fa620793df878611824a2d3c527be2e4c9f4916527da0b844a253ef972207245854945972218ec21681c910162d34585872722221fc45c5896d0ae61c244a253eda2ca2d3404588030c7610b439387f112d2446c5c881c927da4fbc9f9870917154fce5c8840f08ba0f8404588030c2247bc3f1877b080a4fac5af53f18d6207f29f7c727185a15cc38482eb18a54fb60e4911116154fae087834ca7d30f0c9e253e7881e0bdc9ce53e58b1a17529f1c20306cd4f861e1808aa7bf2e4c9e2881f279a0f0c045916505c22d3458587270cca15b4402840b239e4f762bf8b8aa7b7045c1a653d986ca06cc15e53d780d600929eac72718a54f4e037818aa7a312ec0a585d8a79f16649b5537f8cee4dfa9e6c6252797207c9e4c63f0cc14f1e44988a6a78b2f2457853c392c223dc32b53c1903e0efc04553bf9036118a8b7c07123352f260e681c503962c2c5c88b7d2222189431f8b8b17920b8417b8b93169a45bc5ca881d0cc145be21486250c761c9c40f86630ada20143848c53a2de1fc25e4c1c5161607345c881651792072c5be863f275a2e545c98c530e4e2d3421893bd903e118a629d3ad172a18948888b8b103e198c231808b0ada10c42178399169a2dbc097863b085a201430d87090fe225a44b5896d12de446c452883910da1f8c3b181b7078e0aa41b24c0f9646072c5784bc9881e105c6078c5303a2071c5e44c5397d2071462953bb8c8644ba9dcd24d04e50f56182820307aa4ede44982b6a73f1e64182939ea76b10bc1dc8460a76745b419653b187d20a5a9d7c58d0b654eb621a881d08c54eae8b39132a753047488653a7a2ce1f829d2c88312dd4e8e47a859ea74311ec868539fa4521fca9cec43108c54e6e21882daa733189499553978f321fba9cac81f27114e4e18e88aea7230c14457538f8c7a19822aec55d0a394e362008615014a4e2e07f81a0a71318843305387920625ba9c2c8b912c14e0e0239302a703067c7cd537f8d0a1c5288ac42f076244529bec04503ed4dee21681b70fde04b43c98390a6f31aac0fc53778c4a24ca9bac62503594dce21783b708c14dc621b837105bd4dbe355936d807607ea985c4e526154dae01f8129032a0694304512580d244929b4c0e706254d9e32485dea6cb108c15d889307a9) (ReplayFast.packedGroup 6 0x24de35586d524fe34ea3b4c5f50c0e29142fe8603128e0fbc1f28a5505ae20cc11c8247048624e42a282db004e003c00883dd05361da449b851b1c5524de1368b3a8ed31da473e869d1232146c262892f926e469424247698d8e11ac13686f50daa31ac6eb8e510d561a7448c851b0d2224bc5298769104931ae36a83eb0c0649dc93f8c6b0d5634ee3488d25a9861de2635c5fd094a180c2ee8ddb1b7237cc28d85c118fd24e6007801107d6180c0248de518d6375a419c3ef07ca295416b85f50bfa181c3018947148a003c00883eb106624e423c8ec3047608dc69b8d2518d71b54354927f0d221f143bc49399066344c13683dd07de0a6c30385f50a8a34ec6944833948a00f41ee83ef053634fc73c83ef07ca2954522803b1ad617d4303803d0a8a00e416b82a1004e0f7414d88331a763532419c74107ba17d41f58603047608dc419851b1ace35246ab87c51ae616dc1a8859d064e31aa419c69d0dea065460b8713125e24dc49c893b234a20cc394848903e21aec36280ff1196368c1be8db69a7f181c0ca85f51ade34fc136803d007215147428db30a36364a761cec3009200f468c4ec39a5200ec6ed4e3386f6499a715ce6f0aa63b0a6f4c199032e05940bb81691bae36e41bd815894ab29546f48e2b1c6538fe0238d969c673464752824723821b546f24e2b9bd2295475282390476470436a8d369bd329546f48d4d0476088c6b391bb1a9d37a62fa8607148a00f42a283dd07de0a6c52a8d6b007a37a469d8dda9bd300f411d82231676146c73e91bb1bfd364e0cf8c1694ab17d4303819b033246b42a28a4500760f741f7829b14aa344c1168d4f23821b541238d6694ab09b452a8d3b8a362cea52acd29045a37fc8e086d5048e39f2522c3dd07de0a6ca628d3b07ba0fbc14d819907ca066c52a8a4505ae078c0128d6b131529166b58a44843b078c10e4a45948a384c30381990bfa066c6c981e3004a11cc2b54d6b9bd2531c6b54de984d209b46f44d939b260ab41548e169b27181c2fe85f50c0635e41558d929c27066c0cb80dc94ab34ec1ee83ef0536181c0cc83e50bea066c0cb8e3f1aa6390c6e98a5504de1514238802503c60b5c6fb8a45056603746be4d3b87ba0fbc14d8607033217d40cd8d3b1c7e354c7098dd314aa150c2a28471004a078c6fb86830cf608a499f8e3894ab374c13781990336295428c851b1c6638ac238802503c619ec6fb849f09d234861138d209c270f741f7829b298934ee1ee83ef0536384ca6483e51a760b5469d81990336532c1368a4505d6298452f8024a98b06640cd94c4a993384c1ee83ef053634ec30385f50aae150ca6494cb9a9e088c1178d4d23f6359aa64c199033609b452a8ec30a3246b47038223204153160fd81e10cf2009252ac1990336295452b80249d873b0c28c85151ab13b0e6b0851b1ce53a96752822304723472752cdd1045a3462740ce81047608bc6e84e819bca088c7074e1387ba0fbc14d8d3b0332066c7098ea5004a07847404ea587ba0fbc14d8d3b1c265314740c2231bd134ee30381990bea066c0f1802508e219e42a294c91ad634ec0fd8de89a7711c474086790db609a452b85171d4a08ec76182390de213b469d54c98bea181c2388545299217d430384710a8a09ac52b870914c1532633c8471299209b452b851b03f6376aa64c1fb1a9929160cc819b148a290c01254c784d63532a62c67903f5530e1a081f8a9831abc35685b2a04f07940f182d4813318a404c80910c120f7c0d6411f823e409aa5fc1d503ae2b8aa5ec15102aa00921a3c34703fd52ee21c864902ae177a67ac6310c6633d2a5cc439028a06eaa5bc649028e06f2a5ac649028e177aa59c43902a606ea13dc5ff0bf2175a13ac27b079209d2607cb0903922c824a2c5010a8922264a28c0f11112f264098bc8911322245be54b18c2e1e0c3f291fd229d50461738727212144662169118928b2224591894528222df2a57c7a9087652b632587fca957043c1a7548b87f60b94a4554a99dde40bc11a8feca94f1ab438b94a58d0a1e420ffc6b503fd528e1e8832ea943191425d856aa93f10fc16ec7a70c8e1ff216cc2dd07c60b62a4ec6450282175aa4dc111252151ae20a946aa9331e9c95b4d118c1e4f0c688548d85c6522e1268276928b22245be8b2311122514a454bc997921f8a4a2cb23083e523c312894516be2ce41fc922b0c7e15fc3308b8b291a4504401861b0fc6258c46083a70899525e21b839325da0b7ca4ac12d018a06daa49c1110b6952460a5818aa91f189489e548d97261c345c5548b9616071c5be5489886a2074a3b488991122e4aa43c88d0569521636f821aa8ff02740d353ef8f060cb2855c59501dd22264448b23128a51fc9f7841103220f0c5c88b391022184438584090fc6255c4af888b290a2d3421482e7049a50fc4578273013a069c8be810f0b0a1c6c5c58b5f0ae60c5c85554859722184459c84090e1620443f1895f1116255c88b83c327de1044218846108ba206c1708b9528de1c84a42827b013a069c8be810d021e16145c581f70ae64082a42cb3903d62d7c08781a7221a17b42f8862b0b0a06349348566a8ff22244a28b3928fe10d440e947928ee19049c4943b0c462c2c5c68b5f10d22e2aa3fd47f1729520e217947aa903207c9c7547f928a)))) (q (q (ReplayFast.packedGroup 6 0x381a029c7691c6a36dc4198e9f013e1a9430383ef03320f742fe819b00a6142c07a84f30ac2158c9528295235a386c16984830a2e08b46ff44839aba353c366848289e706640cd8ec3235a532a241c055095608b411c824311ae353c6a68d57108a4d1493b807b1a9205a46a540f580a6142c71a8db710663a7c04f87690c0e0fbc0cc83dd0bfa066c68985171a5246b414a80f480a71da471a8db710663a7c04f86a50c0e06642fa819b00a6120c68c91ad0a7e4ae46d944839d3e20cc30385fd0ac20f741f781e9052a38d43b48db710663a7c04f86a522e1014e3b48e351b6e20cc74f809f0d4a0fbc0cc83dd0336014c26484cf1cde46b414a848322e23a5a241c6070bfa4912029ce35106636dc74f809f0332066c029822d0472353c6a691ad09e5014e71a823900a600a471a88331b6e3a7c04f860707de06641ee85fd0bea180c0cd8483052a4c2402a82431d4a4a2c47481e324ee49fc46b8db90bba37cc42285c100f6296c63f8de9004a38fc61544839c6a20cc6db8e9f013e120c0cd8199235a08b42798e02890720cc71a8db71d3e027c24188d111da08b41218668895b3a142568d828cd315e43ae86070bfa15842b182d31bf61f1c711448380a638d41218482895b0b4c6ff4483890608b4705805524fe12b2279c4f125e112b625586c91d75120e02a819b033246b40148e51045a37ec279884111d601ec24188c9109202a46c082d30e9a3992241c165033606648d68e51032e121424186690b3612b46c985bf1b46056c0b48dbe89e7461c95140539c6a20cc3b48db71d3e027c1348053107e233452a84f311d11d363a6857891d3181c2fe85f50c064c246eb805511d249dc93f8db9122237ca52ac2431c6923a602f8dd089e7098430381990bfa17d40cd91ad0a7e03d6952856080a738d44198db71d3e027c07a805500a601447018dc324ee090c72a40f59c6a09a401488331b6e3a7c04f807b045a090c07a8e031bba395493b93451b8605a46d340f59c6a0bc4121822d04d220cc6db8e9f013e1da40cc819b0af223a446684ab0d761b1c07a8471235a37446f694d11bad03d64198e9f0c0e17d429f84f119f9027e3038199032a17d40cd81971ace34dc7518e91005213242358055299231dc1348de503c246b429f84f31cfa30b45558aad013e00940228db101ea210403d822d048605940b48e0f14aa397a07ad187104e03d42414c779ace34dc7518e912992015426480290c0e06640ca85f5033608e46f281e1235a14fc2798e7d185a31dc5568025008a07cc6d88cb101ee03fc03d9203090553260cc819b0a2e39f48d68c6a9d3f36dc75594c910661da474f92858d4a1bdc37086070bea4a1429f8714a9a3078ca674e9f906638d430385f529a214fc74f8e791ac63acc3a68517173953563d78390a9a71efc2eb54d1a9921b8494254c9a99234caa67c6a507d6180c37b86910f8a1efc3bc54c99c6a08b47054e338486397a52ace331b9120ce6db8eab1a66295441986070bfa5324369856aa993295441987690d4a531c27086f094ab0f741f78a55052a20cc1f294c9097e4bc416b8e12a99b1a9406386f0a993154c0cd819907ba0fbc52a8295235a532c4198e3507ca384c16b94cd2992015474654c99cf21b54a648841230e3adc94a93450486396aa66c6d5119606642fe83e507d6180c0cb87c50f6e4d541c885d3031a056aa65c029005a3562a64c07b048605b46e291bd1cb5531e30385fd0ad54cfe99f94c7166e0b9c5c354c785ca0bb45a1533f96622d5c1798b4aa52b24b46d6528b8472090c6eb4a558ed21a9438d87170cfa2952715c3b5069920ce3b486f71c5620cc8ddc6a50e2d45ee74684c51cf13b0e01580291a9920ce3b48e2b1b6e38d44198d36868f01141a348338dee08b411c82431c1e379472f81e30db61ac4a62883300221a42715c7691b6e0fbc1ee82951d861ac4715819b033246b40cb855109ea22228bcc08f25293b1e2ab82d49d871b3c3b486f707ba0fbc14a86b114aa1c52715c19b033246b425f85511c36247c69b4e1b897e386c262891f1d21386e25f891f1cf936de71a82471a6536ce30385fd0ac1366e0239250895b01542564d938332065402281229ae708a46e94d6f86f6058c8c285d29ad71abc6924d3f80aa014c0288e2f1bee46146de4d3b8492090471393431ba53496298849e98df06640cd928a94ab15f43784a538daa1bc23b4c7691c6929168bc84849273145c59d47699d5e29141ee83ef05361da42fa803d0072181c2a28d6304da24e428d89371b5924e601e8e788ed31da469940a9811e02a249bc1951b251da66b18769148a24e45298a55126e091c2ab8d8c926f091c49b8e7d009231ae11c8de4926f131449b4a558aa2091c7484a538c0e17d42a1893904da0f741f7829b167614641238ea2927308e449c49478e1231ba49cc93900ee3a941368a4507ba0fbc14d8607033217d4301819b235a011435585450486251ca6185bb045a37fc6cd8e1b0a36167463e4947845a37ea49cc2430ed21b3c1ee83ef053606640cd82d3119637848d6937925e20ed425f8d811ca224de28d917a90670fac301927f1a491da6522800f00220f741f7829b0c0e17f41f285f507d6180c4a38a5505ae20cc11c8247048624e43b48ded1d8e24dc732493987d6180c6a68d671aae) (q (ReplayFast.packedGroup 6 0xf42414d7598ee17f42fa87c7078619843a64001996231dc30385fd0002158c35283ef07ca13b498f86f100a61b3c1e182df05fd00066588c77000201fc6a58da701ea014a6a5cdb71bc1000663b817f0bfa180c2ea8cb10332066c0cb88890906027c8d68db7000132c663b819700fa222403080671a9632c40804d4b8bfa181c6a54c778c0e17f46d58c771b820184032806700c636ec6de822f1ae9370663b892100a503d614880f498ef37cc6f08c771b56181c2fe806100ca019c0318dbb045235d66e48d4b927215aa63bcdab1bba352c6ba8c7706fe180c931808898ef17f43018dc9045231dc6dd4d75833217f4301819702b237241148dbb24fe4a842ee4d4b924206640cb815b1b92352c1148dbb03c64c5c93f8a111b9a373c6e086c51c0e370c70184c304320a8416288eb1ae9381e98b86070bfa46fc4a882c509c6159a701c1e31422370498b8dc30986380c97291c11aea0a844754e038c0e17f40cd8197042a03742b54ddd8332065c3df8ddd02b637126f9c03b1b4d37762fe86031bba37fc2e94ddd8bfa180c27285d29b5736ac004803700a600e40ca85fd0bea065c6f986611bba116c6f44dff8d4a4cc26f9c0391bba376a6f4d1e915c537760b38dac9bb7065c0ca921484d306640cd82689baf06640cd86870d1200926dbceab0452382a6d5cdab0102181c2fe91e69ae73a0471c8d731bed36ce33e87169b57022404084ed00ca382c6d58da71d5608bc71a4dab9bc208a47554da7851251026d1c06b1b2f0b147094d938d6a4d326c1c91f0ad535de59980a516c135861f783dd032a066c05d80bf00820a5a6aec4c5095535660cc819b03c601cc0124d578c0e17f40cd819701ba0b2c2b046698332066c3344d4f86f608626a6d34d03fa352619f85b6955b08a4810474d832a065c5568195032e1d32697cb2b038a2c4a694c61f08161f8a692ce4f045a388a689ce43045a385a673ce39099638ba658c09f00ce120a64dc4d11cf131fe03991be917f222c45f4c77a4fe175a616c4c71cd12ab65568aff039e2c4a556c1d5038e2caa555caab1bee091c7074aab845a08d471c4a5b9936339c1748df70406335a52ac2431bf524e600b80190d9e533a49bc6a5123d23a637b86db07ca0fac35294d124121e8c1c848338d4a1bc23b4c195032e25fc4c281c713451d366078b84895b2224241ce791d56130c74642698cf219ec012409f8d5e00f42748d2480a7120c71a84ad00a61d3401c803b013e38d411d8d4d1b2e067c134474d8906014c71a8199033600940408197130a06544bf8679038e268c63783dd07ca458c2bd81fd11963a0204fc09f090638d4256c1e103c63a02134c0531c6a0fbc0cc83dd032a066c58a897f05e20094580803b0529027e04f8053033206540cd819704d20094042858112fe26140e489c284d3014c2418d671c6a0fbc1ee803b00720a546f28db104d206548154483813e014c3b4860707de17f41f286a509da1bc436786d50da60b5c709856a813f1da4241809f095a1d344748ea28e9b014c24184ad013e1b6c71a876911961d34358803b03fa09141da8e588e9b12b44198e34895b014c24181e3142224dc49c84ad098e133473744ad927224dc241809f0db647041508d630e42014c0f18a1104021d3473784ad0d8223ae02d91788e9b066c0cc848303c623ac0128d630c0e17d40298a110a7e1d32475ce35126e1d6c3b4848300a6078c508809f11d2358c8ba88ea927338d449b87690906014c0f18a11013e23a41698d630332066c2398025007600e447593071192212411d8d7725a2365a475c03b11d524de3b484830c0e17d402981e3142214fc04f88e905a638d46b183ef03320f740cd8e7d0a2e04042398025007600e414a8de51b6209a449b48e985a6181c2fe92850ac5027e47480530906078c71a81990336027c7518db308e6009401d88338476408204fc0530906078c30381990bfa066c04f803b1065027e71a8053090623a404f86070bea078c508853f07de0f7414a8d63127223ae73e823b1bb520ce01280df88e6158204fc26101ea23ac0f18a111066027c2668d6704d2379204fc1e3142220cc0cc819b013e29542398025004e358c13485171bca40c406f48e98c0e014c24185fd0daa232c474856091d735841349020906720cc6ac48e987ca0fac98584e5011220fe1dd814d29a91d7607d94b089e700e40c3448387de0f940cd819711d6120c16b80dc890723ac47483dd07de1d7414a84831c6a13cc52a8b43107e1d6c7484a558c0e17f42fa86031aba09a498448eb87de0f743ae82950ed223ac33d86890e2d23ae02988eb142306640cd8471007a0092475ce3507de0f743ae82950ed2181c2fe85f50a7e3a04952856691d312943ae8e351b6620fc740484197162c2c0528b38907f1da437b83dd07de1d7414a91ba906709a46ed475d8906066c0cc91ad0c0e17d429f80531c6a1da43ae8d4f00761ac4115808103fa0f046ab475d833606640f0803b004a46b473c874d8a2e26ba334c1e100760092279c3ef07ca066c0cb80dd0abe0b5a241ce071ac2014c71a8199032a17d4301819b045e088c1158ea3204239640f091ad00764d1423280251ce636ac75385bb0b3a067c50840f58076531204fc4a51b65014e41980531a5e3a7c71a86070bfa15842b1822d05a6) (ReplayFast.packedGroup 6 0x10aca0d4d5d8c5235726acc6312299234635e88d089bb356426e475d880a1d726d8c595293936b62c69492832710549f540e38326038a415c1931055094e0ef82529adf18ec6b74d6b884e35aa68ec63f1a391e9632587a49557188c55548d780ce235a6d5c0352681369e30b9424925b00cc49649118c524ea202ec05d1221368e219884a9b43455c8f1490d832a2432461c1971185365e20881aa867319346b140e78672039a09dc6b3027535662398d589b1b01247c04d8989d64cba4a8c07312a1360621994b49afb190c3304d79a21a06b404891949aeb046c0d74d73860e04747154d6f885a1fba6b5c637272d359e320843b0ff9358e21e80db0385357608e8d538f1e16da69fc417281134ee21c8307028a0ecc69bc7a9072134966b28d630c1134860ab93229a3b188c68cc57f0cb9344e88b87f10fda17941b088ae99cf22242208c6a99bf159c2f8865c9963193c22087fc993717b42fb8c778f1e502a637c14508720e32635d123111130ae16b82db01224f5a3d2c7310f4a1fe2555c5010afe150a54fc7a70f9929563d387f8942301ac91849398c5606b2474c72b0d210e263d2838886db1104986436b86da0f2c1b540e781ce1dc246bc4e3263d04ee023813a91a31a5497044dd8d521374992807309422534428c6270a0245a2427c1c5039a2c4a423c57d24a5211603481629087058c0c3466f8d4a1c52303c0192421136e26d8aeb01f22c1226dc0ff01f62b8a10dc699090901ee26d8d6a80eb136c014c531234d009e757802700ea2844555807b0522014c0398075142201ec1488053155601ac014407b80f638e41208dd280f7091c63540299422181c2fe856b0dee01d41f5860315561b6c10d91bd108a091c11c8e911b1a37246f2846b00aa1ac414880531ace00640048029011e48240fe81fb067e0d041308db10ef205a407092cb0542032c4278851108e209c4688843015219bc6ae807b0a1639f425f91a6908b01d410d8ce71b7a38bc71c8d3f04821b046e984ab0d620a4446b80531aa62114004802900f634ec0b48da08437086c12482471c4d086e7198e3880eb000430385fd0d4a23a414880531a6601d4368821b14aa01cc03589390dee20cc38a857d0ac524e6474829100a60004699821b14aa01ac03994c684371efc03aca9f11d20a4402980090d4a07f40008d3300ea3924121822d1cd6387c49c86d5076a086a54fc00111d20a44699805300de295449c805300e2181c2fe80690ad5296e1da83c102b901d66e2807507d60f9436a83970bfa1b3c40088e90d4a0a44029800903fa000469986d514aa0d049a286cf1a260fbc1f282d70da617d430186ed0f8e0efc2db94051a4a45ec3f48a5a80eb23a4148805300121a940fe80011a6617f41f286030bae2a7c3e389390ffa20cc1da821b1a2634943f4807500da382c11683631c5e170466f407580a612cc03a421b87de0f9403582db04352a7e35288e90522014c00481fd0032000469981e107de0f941f5860307222954035821b05b61bdc34887890ef1295654f8a551bed2a7e11682311c4d0a46020829091d328446f082391c691da67528df71a42374a013ceaf004e28443b488e91c16089c6f048e98d4a0a246d982891b4e013c02088330e3615f461547698ed23acc36a915f058e006403788e904351da62fe8721142a368c3038769105f13842b347699b46181c2fe87210ad5120e0228da6809f01246d340279d5e00040138d331d5608d470540279d5e1da435882890906530c6d38049008a009c000882f1b4634cc6e2804f1b1128e64a48784809f013c7558e791b5a3adc64d816925064a523b4c7691423000469947698ed23aaa29ac28f0a6a02fa417c1990bfa180c0cb806f071635ba3b4c2411bc1120e0008d331d56092472d40f5890603d469b474d905e4ab2241c4831c1e089c6f24483846a09046e840f59a3a08a468c400181ea00043a68769032e222450a81e300ca284424184732542381c6ac8039011228b60a68186942b1b54419474d9c1603d43a682e1044a31da3b4c74d01ea37cc3b48e0b044a37823b4c74d0bfa17d43b4847309c6356432f803900fe376c0ba8dac8ed303d498b80651b2e531a3a6c0011cb503d600083ef07ca065c51680f500c2019416a874d1b7e389c6c08dfb03660aa458d474d81ea00041f583e5145a01941c6806107ba1174637874d032e06cc59083a1163d1d366bc822b1af90a46358829103f503d6029803701ea0f9400083dd08ba06640cd8769004a078c3a68d728ed30f9400083dd08ba1da2505ca0b038e073c50a4a0b9416072454f4a2d8332066c0318053006e03d45168d7303c6284401284731b5635d42774a2d80c6014c01b83e500020f7422e874d8e9a02124fcca2d13f2075451c474d8bfa17d4276865f0e9931de71a8df31bc131be6dd822b044a36f46f98db8895b13bc04240018bfa180c0cb8c7702fe32c400081e324fe28442eb8d4b18de25442564c6f83c606640cd807f18de009446583b70ed135d629a92189a971b5404fc3bb1195000663b817f0bfa180c000809f29a64c2a04fccb1000211cc3348d4a800332c40cc819b000235d46db809f235a355c6b94db7996231dc0008d751b5601fc1348dd70336065c06e83ef07ca13bc2ab857d0b020b5c38c82f70e9936ae0cb80851112))) (q (ReplayFast.packedGroup 6 0x55b60048122aad70d34022834aaad3004c00480bcaacf007c00880b8aacb00dc8cf5563882a557aab0d54500760d22aafc10f26be51aa9c2c521270a50e27fccff905bd557616f92a129b9058601b8161010934263888d08aab7096c056850484cf099c3ef55598d561a9c1a75301895e463e32293008917122c8c755578d5a1c5aaaac06f05b1554e54d880915b5554612d946caa9f07940f182d6aa9b20e43b0554b8a0e45a2aa4d24d0fbd551e3238800aa8b0d24a9581faaa87493413c55418d621c5aa9fc7990fe554f6183878d0f12373a93dc7d924f554ee39787350d2154e6428871aaa6f054c0a780249c571f5c7155505aa0a0b6a8d5c6272355097e04b825eaa6b165430453238c9a4544991553384020e32a98c57d12a1393e4888415032a18ac42d890d0e3e393c6e0540988725022a97c6370f3235ac2c4813328454d7ea95935f069154b639085ff2941515e21d9456aa570d2435a834caa531dec3e9552788720e3a992c64d2649549620a8119069e01040d3552391c223cc28f85e70b3d548620482772a3f49343f24df3860e37caa43c34b07ea07a41258272a85b186c38487e49a27521c4ab420f88562234689420d841e0834a16551d80d20562a8dc81b2835546621188aeaa2f206ca3b551588561c9c15d55138866448aa88c64d225d25560628954aa1f08fc81f4ee59df23b9411f8efeaa1b18042f985b4a7f348dc004921a9ff34a842b5414382864bf2773cee71ff24fe47854ee79dce08d41208fe0aa17227c4944217a8da1cd4012821705bd54261438348aa0f018403282d4aa0b1cd446582d4aa07052492155019e22410c11390009dcf3b9c1148ef6a9ff10cc23054fd8db61ce2417c82f0ad553ee2fc94f98156026aa7bc243048e08b482354f58f1e46a2735c37925f9094e2c987a10f1239aa003c253000d53ce06187bd1c0d53c6183838ca9df1934a76c5df00d2448aa75c413023202c40d354e98102248401c81a6a9cf255ca72d1171ad5538e8fe87dca9c338a469382451a71537e2f685f10ad538a66918e29049238eaa6ec5010ad5536e031815886bb38a46fc82311a450d5e1ab835ca9b312bca6bc6450ac1535601b8082a9a725a46b554d180c20214a67c00b01b94b5e93392d6a997166430448e98c961e9447487fe9feb0cdc1fa435d88460d741578ff49e0b412c782823d1fe14b4632685df25a2448aa64c203074a3be2a63c3070f520e3aa62c06302bd530e452836aa93b10d4230549390061182a32c00d02bd518e16d82d50db6510603288caa84b1e4c39087eca8371ea4658540b8c6e36da8a1c43d228550263d78157072150160978368a7d704b42ef411d8c520472988c825262135762c68d5ca6034c042ea53d7a90a462410c806f0bb14c56183928310ce1f5c98a53a982661e641b5539790262b5a9a6c15f061203941a4534186120d2a89bc64f018632c42ef91230e421e4c09680c5226d4cd61ff87e0a65f1ec4400532587c20c24991c37922454c561838867086e1f646e7530d828e061a984c78f069d4ba63c78117069d4b8636b87b29b9b104c6e68348a5a304f41bc5215888248526fbc5010a8a37dc9a552cd84ba1bfa965c4af09e14b063bd9030a55b0f8c14e52a9808616d2952c06100d2061225bc14b096e1762951c47b0a414a560f38e5aa517051c19c4e698e6e39a2942c39318fe4a5a12cc7d904b20fd2941c41303ea1e341a54d139a260ada922c14325d148c60308084a4331c2c1268272a42b0de499a4e55816e3952908c1f50f1a0d3a901c7a91c0d47ee09e93fa86f3035c1bc4f819142223410183a11f0147a60c691e7a552061a8dfc77b2377163492d517ba2361f8a8bcc0d9258145d60cc8309228541ce15a83d106dd39f6377878d0f9d035606a8e7ca06307cc089834ea05707a41a44f81a7c60f4415a4f658ef63942761c1f324353aee91b800924653ade83890750fb641ca759c64f225d3a9e084811900493a960a283389c27189c7094ea3813a522a74fc6db1d2f01bc8e04e9184960fd2742c203074240ea1f7c3e907b60fbc02c4e8187d20f6c1a54e7d819e0092739c67b0cf20fa41ed825b069a0d2c0228105004939be2ef915302bd39ae18587788e9b1d344964ad986960d3402281fa95af2b5c56c869099031c2c6404e69887e381c12a80db06720e2c16f4e5f8f4e4b3237fc5070dfd396e18480249cb31e343e54ddd8c4e122c6ee85b29cab18ac0d74e51822e374a727c109004939262c385c69c870b5c71a82da9c7f010c27c4e33a21a38cc0d64059a2ba01641fa4e39808247ea71ac06b119538ce01f80bc9c5f06b4886803f246538ae18583f49c4f37341a840df88ea037a707c4131c1d388e49288cd25110cc620983312629387e00d815e9c37019410c4e13891614f2707c2971c170cc41fa4e078c9e1104400411d823a06ba701c7330d2135e63148d789bf715f48eb4df78afa4b3a6f9c43907e93796445948a9bc301047b24911882a24426eec5ff0a79376e38494649baf045c2dc4dd3891616e26e8c4b30ac9373e3488dc3042a0e3a6e6c3e9053937263be891c9b8b0a6414e825505fd370e3d187ad0d2119ae183866a9b8310548864dbf8c8a159a6dec4af0bb136ee21594629b7313b48cf4099832a026238fc00b0e3d35ce3c78d729b6f) (q (ReplayFast.packedGroup 6 0x1e0c0858ba2aa732ebc5aa82eb16ce10d43fe879319f21c843ea945716ee0e74182842304064f8c4538893056e0ae4125824d018a2d0420794531656213c23083c315f1514e0cb961103850af615e8b6688bf55344b642bd97622ebca29845f27ce2ddc182839d084e2d5439382eb040648945d486452ba22cac31d953906ca04bc15e55d1886657aaa9cc8a512d64e764028db688bf514c5d7845f08222d045bb953911022cac0c895d1273a2d52ae8c42705e21004ae8553985f610c4a9c944315f154e61ce8b4103d610440ca961b060a2d04402870b2b52566c6fa9037174654e45d45453a8a6117ab15c4052c4558a6208839908c1589e12682b6a87b07ac1788f7ea7af223445093d8a6bb1c9c203943c9a13464c0c6467d83d60bc4800445f97622d9c58996291656117c1cc839d16ee022c31d842d05c2589c17b867c8f971c3405282748cfb2d9c5a081eb175e2014385914712ae257c88b888b0fde09d43c9809d014a1f2c5cd90370a02586438b86850cfa1f44419857d0f9a475c3c8445f96562d9c5898baf176258b422f8b77060a34240e28af927ce4d72684cb77175e2ec45aa82eb0e4e080c91281c517522be41e193d72075117eb168b2b175e2d9c5d8845f27ce58aa22fcbaf16aa0bac1dc845f081e3422b16cbb116562c4c5d7962d2c5e0bdc0e28af926bb2d9c5a081eb07864d72b17cbb116262ebc0e282bd95f22d545bb83c3057958b65d78bb12c4e0bdcb15cb67168207ac1dc935cac532d9c3269629073a0eac5bb912f15f158a63269629231a2ebc5d88b67011610cc5aa82eb0e4e10ac1dc8b77060a58aab14c64d176258a48c68b6716ee0c1421382e108662ebc5aa87272c57080caf55629a31a589a9aec8050e164d72b13d5d505f5097e12f8880ac4b36dcb11d1671bb556768b387e29a132ec45aa842b175e1c9c5a088050e165674684896928dd588635694a5a94a1c52b0fc3052b8158760a4821307251f2e9ad93790f95586e92a937d034d586635286ad0f9536b63148dacac2f18a40d6560388225272a99d5332c061a42a67c061299e020ab0ac06902b5584e037919cac2357f41fa4845ac0a2112a8ed6052a39583e01b818cac1b18a42da560b816204340d356098882506c16e815eabfb0e14afe425f99621044a7f84410c9e177c1bf94ed12ce030c0ca87d52bfa0fd412f827f034e0b748d7436b84060ae49e3836aa98b55f4a62560780760202b02c01b002a0372b01c607003e0372b00c1e70042005c0ad8396abff192c2a88cf8abfb03acafdc775062557e6acc93e0aa7f09349b25225884e1e64a9f922527c54e2e201938aabef463417e538b8c324e2aafac0ff1f5957ce3568790abe31e0c0789400ab9b18ac08695cc9237246c6b555ef87fe0e6c6d395eda27e47caaf5c5df224604b40628365278e0ae29f5c64d27d5449e89382b8abd31e3c9ed42bd8406201415e8be92095564e1269592abcf04e407e559d900a0af4ace90baabcb052c030818aabc700dc0c155e1882e3952aefd18d05f535d63148417016235d2aeec43327bd576e219885c9e4b08a479255d98e42575e213953eabab103c9da55d38c9249c29aed0bb28b2403a132c40104ca0c8c18b935c9137226c125888b04e5117e217845e8a7314e42dc55d18e4e09341ea55cf87f20cb2ae6c0b30351572e1ff87e2ab93010c91953b3a76656fa2c9c7a10b26174aae3c62922d1050e1bc8143004947de36e91f6ab8b11ec2cf55c381f6453aae0c24d0802215a440c41111015016182839f280956fe20287e4aae71914ab98dbeab7b0e7c19655bb816206baadcd11b1bb50c768c18857063a09ca684c70b0812446c68485e10fc556768b886f72b39342612684092306215c18b921899131ebc3e64c8199121c246404c899a123222adbc64d032a4574315890d0a02454c99152cf8aae4b3aadac55712cd56ce3588714aa67007400b80dc856b0f441819533056956c63d488008b770e7c1b4452d8c4e182429685baa723108c9c855af82920e32ad6c03f02411dde3bb859506250cae182832aa5c717b49714779886e45aa2cbc5970ef15156213945506dd409e21e80db204d56ae00d800d017556a63c1861701f65002ad3c39f065154fe31b953eab4b12bc27b5529aa5244caac3d5872265568e2028ddaab431ebc3e8445f8772117a9f9c43327e5567e01b80baab3b19cc39c559b826603f2748ce91115d54c6186839092171e6448554dd8a020b1ca6e95310acd566606182cb12cd4cbe21d932ea5b71b4c3484d9f9b3e215a93cc03f25b649e2acbc43b0f52565640d87fc85ab080406282d4859f0b2c17e425f859e097a131c263115d564e21187270c6e4e7a913c20106c903f62138799244e35aa079c0f301fa20c2ac8c2950d62562aac7c6ab03f9563615f92ecab0f1e4cac3558b807607f215ec8050e4e42f215cc2bd079a0ae2942c7af029a4a12ac4c6ab0531561e3bd87cca7df03fc9f755858f161e1c70155838f161f4aa19c61f01fe50caac0c13d0625407e36887b29993012480f4cad995a329c1d38cc8995b0e741d08cacaaff10c417b845eaafb003400a8080aaf71e2c3485579873a412a953c041254d55de020803f069155d61fd82729c071cb47015465aad2519405e55738ad612bc2c2557187f609daab7c6f90ad5) (ReplayFast.packedGroup 6 0x5b7e3dd87bf0d561a9404596d905ee103cb6893b529095b66b6c87b70f7e1aac3dd96b6adbb2e4c2b78b9cadb31d24b6c96d4adb7515c94c56d98d4a1aac5a196d783d64092b69d6d320495b563a48b68ada7089482d56d1ada23bbc78b82251e015b46b68823d04623fb2b68d009044e4122b67d2310ad55b362079683a9fe22224a2c6270b72365c08a89452d060212b64c6270b655af62ba8b8aa7f300e48cf48d7a5f218fc17d840f28f60f8c21a8433053a1ce49fc88d70ad5470603291c0a0cf42ec81b822520cd4abe95789508e931a9435586ef0f7e1edc3dd87492d7a0224b62d0b12d925b1a3a4c6a50d561efc3db87bb0e925b2c81290af2d7e089411b96b320b65b1484256cb8d4a1aac3df87b70f7642c4b638237047a0894b59905d2d8a422c3ed9086ad8b1b4403288cb0f5e4c2c35486a50dde4a3498b956529be25123a4c7b70d4a1eec35587bf0e9242c4b63822520ba5b14b64c23d2d655b1e81487db205942c685a87db2161417683087db20b95b1637787bf2d870e2c279c4f3233d1d2635286ab0dde1efc3db86d10f76440481290af2d7e089411b96b320b64214946931700ca43ec46587490f5e4394985858529be4f22b5ed6bf2d795b06816823d21695afe812823d215d55b600a956ca4f3188c97c82fb2d5a5ac49c7866108625afc2fc94430a8a5a0c93c931f03195abe21796aead7f50ec9da87b2ad7b0224b5956bb8f665ae69dd8888ad6f1034b3a8460ad6b433c86987db21955ace7958f330fb63cbab58d67528ed5ab631096acad5f4e3c3d956ad8b6617dc33056ab885e0ee422e4da187f20bcc3858da0ad53188489051818c3e195c8c09132ad4f002c004807f1a114af6a6087150fb24af2b52c3052b355a8e2c091daa7b70c1c1d993daad4310f432789670bbe04f406a569f85e61132b4ec64d225e2c1ab4dd18d181d5a661cd844ca45309349148db6a85f369c3c1942eaaa310b40db4dbf9b7e1592aa7c1f703f2002433988caa98f0ed4a634c2d80b630b238fc1950e3d3e5e2128f96a59b1044a7f51fb820e47ea6b9c4151ae5165e069955086230c442cb472f8e5e4b329bdc63b26f50f5621183d49857553c6154bc987fe2f229cfc427273d512e200944a8d3f01a434f547380e251ca94ac4151d4e4a541a85697884e3232648c421083a106c64856959e361334794569388121f824eac1d713a958a60e79628a52f053494b52e987824ba291ac1052469318e31986350c62318ab48c6b309455a3e3198635165d5a360379240ad1717ec3028566ad1319142ea568782763a02abdc5f72af55a1603884bcad07004c00480b8ad031b84348567f8086127a6dfcdbf097959f61c585d2acf71404b2250578482089c82b4e239c462342713ce27093959e645e844cacc7598478d96631e5159de33984bcaceb0f841eb834a929f253c2b556738036003405e566783c2599ab38c97903ae268a761c413052e3b0c14d566f981e216caf5433b9dce0cec71d8d2329c308d46fc4e29a9c238a2b36c5fb0c0a1582909c40d2425047620a811ca76302ec0f993b12aed213e328884eacd7074c4bf566989a243126f9c1971be5593e0eb8978a9c3538412182471cc15936b27964c9dff3a9c8864ef79dfe3bdab2cc56f2cb15986b3090c9098a4362b33c1e5052d5996b308f1b2cc7130c790566189961344861565f8ef61f72b2ec701004d48d62ca9234acb7183c3068b96acb32c340ea8b7eacaf50e458c5655a34e126c8e586b3069d594e35386ab069559463198d10ac9f08b41239058ac9b3bf41178f289e2b3c5424e564b8d521282a06c427281a0dbab24cb4516b20b945c44c338c26183c3068c329c4f0124713484f909e2b940e98afe909f213c0e48ae2a9ef2cbc0e68afc9e2b105408c8043034d3bfea7b8eff045e091477c4effa9ee3bfc1158f14a9970c241f6830b2995591e20a9295069a0d2c0f08ea6ac8b18ac29e56438442174ab20c711049a54829b6c6b126d948d61849234ac7f2c641778b20ac7b002c00480dcac772df40ea8b0aac73192c70384412566177ab1bd0d521c6132c79156358d5e126a6b0cd6100a53fae0338eed80760212705c03b24610cee19d8e0a8df71f5418386fa9dcb3bb4b1a8feb0452090477256359dda09241198ee49fd73ba411a8fe29ddb3bb47f58225047a3b927f5d047044e3c52776d0071fd608c477654bf822604141bc503fa07e52fc11482411df952fe77582351fd140fe8118f29044e4162785d4bf1612074c5774e278826010c0238e269def3c2c81d903f04923bda785d6351e1608cc7835635846a08c48375633820a044c8bc5631828e1752b17c06900d653c2607cc0f03aa073c57f562dab9216d272dd15d1cb60fd2b14c1cd13c958468418f09099641ea9f1c42327c557aeb0895eaac4f17bc0775611839a075c59055eb95ca073c57755d185d20bbc61d557b8bfe15aaaa6c2e905de2cc2a9cc6310b85387e0098e1ea8af005400481289f2f18e409c81b68f0f1e1cabd48878ace18242c7953a8eeb50fc4438db6857b0af48c5864b0ee93d1e7a3819f1f2d395617196268eeb10d43fe879319f21c843ea8b67175e2d541759539032a104412f962916560644214840528ae2ddc18283d527c6092c12688a307ea2d0488d95fb0eea4da472a8b9b285a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a225f0c0651dd92f4635996a8979f203ca154a458e161c445ce494b8822069a19bc33726d1251619f9254925f177c44449198882545a480c4352b2923fe32184330bbd2376280894a91af0d0495345bd80c600e42de48b5897e21de08f86d10de120967828231044a3bd23a4c225208519d63df87bb2169172e1438d8c89e70a1c71c448991fe172a105c43128b907c628d8031125e246208fc6a50d561efc3db87bb023e5b14b5f96b2823f4144105811f0cea1aa435286ab0f6e1b443dd81f109e651043d4848889e71d24b694489ad6a204c402881108ce3474676847b2d5a33c20f8c7bb0f6e1a9435496b508d2414408f86ab0d261b4481691072202076c11b8225006a0c8c38487030e16422c82e81f1262e510443a887722061ebc8d2930b091243843be86c71049136623d85a0871700d40f8420b823e19d435486a50d561bbc34987bf0f6e1b443dd838b16fa204c45a820b09b20e84652420b8f761edc3df86ef0d561a943548675023e2df41ff88130d261e4c1d3820b18f642fc85d900f084211a43bf87090e06076ca0e8dab1176231488b88250e4a1fb2105c8b5023e1eec36887b70f7e1bbc35586a50d5219d45be88130d260bd41d38eb718f642fc85d900f08d21dfc384870303b636ac46288cd104a2374825820b11ae16fc27948dd9c6a4a84a428f69214e0b1c94490bc91af089c3668f192616429a45ac11f0f761b443db87bf0dde1aac35286a90cea0e2c5be8693116a32d440984d9075a54445ee48b58dde22221c5cb7d062a1a4c3c98813071613641d083ad17ca1ebc3d4830717ea2fe4941834b084218dc5e784150fde1c2c5de865592d2446c69444d998f642ec80787090e1600d4522438b869e59d433d86790cee0414a55811307160d5444494b5242a1eca1c5c81307161364880870b03aa30546138307250513ce27987af0f5233fa279ccd10f4e335a26cccd3060e4404941870b18f10e2e409838b0f5e44043848d1d199d0e2e33d867907161904444837919cd0e2e33b96ba823f19d435586ef0f7e1edc4a29051023e33941d683a117ee3354a558c3103aa5ae4680411f8f761edc35286a92d6a047c82889450f761edc3df86ab0d4a19d436884f3116a309433a87bb0da21edc3df86ab0d4a2514828811f09e622d423d8ceb069e19dc372838b09b21e9c67d880717a233da26cc0f10f2633cc3d984d917c233da26cc5890c2e54e447e890111e623742d186550fb65afc26c438b928a1edc3df86ab069e19d43dd86d10d4a414408f84f3116a332c1d28bef022611ec67596750cf619e426296b302f60e2c67b880719f61e9c679918b25a23254a428c57040604e47db48b588f633ac3d4830719f622d4403901689e7166c27987a9060e22d440a880908ce347446b48b586960f7c1ee9675205a08dc45a44f38742166c2798be7184b440481696c5044a510482e4be7902a20246708ce317c3188ca1d438b8f7e1edc35596750dde19dc36887bb0c4650ec9c7838b29e21eca5e8c623271d047e3dd87b70f7e1bbc35586a50d5219d44a29051023e0ffc1a780f10f262f44a5592e9186e187c1d08cdb0f5e1ea41838d0d1a1e4a0c4048637190e427c880942b04de25a443081a097a31eec3db87bf0dde1aac35286a90cea2514828811f2cea0e845f087a9060e4a0c1a583dd07be0eb46038bd110120bbc45ac8b521152f861d68be6823f59d467792e9023e2fbc03c83a519965acc043806300ca53c24a2c7bb0f6e1aa433a8cd9195e251482885b9075a2f840888c2503aa5ab465e494599b219d465787bb0f6e1efc37786ab0d4a1aa4660894519760e8465487a92dc22024b5a902d2d8244042ce82252d663ea49fc905c9983336433a8caf0f761edc82883a119521ea48148cc099b31eec3db87bf0d561a9435486751f4e336485090b1128a0c8c81250b18f761efc35287b70fb625143dd8323213d42864a2839d19961ea467d9107100e5ab467b509f8d5640b2828c7bb0f6e1efc3528944a05320248834fa78f761edc3df86ef0d561a9433a8cd919de1e0c4a2902921fa089419096c520ba4fe47d350179a3a33da66cc7bb0f6e1efc3528cb498f731ec84f4cb5874e251263dd0a10fb642724a2d0b1215d235e685847b1a1d13ce66d847b19b10e2e1c584f303151d26b63822520b919d6b5796cb128a19d43dd87b70f7e1bbc35586a50d521d24b5796c511ae31ec23d8b9c98f7022480b909f044a5b0c82848d78f761edc3df86ab0dde1a943a496af128a5b1404496b10f062da233ac7bb0f6e1efc37786ab0d4a1d24b5789452d8a022433a96b10f0632d233ac7bb0da21edc3df86770cea1bbc35586a50d521d24b5788d7175e5b2c2c296dd21cd235eb62808918f649e446b92f898f733f438896cd18f52516b5786a50d561efc3db87bb128a5b12b71cafb00f22e4ab6fc4112c2d5b6664387111a0d25163a48ba50dde0224b5787490d521a943db96e3081e25145ce871116855b56a7f808b081e0beab57c7492db2103cb6f96e32daa2e9246bc08905ee103c68e947b247a10d4b5785f10c4a235ab71c6ef01121aa433b87bf0f6e1b443dd85b9022a05ec45696e327ca16342f685b2adab1edc35296d521f95b8e23093b5086a1ecab6ac7bb0f6e1efc35596df0dde0224b5887832da95b8666087831a1d) (ReplayFast.packedGroup 6 0x1f6435882890e391d6e03a8245048e1d6c7298d2b08ca2f943754cff8dca01542528ce31a5608d470082d32cd9338e01d8cdd80c212b266ac05b25853306169856299771b3cb364c879d620a446924795a41259b23acc28724ad1d3e02a8ea0868300c4643421f8d6a4d541a0950d0f21015603a821f00aa1e5472e8ebd049208cc1228d351c1a38dc36f8c79262e4b947588eb51c46362a02ac21f00aa3ab475e86c10f723ae473d8ead0d3201d43de8ec1197636bc4969187124e1bac3a787591d6231e471b4cbb8d9a1ac43ed8eb0996b00ec475c33f03021b26abe81268d2f01d4375437b8d321dac3758927230e1a5c2438481197634f210fc21f06f617ec1f3807518d6155c75a421f8d92087c1bd8055094a3ab475a84f511d632d470687d50b022084117845b1c6d32d63ec93171c6e1d4c2be95b31d6123ae72e8245046638dc5688e0c8d930dec02a84a51d5a3ad427a803b11d638dc3648bf5848a3972364c03b1cf61a6436480750be6180423285b31d721bac4938925230e233465a805d1b5e371c19f8bf491d717ec25287930c02174c1f383ed15a238341198e5d1e7e371c1cb83630b82337210fc055043e3ab2467ce110462398210fcec106f63ad436480750aae338c46788d5230e24ac66088eb0eb21bac34a821e91d7155c67188cf230e330446a892b0d9201d447586eb0e9e2afc7204cc180ea1f6414886b118f21c5466a850b0eb235546608e2c99c701d4961805b1b15087e6c88e8300b61a6410f4cd580ea1f643ea82910d621c548d1857d1a0a201c6804ad18fb21f5416394fc957f31e475849739a7a31e469148eb8d321a5467144ab9e7e351a1bdc4a500aa1e541bd84aa8d9b01149a144ab8f2601d43ea8ec10fd21d0c68284f50f9211943e8437b8f2a1e4c3908055094a12ac37186730d9201d42fd86011cf6174c34c88eb0d9a3ac439d86eb124e24948c388cd00ba371c037837b235e36bc49687c31d711b3634c80750fb218142fd85f30c021b32475c7951cba23ac63c82451c6d23ae3c980550f9e01d43ca8eb111a2249446692891b16249c8c38e7b0d3212ac33987d707be17cc1f693551b5e54340198791090a142c28d8d6526be0244143910d276120be73182491a791e5602a8eac89571b243c98055094a11ac03a85fb0c023ab473d85d30d3212ac35886b51d623ae439d86f50ed61bac4938925123a23340ee805d1c1a1f3c8de8dc689571a6403a87d90c0a1f5c2fd85f30faa18040f0869109563ac4366c29118f21c546928e370a1600c43a3901b090912ae39d86f512e62b8456887952621015602a8cd509561b3435587d90fae078437686911c6e17ec25286010f26174c4dd85c11b8e08b41218e0d24ee3972366c4ab19aa3af43df8e5d048638da255c4f318f2015466a86ab00ea1f643eb81e10dda1a44303801103f60a1c4e4882f09561aec3ec87d51d9e35b48af85570e7238546c882a10d9a23aa417c7d5157e1c2475844ab8e4218142fd882f251a201425586bb8e1226ba255ce151da608c43e38e6280ab335435584a500ea18142fd891f00aa12ac279856b0b0a0f7c1f387d50d76036c44446bb85fe51ecb718b4d0e4e2e52255c6ab123e01d41f883e725e20b5c5a687d5172a1c9c5c9405599aa1aac48f8e87005a015403a81e1111233fc7228c7923863b3c35d869d231a12ac17d88cf050e461c6438d7099ff1f643eb89a9045a1a4436a8e1899ab34d435584a50c0a17ec276891f1c1615aa618c7d90e2901d603a8c3117ce1b5466484bf2696335467f93451a6a3974686c2311c1913ce30285f318f213cc2a2453d8c0a17cc29f82910a7933fe2f986011aa501d667f8cd500ea30dc7494cff80ea335469a84cb1d1d30c666a8075186133de4278d2f15f1336eaf58af9170a072c5954cd99e162be45c281d11625335603a803b19b6563c6648cd517ee3a4a66accdb199200ecac78cd900ca335467b8ce71cfd33de2618eac99ab01d466d8cc90076563c0fe86b103ee0f9c66c80610bf6018c0e186050be60a1c2a28cf709863b146c78dcb19aa35a267bcbf71cfd33ae49a91a699cf38041178e2c99b733640328cdb19ce08cc7064ce780ea12fc2f9860117ee39749a584651a91336e7568cd900c201d425f86050bf61aac6c14cd9807612fc0424075897e01d466c4c7b99a2078435b8ccb147338441168e3a926b18142f9804f0b96150a03accd319b612fc26980750dd2092411a8e7b08e612943ec860507e617ec2f981e10092363435b8cc917ce469c9a58261199647dc18a86d90a16166c63d8dfd1c4238646c9928f1c3a24d43b58a388e271bd439d871299c73a0c63c8e2c80eb336c25284bf1cf633249a5878f00e9338668f822f1a45336e66984d1097e33667f58d3499ab146c7d94cd39d5a33460f086ab1951333e016887099971f643eb84732d013306018821a99771c14001891c996b130c49646978d32134493e40758d2a1a5c7688ea900ea3a6a657c63b223132a63ec87d708e64b6a652c041050e48ca643c51b090931ee7048e011c0a01d470a4c798fb20a24aa04c379d5a132c69a4c319a6a3a3c2628e7a984f39ec2668ea0984b303c5958b85038e2c4a60ac5511d692fe63d585d297ef3a3c2618e7a97eb05ec91c4be78fb21f5c0f084710d6e1a425f2c6990d2e)) (q (ReplayFast.packedGroup 6 0xbc02a8075000639c46968e9300be3a5428a87510436357c06493068437086c01d802f0ada14f42f98758843701547498e310eb600bc2b6966d005e15b4660405f805e15b429e892a8007000c02f821b1d6211cc017856d0a7a1f643eb81e10d620a2466586910db239141178e18843700bc2b6853d03c2086c74186b10512332c673421b8d7a00bc3a280750d321bac4939187260e18142fd85f30c02321a02fc00308e600bc2b6853d0fb20fc43eb83e703c23b1473f82910d620a246b48ccb0d2238ec28b8e110db23b2416b82ab169d000e0018ead1cf600bc033856d00be31fc10d822ba2be087e162968a8437017c10d81e119961ad475c421b83c2017c66586b50c0217cc2d9802f0a2a1d442b6853d0076341c2ce8daf11d62fd471b41f19c1a08bc71b405f805e14543a886951c1a1b0c119802f00ea017c80d91e080bf01d4019901b00ea12042cd8e5d196a36ba001c003005e01d469c8d411a561d4428a805f10464c3c494405f9a721b0c35f8d1f1a8a01cc8af927f1c51000e0178075000634e469586bd00be348c0f88d1504364c1a0f8c02f0e4215b429e8ca52d15017e01780031a5614542348d390d7a1a5439f87210e0211cc2b6853d00ea0fc41f383ed0c020b8402f81f1193a345419e82d7008238a4036918524fe30ac10f80ef1a8a350c19f837b0f0632da001c02f0e7e11cc2b6853d00ea0f7c2f981e10076019c7568695000608ac28a81f1067a09b46b2433d85c21c841f883e705b631fc64e82ad1a0108ae17080670e7e1c8423983f107be0f9c2f9822b04da0b6c63f822f1c0109b6048921b01020094081910c84570b8438083f107be0a6c6ad851904da320a001cead0d7a00bc39f86f50ada14f403a8e37000623444928929127623b41158d85194a356c28c857884571ca415082b318fe3802001c22b0d6a3ab401785150d7a1a5403a8eb90006120410dd1870435000e23486bd0d2a1bd403a88d1124e461c6e4800310e108ae756803b005e1cfc239856d0a7a01d43ec87d703c21a440fd822b050e38b428a84b119f908ae01d81fb04c21a5401780750456356c28c88d12a161c4a115c03b03f6098435e8695005e01d428a87131262086e4938822805f0154750821b005e08ac3608e9284571aac6688d2d09da247c1158e98805f086c750802f00aa0cf474984f3043e3a6c3ed87c71d3913ce02a86070dda015472b802f03c21f5c3ec86ab0d22015473882431c6213cc6f08d5f0a3626ba303d1c31cae1b541188e04867b334c10dc0551d1e086c60a8ea084373a8410d833d0e9e34d41248e5c867b21243a786bd005e1cec37a869500ea1a5c4938925230e24ec303821f067a23346958d43068224b468a88c71a2d0cf619e8c7e919b087c8c3802f0d2a01d411a8e011c3a0d044968d511b3a231e1438944843f1f5c10f46079a46181ca704697805e1a5434b48498e9e1af4017873b0d2a015403a8e711c6234b4424901b00ea0d046af828711ae495474d833f125a36a2424c2491cad1d3e02a866d1d1d08ae01d87210c0a17ecb67421b9d4200c433680a9848e34d202fc2a1055631fc68f403180aa3a3a017c05500ea017c7388e950d6231e4718822b1d261d3c696803b03fa0c540188e990e8e091472b8465067e3a6c0178da880631d3c696936d04c20a446af803104563a4c63c8e3100ea24ac285821b119221240548d8705a61d6e1178e048e9f08ac7498c790e97091c718422b98f238c43588c31045634b41168e050afa4bc2115ce3100ea0fc41f3803b09da36e448f8e051d320b5c1558c990e9608ac74e87c71cad017e0f08cd100be3b143588c79199638ec708822d0d8319b469c405f957e0fc41f3805f0d8237e411a866d12e51b0611782471a3e19b62718fea8c0f0fc41f3805fa34231fa017c699125a1d348c3866d005d01563a786c100aa14f425287d90c0a1f5c2fd87d503c22f9402f86ab0d9e181c348801103fa30c439c856305a60b2c3ad8e411c2a08b41158d3d1cc623161e080808eb714544d7405f97ca1b0402f85150a2e015429e84a50c0a17ec4958ec51ada3494697405f97ca1b0402a853d094a01d4495805f1d8a231471d87570eb523164958ec50d3a01d45688e1111aa32944638d6880bf015429e84a500ea017c3adc4ef19f9017e5f2805f15a2015429e892b094a18142fd87511c2a08d469e8ce30ac5017e02a853d12562f9436084a500ea1d6c1698cdd260e231446488cd11da017c2bc87511c2934be02a84a50c0a17ec2b18cdd80aa12941698d2f008235246fc824719ba347a6a4c04100aa129411a822f19ba348a697cd55045e3542692c041050e48cc2b148c7918e0d02680cd8f1afe08bc6bd4cc18c0a17ec6604759850e1d640fb913d017d24ae3ec95b28d83015429e87d90d8239fc355892b0e2a3a0a495c6c11cfe015473a84a50fb218142fd87d512561cfc3ab8e871c5a33fe3678cd58e720b2c2b1492b92562f9625280552cd924ae49587010d8239fc35580551cea14f43ec87d703c21b3c3488be51ab6146455d4be58d8239fc35581e10fae1f643678691002207f40fd82d31c02181c02a853d07e217cc6f08e2d045a34acb03913d1d8524ae02a88d5894a1d6e30292228d83015473a853d00ea1b0467f8d8519aa2354495875b1c5a0a244118e828513) (q (ReplayFast.packedGroup 6 0x208a23bc47308ee1cea411c47108ee58323cac7c50b711ca620687288eb71104a5a47599bb61c244af88e50a411d5e183843b1a6d1d567fe8fef045a3bca3a8c96b106e4fac2e3474f87fe507a3a5c40522ae369a39fc5c11fb91cee32496308e530c1c1d8834c8e270c1c1d8838d885e0e3237ac97f1386074c4bc46eb8866517a34ac6952c891b664bf960313a11b5e88d8da68d8310eca6346bf8c662f3a35ed1c90cad037e1b880df13510a66311857f23b5037e31f86870cf211cc00c801108ea007c2c096a30ac6037c33286250c461c84401871501761af406e82cb0e6e0a6435f89ae853319e4008829922b607f235fc5cb0d7e255c88b898528de274235fcd29287227f235ec6870b02199406f868124411a762fe86608d33155c332426d832a1894136469785ee45da34ad1110e2d1a4e0018deb1d8a08ec72046078f221f4a2e5c5cb15761c4453045cb8e121c2c52b459d86e222222bcc23b04464162115c22b20f5158631e85d48a7b10cc9ab44f3877a484a274c97f038e2612273c6430963189433044858f6a030a240c5ed221911962e08f3a86e30dc425f8019002202121b8c4bf0d0219e4239847106e21bc4b30437da0ee131483d437b8c9624021bbc6870d0219e4345833f15ae201456e437188e211ccb328f29097e0d0633c86810de10cfe408880715c10cf64e4870b1315037e31f80de8677187ca078d28853715f44d74289881a118a136c7d50c824542123c0371c7d08ae84485c11f7d086e0e681c9178107c61bb8370823b102438586110fc503262088d7880eb16d49fb85b680ab282c4fc402f89d61aa448f402d85d64f52001c02d1d42000c664802f0d6e0124a7a402f800600bc35b86cd0be618042db8049235100be001802f0063012435b91a8805f3974001802f09ce13a475682491a6900be0018cc907be0fb41a6811717ce00bc7568031236a0224124800317ce1b7c1198d1e80630f7c1f6834d022e02247568d27236a1b7c11a8dfc805f000c66483df07da0d3408b808917ce397469a86d51a1900b60018be7005a1b742b6822a805b00b402a802f0dca000c8da8cc8805b015401680030d6e17cc300846500610156016856d00061adc23887d90fae176c3ca856d00064d3c49a81f1005d013e1178e0c805f00b4001802f09d63ab2017c02d048e000c66480492696013c2b686050bf6015408b802e80ab0f7c1f6878f0699013e001934b234e00b435b860108ca0322017d201010d00b6016800300ea086c017805519a231ec0278ec480ab000c5f38e951d26013c36a8e31045a3812017c21b000601d4016802f1d2a013c3a5402f823a15b400180550006332410d81e10d6e332c372802e8437000c03a802d0d6e078469e8d2d009e09b208ec07500061adc0f0811d043634b4136ccd10511086e08e80750006086c63d8e310486395a10dc11d0dca38a203ac02d00062f9c03a804f1a7a086c731882f04623b1436a8e148437000c2b68055926a01549a74075894a15b43ec800308e21f5c35b87951c6e000c5f38075043608b4706421b894a15b465d8d3880eb1b940018cc9005e3382016c56d00062f9c35b86050bf6078403a811d043600b469c8d230512158436d826c8513348c69c8ccb04db08bc68f402d8006363438083f107be047414d856d005a091c0018be71992012423886050bf60fb430081e10ac61cd4030809101ba02048d694bf248a03ba016c02d048f000c26f8fea8437000c2b6821b17cd04762b6800317ce047410dccd1197504762b685fb0be6197c10d80031992172c2b68935269e04746758be707be17ec1f383ed00aa13dcaf491b50f5a1eacb0394c500c2070c67b422b8dae59b210dc0030ada24d49a78cc90d6e11c43ec860507e617ec2f981e100aa47dc8da407580ee1c042b6800317ce01d41158c7b048e13dc10d422b800615b449a934f00aa33ac03a8be70d6e07841158cd1048f1b3c016422b80ee13dc66588ce80eb01dc380856d0dca01d410dc0030d6e18142f98601234e4d2c67585431c52235c064c6cd256101d637280770ada000c5f384b109ed015600186b7009217cc3008d4c80631b342db402f80ee0fc41f983e71c52091c19d402d8ada59b2001c02f0ada00c410d8c7f00e608ac0f080310436332c349805519a2000c017807504da39fc71d802d0a2a12143ab80c884db0784018821b19961a4c950805519a2000c03b802f00ea1d441368ccf230e249c1238e2906fa392c35f86ea84db000c1238e2c8437000c0188cd10436017c51c421b80aa00c46688003005e01d410d8e7f1c2200b434e8515090a232447682311cc21f542bb85790ca21d54765845b1041086e001805f846a383202ac00300ee00c4668802f0ada13e40188cd1000600bc2b6853d0c0a01541448ec5046a385463f86e100e6457c1628dbe80ab01540188cd10006078471d8e41046a1ac46658df880ab00c46688003005e15b429e824712563b12001c02f0ada14f402a81e100061aac6688e7104da017c74a85152cda1f643eb821a84db01540018cd104da38c4017856d0a7a1d5c4958e9484db000c02a8cd11a5a4dbc1308e710d5600bc2b6853d00ea1f6430285fb0faa07841448de11d2a357c34e85150682232444f826d0e7e33fc74c426d8fb21f5c9478e9904371b3c55d86908007) (ReplayFast.packedGroup 6 0x1aee89d8b7c8d1f1624345c617285d19e601e849c85270a4c1c8821880d701ac33c8e5d000608fc6f14681a3ce022233ccead1d821a043dd806b0f8219e44fc8e5d044a383233cc00307da0f7c1a583f10c0a0f9c2f986d52aca510450a86f1053a0e4435485bd0a8a19e475886878d0e251c63446878e221c2c65b46819a6a01ac0018de3047a3972121c0030486349c11b8d1a8487000c11c82431bb119e600186791bb237c41928d988cf336d419183271b49087e36a944080d701ac34540a9965a2c540e28afa80d701ac027806b043e19e4054406b80d638da33cd1cd0d02022434386788d0301947c146798bf60f9c0bf892e80d727e41148ec1043e1ef4340806b0bf61804706868f186e19e4747468f80ca02240bf8f830d0f1a3c5fb406b9c1a17ec1f38c6b125e01ac1628d4e843f087c345805f1a6a1a1c2fd83e7239a24ba343c6811d5a087c7068003155a131c3438c271bbe3a3a343cd3509a63a8210fc687043e2b4471b421f8d0e38dcb36821f18fd1a4e11d82231c211a3e2fd860125b2175c4a846878d0e1a2e3408eac8d0f000c11d8de28d031f1c760467992a246142eb459d81d2454c1eb910c8aab102c052895888ef0fa41ed834888eb047c378447383d609d219fd1eb1db2059c76f429b801a499214bc29705363d5428a8f4a8537146428d90c4852f43947ac8517219509b61368c0903a62f0a136c1c9039a2ed206fc3b3252503761fc941c8023037c4e18011052e265a008c011119a037423a826d08ee26ec19f8719136a18344e888cf227a0a6c2f68657225e244ca72899c852f0a5c23a833f136a004446680dd04da11dc4dd85890e3218344e888cf1b4e50bc4ab80f1222e2f3c6b58793133a10e41dd912f028a17b41c883d922190a6e2b6847501ba0a6c239922d227911d600880df138624944bf437791ea238a19fc82301b90a5e00889a281bb24d40089670816f15d41a040558c821fe2008c0df1386004402a89d0802302dc00886870cf21c5406e899113921aec06f89c3067e0a5c10ec63303f710ac01640dd81ba103c10e4011816e0a5c4e480dd01be270c14d91110c22167402a80111b0227440fd8719101626441a0c6bd1b6d02de06f89c311da0d0406e862b016e27f21a0c9851392037406f89c305361a1c340867908e611d434588eb135e183c36c801103f654cc4c8856b0c962744405872712550a5e06f89c3053611cc2b692c911d5087617b829722c9008e2178340803f0ec48d940198c6636da008c0dd05361a04008843105ee09544988e428023008c00c8011003e08720fdc43105ee45aa06ec0dd03f6037c37a4371900e50e21a0c3b1264d037606e837701be270c02a89c3067e0dc434940dd81be270c0fd80dd05f6463444f40dd882228e41a0841103f6008c00c8011003e26a44a58127077e484c22e843301b90cfe02a833e868318a40ca81fb01be270c44f83410d1e008c0088848867b49b419e82370476088c823433d92760894a8741fb83f60ddc19e94b90aaa44ba19ec8d101be270c19f80df138607ec30883770ada23446c087190cae244c88b89d1133a35ac4dd41fb81be270c476887101be270c4768d97131619e43458791002207ec34389b5132e07ac3c18717067a40d2438c011003e21c251cc29b08e6007ca6f8e328ff710ac91447198c6618c456a4471886a1fea1bbc47106ed172e208857a86ef1a1c33c871906ee172c8724a0b8e1a36ea4fec0df138624cc476437781be23ac4e14341853611ccb3687d501be0ddc1b889c306821a4e2b6857d14a22acc55886330e1636ec444918d14d50d063ea80df06ee1a1c33c87170682000c2e586931bd63b14769845b047e398a4fcc0031bc50d061a086870cf21c5c758857d0b9526a6008801f017925e621093fe92e7185c2c480fb285d25167f18ff3045a3ba249dd03b045241ba49ac0df13851676b358978852f10cc0cb86790022167412a82971c1e07f2498c3b722c908be8009033045e3fc2494c40f27e5249eace946e919f201c40a8aa884db09b4467492583aa268a34ac40f275911c6343867908ea11c449489268b3b000c1f883df05ee0a5a14dc0df11a20ddc46889d10d021a1c468873901be270c8c68721124a167434a829b0ada183c4c2892b8c661af4a3748cd919a268a34ac6870d02234439c89250b3a0a6c285918d01be270c466889f134611cc00f843108220f0c22e916505964514719429b853611c4343867908ea1a544d749298e2e59122ced18d0b39249e343867908e2559c38b8540924b234406f89c30d0e1a0439c918d11d923ae47589c891db25fc0e4898491af104422e48d181be233e4e180558046006402a88d10c9e110446b881b119d235e46b89a291d715cc4d748d780aa593a468c055113f261436cc1cd12f1015636c88cd00aa13a44d146d99392193c89787d50db2200c40d89a303aa26744bf82f508360e841ff889f089a26bcadc88bc8db3272432787d50d0e19e436c89a303aa205c4bf889f0d761c5488046d98786022cacc96d489d310d446840558fce1944274805510361b644c248d5adba15ccb5e48d19036510a36cc1c913460f0c36c48cfac12177a466c1cf1309232622082dc918f40e484b822320d5227e0ca862b22a121c642d80bd28d521262199322905f1e3c6eb48238222)))) (q (q (ReplayFast.packedGroup 6 0x2e64c3822d08ba10444f881e103c60cf438086830cf6003c00e86f109d613b44fd80b90a8127ee388870b15711da63858a8c845b27c43b489fb01161044206822d03c607843aa87c52c9a3b9a116ca1727c232643ed81e303c228044ee9501064e08b250bc00f00424f840808121142e353a116cef5045a3fc250bc1e10fb63e141358f929403280413581731de928060b98f1093f7118c3b4c9f103c607940f381e113f61da41fa49fb88ae1044206880303c6079c0f0833d0202206c3dd838f1402062c0968a17148e27ec5248a5d14c607241ce8305143a03f46c08a58942f078c0f0870b15022a340f5839d1289280600780210242353c6968c8693e3009c8ae8d4913e2115c344867b03c6078438b96d093e34f844f847558eaa34dc82082271e1d27c62068101081a10444f88d51140127c66a78021001e048434486830cf61a340f089f113de284c56b80f7287927c64f881d3142e204467049f183c227c4408867c9a9f35544fd4d49804e45742068d4908ae353a6aaca5d03a627626a9d2d31fd108be0f181e1045d354653f81d313b9353e007801727c202026a4c1e303ce078404589931a920cf41ce89991a9b1eec1c74d498d1219ec0f181e10e2e4024824822320e1351678382272075350e1e1808080a7003c00b801d032a02e40294d4183ca079c20796672cba0fd269fc80d01f934de11c82231e0534360078017010104060808d0d1a5e1a0c33d81e3001e005c0f086f1010e40fa697c581247934b66968f1302ea3b6a696c17902e63e52695cd2b02da05cc7bc4d2b9db6059c770433fa3d60cfc0b78ee09a4b18fc9ca4d2382f205b47e44d1583c6005c01081e702b6549c0af4d0d9a1234344cf81cb1a2934664af896311162304ab883cd0899345e23d87589a2b264c312943b075233764e28813139a26042108cdc9a1b34244cf81d112f5342608089749a0f1894b514d01954220145524ce18d1219ec38b81e11402285c67089fb03d640da67fc12d01f933f6344867b2222105c38a966699d71c9c3859090929f153c4a74ce783c6079c97f4ce38c7e4e22670c70b13f5040608086890d0619ec0f1800f002e1a340f0899f103e0f0c91e8ce1010a3ec42c187d3138a26ac38a8c370e121904833880513993386080899f07861a0c33d81e303c206347728ce12d461bc2670c00f0042188431281288203040440989c4820304044c093bb1332106c4c9839b19bb27141ff8ce3089a0b8417690271319040666e8ce1088a264c65d8625287604044e64ce387fe22f488d8ddb053226aa080c9c50c76107c1ff81e3001e07940f3801d05ea50743a588bb1362445c0d5949b28de36dc1eb83df02021c8416b898c99c31114401880919761cc44e64cdd874e264a66ac6212875297e52f943915710e360f181e70719334e40c88c899a31e642dd4ccf9012204c56f4ccb8c42197242ac855203133061ce83a7150932ee4cf81c712f532de31f85810cb932d626f85d28a8f003c00e80b90a8e02f264ec70b1501326652389d901ee27ea643c70b13e116ee18285ba9907291459d8709168502ee00980090175211e32284af108d31ee41791a725d131e6183924298d7045cb544c69860e0ecc1a64c37a72a1e42618c61710b12b4621e884a955b206432087a7155a50ec33285ef15a130ae21e8aa8984f1894a1d4c1585ca47ca286c50d1161302631f8d1897ef200c9fa4bc3882218949ba8bc322192fd63268be7a24653b44754be58b2a05442eb401b803600544da4bcf8c7e17642eb85510bde19725e1c8ff14ae368a5e0c31d2b7d2b86257968895bb095405580d328d92b561e0818695a315442e94abf8c82207421a87fc957716dc6cd85b2956311ec28e4aad8c8e1fe2554c643109600442ef4a618b02199249bc625271d1cc6312944684ff1cc4395869082030f7413f8301082202e2017c6cf0d122ac433d8fb1001e22b40f2801703ce040401783f50faa17ec3028cd4805f1b3c33d8fb1005e103c17f84170cca4634612402f801e1b3c33d8fb1115a007449b802f05f60c041658411228a02e4a1b8297135524de01786cf0d4a24dc37b8fb109ca2ac4554801714c204048ae828d0e2d04066ab810094c317cc5304aa98dee1a445568aa905fd2ab637b8aad1567192c8e94ab185920bfc21a8738955b1ce4554ca6105964512535c07f00fa0092530c7150e2e0a3c8ef4a57812200fc0084a55a2460f5c0d64a518f52359a51cc57f241d28562c486310b8927f61f683df00060d243c849d18c7a4baa3cec05d0b821e72008c0112249032600880c893930044b5049c380225a9a4ddc0111dfd26d60089646935f004494a49a9802252fa4d1c0112c6526760088d08932f004472d499180223a9a443c011110d1e1e008878693170044a9b41438022050a4c2c011248925fe0088e6a92b30044a9e4947802254ea49dc0111c0524d600895849263004472742178022085a474c01111d124be00892d0925700449924925802245e21bcc01106f1035600880d480b3004402c43ef80220fba476c011262923ae0088d78871300441c448d1802234fa467c0111b9d23360088dc28cd30044334489f802252f2438c0112325212600891948d3f004434f48238022485a38cc01124111a460088690804b004401246f58c8e295236cc3b52365) (q (ReplayFast.packedGroup 6 0x7ac85c8f19130e00bc33a82f7217a11c44c68727139908260f1800f002e0784412839d010226649b98209082234064c081c912f5151e20a810f0a8e51aa552c99f130227ec0e589759a12523c4ba4945902a201c552423983c607844a282391a8912663c38d0084d316bc24c82689a1b163432284b917f134063148849224133ae950967c99c30e1c1c083f480af015c04792ee890312042ef46ab8d561b4c27286f08f4700f43d14cdd8aa60b623d1c06709be0212187c7a3061e0e42667c58f11b9330608f958299771c449c24c9d8f9a22d43e9492d801a00240af405d80ba49d44964a8388562a0a4acc3b512b129de2118a7684730b8411c49fd8fae27f22aac61d0aa91bae20686ea9933065c8a1435d873e5a92121c24306b929b61738a6c8d271884349401990160062643c621196d24f601c893c97cb19245f24c6f881e55fa00dc00d0035007e217801e8eaf18849d746a3876a1d5a1c5c6a30715302631d955087df0f8c1f74a51903229425e7c6ab2b152b360018dea958b000c6f74ac38006346a55cc0031bcd2a3e0018dd8951b000c6fa411d90220472545c423226d0c7621493d684df100418e426584de09921abc2b306ad08360ee820c879753b473742b587960ad210bc683042d2a262119072919f10dc4674a8385ce4d72540c4012b2529fe70f946492b310dc4ac4a7785d23e0253ac637273d29ceb1a8e26937710544dd43eb87d6532a538c2c529b929be20593ee8663000c1984a6d88124862476c3b511d929a64888f1494cf0f04af44a65884a5012531c3bb2b4124ae0f3892a87df0fc41f74a5f8b1a2b8252ec12d15c1296621a881b05b929269748d8d105d276e0f381e313b5291e521899e93ff10dc4cc49f1a91e040229dc53b130e0b8467e89ff13e226324ffc9ff204e28fa4ffc9ff14d207544ec8a708a7714ec4c34a4392f607544ec89be8a7714ec174899e947f27ec65d89d9145114ee20782e12cce1c040138a3b03ca078414a86890cf61c5467e853b12f634a44ab9117138a273400c89bf103e302251dc1e503ce1f5421a83f4946310fc1fa4a258d121a0c21a921e9443333c680423ba6d60632117c3052bcd088e0f1822f0446410c114908e8447088c11d90648473078c0f08945044608e477c4a1f9a82014a50ec39b060a573a50bccc114f20e8453b4a13a3b6051ca5b85530bb1280622989fb930226fc0e7899e93e70eec942445f88be51ba4f8c2f708624f9c8b2804f1a8127764038d6a93b758041dd838e8413078c0f383bb18dd001e1018209000d1fe631e80170042334c3fc8159179d27664bd89d913b51a762fa869c93b7071c4c049d993b21a6640c80c30d32259a4ecc9d912f6276c0e3898127760e844cc49db92f6071c66e49d992f607444ba495383c60ed468a83928fef08a468f4769860a56a2155c19705551d2609685c48d2718f432e43e58c661fc2168c24d0e4e083a155c7d508824572135c99f130e0bcc4e2405380a609ac1eb81e303ce07841df834b12a60cf2153c1e303c240043a4907484d709ac0298431086a10cc20c81010d260aac5318a47143a290c52e8405060a064431d8611100e080c3f083e512ae445c45782a70fe10aae3498053086210d41688a83055629d2168c4090d260404135805308621da45328a71060a07ac1ce916d05a11da6349810104060aac53f880705c60f96135805303c6410c228904103c607841f24693820209ac0298431085e10d40f181e114922a3c53b8a6715160b8c0f5880720023ff422883e58f820cf2168c611100e5a4a155c1e303c20b8c10181eb1fc109ae1688053086a1a4c1f2826b27c207344f9426b87ca1a4c168805304d64f8421881cd13b509ae168880707ca18d4349861100a610bc2198419002e00843b487ef28de1fdc9f0815904d607344f0426b880a078c182826b20860d8c7e1426b8322078c0f082ab054e3fc47de88b7025e258c4ec826b0fc51fde1f286930fee0b423b4c3e50d260b443b487f7a7c207344ee476980a610bc4cc89690322014c20c83052b824f840e689d887cb0b440298431085e10d42198a21147e28943c18633100e28c450f8a3f143a1a24341867b0e2e1ce451d83e50e4e1c2c766469380a610c421a84330d121a0c33d87f70e2e1a4c50e8a3b147e287c1738cea8d27261c344867b0e2e1a0c02987f705a210c421a86931506299464e941115011a4e20486350322200c3bd8053086210bc21a84190f061da43498a6d15122b1418287fa8ed310245478adf14ea0c1408e824d23e91a4e344867b0e2e1a0c02987f7086210bc3498a8d0ed2504453346938c6a06440298451100610c420c86830cf60f94539811d12ae445c3f78d6b0f2629bc2c692630de21f3a1f2c305081210641f383e5049a57043fd88af12d2255c6b58a5f10a22b32168c10100a610c421784350866106434486830cf61a3452e8adb146e2a2c5388a7f032218ec18284050f062b0c16888030ff62b5a168c3050322570445182d11426365c4f7812f073e115e101836485a307149f089ee845b0b449c6405380a60f7c231822d00a6013e3e3804e845b014c1ef845c809f078c0f0804f1c7637541148df8809f078c0f0804f0d26379a05cc3bf08b9014e1168d0d0172014c22b93e080a707940f3805307e9231e0f181e1118d) (ReplayFast.packedGroup 6 0xde206ac00f01a9078e00788ec83c3003c4754123801e0e22080c00f119d030600788cc810f003c44f405d801e21c2029c00f1091013e00788d0805f003c34f4025801e245a010c00f0d2100760078024802f2dfc58681c71649003e0f08017001e078c017801d009e008402e808104d50086043804f005e078c007801703ce014c1c7805d0042079450f80810485014e01781e303c20cf400e87c1009e59d4080805d0042014c0f28439130d014e01781e303c20cf400e87c12cea04040278053086633f467b4087805e078c0f0833d0f76007202ec01d10060172027c01d1006048c060802f009e021c836820907ae048c222802f03c60784027833d003a079c1b140878412048c20980868413007409189b1088a0822091c123054e267a1b1cd4d142d0a9e0178cfd00a5048e0178123133e103c97c93f3137d048e0178053133d013e1e0804e810f151c521404f809e0074401808700bb14ec130805c809f0074017804f0719021e00e87c7024629e400e87c3054e00bc0f181e11dce021c0bf8451064e1ef41dd8fe11f5e3ffc1b18a8488a300bc0f181e11ffa4104114908c871b00740178451143d0a9e00e802f03c607840c0826a8247007401781e303c2048c135c7c71dcd048e0bf8101024508e60d381a907ae088e2f685de8247111400e89db10410306177853a80bb00bc029826a803b00bc00e8053081e599c380802714760174255801d071a00bc045801c810f00bc0f181e11efe3e1c1148f8e80bb00bc00e805304c214ec4ec401d933e0074177844b0a75007602e801d0182276439c87a70d1a04041e087f8803b007402e89d90782040439c405d805e0a9c0108449133d0086017906c803b007402e802f001e005c09182a703ca08e404380210e71079638b81e51509048e02e802f0d0619ec0f1801703c2276439c8021256a1bc47734021801e008465b8c870c4a048a00ec01d00ba00bc0f18017004207841aa868d0d12056c38e81010bfa410c11182a72a023f0c3e287bf256a13944639099097e41f4365876b0f391c7601781e303c20ed44a9833d29e21edcb3a46898d1a00bc1dd8a21054d0076017871d054e1ce402e800f0042190c00e938909ce048a0f2c3a513c90076321802f02020784344867b03ca26c4a4786610c46007438a91128e3b1c744ec828b14411c76010801700ba05f4b0480c19442276202ec9d90e7201744ec80170042040446283c1076a0564b048a20803b00bc344867b001e007438e80c112f6292c4e68f44918b04044ec802f03c6079c0f0833d06920d3c1eb87b726c6288202ec05d03c2078c0178ee7067a003c00b89e1118a04024f0c9d90bfa276e14589fa80bb00bc0f181e11f1a3fdc81e8fbf044e0894784906d13b61f1425f84eb09ca421c83b907b00ba1efc84449db801e005c04249d9805e422a4eac7a71c0d2636215912a930f26344c349bf9a0226fa346c43b0d192716a5489c520c6089c79a49c5848208a4780498d931a271451b49cd8e222a4a4e2c9872c52072c4f749b18202523c4ec49ab874211324ccc24d2a291a368ea87a92836276a255c4ab0d121a0c33d868d15b6201456b47398d121a0c33d868d0e724e5c54d499392ce20824c6d62913a9261e51496291535260688b9470904b2094825900f044e3c624bdca4b140e029454949758e22493ca1c4945881250e438893b88e7320544088aa08e2f0e841d689e08bfb2514aa944ab9022201c56f44718c224f0c6d3444f860a215a155c72129b1082641082ab13f501664ae896311322304a18402f938a00bc02c899f089e115422d8209102226fc1c6c3bf020108261048981071a45742fa85fd032a25ec0e48661137d0e360f1800f002e389454682271a86351a104c1e3001e065c8ae85fb1c4a2a342ef822709550166017839905c2016420d841d0842107c4cc898d139a26044b3828b0c9e0b2c1bf91c680b3271440983ff088a113445e911b148e204c1ff8ddb135644444c3870b023a572c4df861713622444080402f805e0c0402c8417148d0166017820905fe27144cf8813071a016439c915d0faa2a3c4108a47075a25d202cc6830cf61a340f381e1151a403c02c83a113fd0e36017820905fe0c044e2899f10261a0c33d868d03ce0e3438b8e6d08e11c5e01782ff0412267c4e2881306020e3438b8227001e005c39c915d0faa349c4108a4713e2020239cc43d130228040e5897513b11c5e341867b03c61a340f38dfd08e30164523843d15490e360f181e703c20e9c1d08225132626641a58ce710ce1ed47124209832e065451f402f938a00bc22c84530412264c1c682f7131a11c440d89cc88e31a2434181e303c21f9c39c872708e245747328e17044a37b2238cac51cce089470c438d938a1a2433d8717130e1c2c0f58eaf159a4572104c45308b22714344867b03c6003c0f28017003a082438b89870e163abc4cb8acd1cc6089470a420988a611644e286890d06003c0f28017003a0bdc4c6881b139a1ce439382091cca399c4cb4209931a079c0f08349138a1a2434187e70e4e1ce41048203044a08c44cc8ef1127a0e32104c1e3001e079400b801d1c2e38644cb402f938a078c017840d08c228942178435086226644e6898d100a1c9c1019068805f264c4e281e303c204044df88110412412c8078229044e))) (q (ReplayFast.packedGroup 6 0x275a331c4d7139e263c6d1833b08d623fc09686430c321cec234846f0a4e2afc51b87930b9223f447985a10aae269c4c8833b0b361cec234846b0cc64304311819f26a23d422e1c5c31336135c4c7951b139d170e26b898f1482289c320959689af263c19d846908de277c31b85c3031e186431788f109ae290c44185a10b3e04b43cc80f101fe1dec47f8a270e52288a26bc73b036222242e189df0c6e0cec30c818f038a18bc47888d9033a26444c7846908de11ac26b8a431106168403b812d02721e4c07889d30786060a2e1c9a71a3a278c4ef8637134e263c19d88e3141a189438e85c3145e26144f448e393c6277c31b898f067611a423789eb0322279c46f88e311f623d45078625265603c42d04a0f931e11bc23589f70e9223fa4f3c991131e11a4236851d0a3e1c244f349eb93c6277c31b8991131e11a4236862f0aba237c28f89e7813a4ddc50c49e3934e182c9e449df916626e24c8c98f103e26422e1c98f067611a4237846b2656104407893730b4223c447d862f0b8606443cc8a2693a7263c19d89d313c603fc01189de93b31e4c44149918ada1992317c46f08da18dc458433b8c5e276419d8aa719aa2a5a317cd250c5d251e68e8abc910711bc23589468c5f0cec56493cd141e20742938641031e22cc560923d0ada19843118ac7156a157431c8a330aae368a19dc62f13b2220c54b8a0913b20cec515863f032222cc4ec8a990c6e44e42b68aa30aba15fc54a433b93b2244453d864309ce483c401856d154626444f381ab29360cec1eb81c101222a542ef95cd08a12646907856d09ce200c32188b313b22a641ae8a870872177c42589c3149a1c2c4c88a3e9107207c9fa862f1a4a283a317c8b3131e220c3178637272a2b02441ca47131e27ac1e18d25146610b440f8883100a2b1a441c18f08de11b430f8859110625a44b095870fdd291e4c78643272a26ca4f5c98f031e22cc6928ac113d618dc0e28a3311fe04b430f89be948718dc4df43778c2a147c1bb85a08abb11a4237846d0c36157251fc29915290cee384833b132228248cb8a4c8a07140c01048b38c7a22cc3128661134f207c4c7499188d211b430d940f287122ce4ec89a1116629644e748b39166271a4c7c9d9134122ce14c899113b228ec4d088b31306368c8c6898f0e4e11ac40f86650aae154c86e48b385321cec234846f08da18ec45988e5135a269ca03455d8e12157251dc18f12f926fe237846b137d28de4b3855f2c7128a631e9270944b14048b4858d03360664512814b09764f92512c05d003a125c2da4a21810e4c4a503c06b0c1127664ec8a06943f573450bc4410411281e14c89ac9403127c3ab49ff8ada476a414d4b7028e163441449fb882e443c055910d01621e724ecc9d9138d27c6234846f1b4e27be3c191fe928f251c9a949e5893a126c004967693c311a4237846d0c2a14741bb859e93b7040c0a149d98e7611a423687091026186c1ff8ddb12be23944d3851c939b11bc2368637274a35aa4d3c571134d0cee234846d06751cee2c0873a9387189420b910f0f8a44324cfc30728111fd62f796888e771fd44c1920f12fa270c39d81d112ed1cee3fa8983241e25f40c792f7139e190c4e1921d134617bc4cf8637137212bc39d49c98bde2b824e1cd2f134126fe4a388fd0b8926ee3bd87e30e0237724d8c8fd135f23cc2d049858c720644237846d186226124d4c4af250253624c2c8fd1309267e237846d135126763d392628feb267c14c899d0b025a8c33285ef0be2182c31289af0c7618e44e78581103a1fd454c49af832211bc23688b112ae26bc4be840b1bb6271a4d7d23d152926a64e389ad0c361c245e449a38c4646623fad4d90fea498a4cfc1c70b020644237846d2d460a64332860b0c4a283440c8a1914361c2431d8bc8933b160440186649323187c30d8a0c93171c24694433b8e120cea4c3c6212d4517ae9d185ea930b11bc23581310b8925fe32493e492f710349064959860e0ed4a9580c1264d15e62bc8d5292a71decb4940bd850602f2283c529249646c2007cd0d0c8a18a40ca858d0ba6498c25d806b22d2141c284800e928f11b4237885892771d944b2946e926b01b44a649318c8624be25585de8a6314c4b1a492587f65a7a48bc6330c6a317a476c64d0a0218ac0f2859d07ce0f7c2ef8011221916760ca859d0c1123ae0f2951291d3381c21d9547053523464688f13044e4012468c22504623baa090c01d0242049c0559616919f0114ac748cd882e06b2463c25505bd23161f09160913f07cc042405590320152443d18d111121c631f857f258d21264248871177a03fc5f9487181ee03ec617484998462f7407c8cb28def1bdcab746f9806e018490d804f29a91b46368811f1f61126635686f90041003e00784988ff3003c5fa47c5801e295a3dbc00f14d509fe007827e8f3b003c6154787801e2aa239cc00f17cd1c760078bc28023003c00840c9801e032238bc00f13911b2e00789c28d3f003c6544691801e26ea346c00f135d1a2600789a88d07003c4d1467b801e26722fec00f1321151e00788868a77003c3c344ab801e262a0a1c00f028511460078984871b003c4bf4389801e25621bcc00f128d0d8e007893a854f003c49a426b801e24c2121c00f11d10826007892e83cf003c49241e5801e) (q (ReplayFast.packedGroup 6 0xf0c57b81cd0ff526e658881c90ff74634594427197522eb421587fb1706203c0e781d503ae2ca45888af70c220ffc4d98b3f049a0b944ba8b652a222dd4af7830507362e848f9874f2936044445e809d2306367c193827092eb51ac42d809d12ea2e624d9c1d715ee075458881cf1652203c8cb8ba112522d94a888b7505d257ba494d4eb227a51ac08785ef0156114411183e101de050a3fdcbad08562ea431987fb16222eac405801912d2446c08e8b3f22222e64016c7090ae600b23fdc633031e074c0e48af7165210cc8b18b6508062eac40587fb12522cfa3fdc727049a0b9c3fd898d060a0314a5c8b748ffb10449d6479f8c961ff43cf824293630f0490849af8ada2eac3938488935b51ec57b49a9903e34724d3ca5116e9268600c8994933702b42284995a31a2d4a4c8c8192315263e68e8b98930733242dc497785ee0efc909465394a22eb226bc81f276912261ff881305da473a235c8bd2236376c14c8b9886ef1acc24d416782ce0ddc0e981d5039226844bb89831b0226e4318848910360a2c658812d08d512260b3818f06ee184c0ea89a10392260c0e989771b0226e424489cf139a54444cd446b8f2611aa244c37709ae059c1bb81c913060a2c096880319621e4c1bb816703aa0724244865306ee20442358ace91671e3c39447a18c962acc1218cc10ff9122652c88c9145511be3d587a1004111b62808dfa86db381c2c6864f11660db2235c1670c3e063c237846b08da12224c4c6271449261625785010afa535a4bfc13f01561eda25cc64509722fe42ec94952af522ae2198649115614f24bec14911d9251e0d1811b079e1f140f0806d12fd070e3248087038524162be8e1291e310cc1e186cb0411122e2c688470a02122c3e291d691db02b4059801c91c712ecb4448df813a526a46dc1ab07ae52d246cd1fd0b4921663c185a48c5f02440c292a5006e00722aec7b7031911a63f787f10f261c844d443cf8c9216343148195037a448c52a808707ce4afa0dac0d111d9059e0b3897d036a0ddc4dc846912ee201c2ae8983296a0f5c0d589b3079e170c4ca455d8c22201c319846f08da06440e788b110b226841e1891312ae25a4317818d030e195ca37932b129600dc03181410e4217c4315801d135a02ac2b683710ade536452744699372157440381cd0c66260c32484330a7a0cec2ef89b302a20f3c4ca846902320792234c649086653b419d89b3079e265413589ad0c2211a2459c55f0bb922ae3e285de910753ac0f2473b8132176a0dac97d02ce06d44e7873b11062b2c52c8a9c9107220c54c84e9103627b40e684d51469220e52c89a08e7706d44e081cf1372260c3ad81d712ed170e0a3810f15a906eea1c82e52bd905b62ca815102124c820b3c97d02ce05b42e181bb11060ddc31889a1135a2054234c73b08d211b432b8d11122a2624470841728fe147a441c1b5138206ec4a5809d0b8611a42368631135a1cec28f88e109d2245426b86568e7715cc4e341bb8c5e06d44e08111021e03c42e18631037626cc234846f08d6168447888fb2a721e4c39d89f113291cee4018815100e28ac6588aa68c5f043c08881b5138226cc4ca83cf09d2135a2e1c1b50c22170a0ddc191039e18ba0b6c16706ee05b46cb81bb039e26820ddc16d0222260c0d595cd037505b61bb816d1366260c42d8995079e200c40a84d704be2682331c433041105b61bb81910c62216c4d9816d132918be54b816d14f506eea4d83d9015a47ec228801d07ae4a940dd45eb887a03540dd43cf8c2e27c20b6c46908de11b430b87830bd5059e4bb83cf0262059c4fb8133140a10e49f5416786ee0f3c0b38131026605b40eb812d14562a1c21c885c82db04b4098816d2652260a0b6c12d02da0324aed8a3282db01b4030816d08d63c8226bc807139d0f3e0b38377079e18bc0eb89831342135c4d943cf8c5e198c4fb86110e76286c327846b08de18c42e289051156206ca8d8901140a1e4c44183cf0b761bac501473b9476290a317c631032218444df45db80a64a422e1c61b156d135e20884330ff10cee20884330e71059e0da89c1067611a40b38e770676059c2cd85bf08d6170c74584d70bb634c22e1c33b02ce11ac2e185db8c1a11a4237846b02da05cc4d88a148b873a2c26f8d3089af019cb3b85da82cf183431b846908de18bc4df88f102cd0cee4c289830676273c26b85c28cc7075c50445c3836a27042aec1d71341135e4be84d58dd6097a19dc33b06ef06d44e0433b8676273a0b3c1670b410cee0eb881b134106d626a84d7134e26444c7833b036a286c312937726560274078894708d211bc2368376836b263c293864109aa269c4c8846b0cca1cc433086230aae57fc5068a1912ce3dbc745855d036a27da26ac5c309ae22cc569866306761864234846f135e1352331c98f067622cc07c80ff13da522453e44d58b8622cc39d8aaf132211a423588db09aa1ba456745c981fe16822e1c4d70b8618e42e4866311b204c44fa48d9931e135c2e185c90c72198c09c8a91085e04b419d8619031e269c1db937307b227641c84663867618640c789be8b9318e419d8619031e263c4ec8abe8b870cec30c84d7134e26444c7846908de11ac23685c30cc6290455f87931a3a28bc51e87090a3a278446f878311f6288c2e494890266) (ReplayFast.packedGroup 6 0x4b406287210f260dae1bf836b16e9194e0ec843305c6103c230827105ee2d4c5d582e10e4e10ac2968b9922222c440e983c315ed14b6319881128d10b8e0ec82712bee2cfc0ec82e31752190c38e881f272a2c443758ba116ca21a44c742e3967e10240ec82710a5a2c440c781d315ee2eac08e8957222e0b8c5d68eb3103624645ba959916ca0c145a9824d2a3114b659f81d9175604744ab911705c62eb426ac81b09a90b8e4d081d8849f51d410c806f265107662968b2904e20b840ec8bad05c6093c3298b83039e071c20f8ba91622523c8cb8b651742237c3a54653849e07645d6852d1652103c3ce8ba90392194a3cec43528f5093e0ec8bad1652093c5c181cf038e2ea46138b10849f2cfc0ec8bad086a14b459484e910362c44a3b81c9049e2d92171c1d9175a14b4401879d170610d49f482e28f3b200c0ec8bad1652073c0e38ba90e622c42171cb3f03b22eb429682e30ca713a458842e3900614b40ec8bad086a51dc5b28b290392093e5d48641272a50ec5d0862310d22e620ecc52d165209c4170842d0ca60b8c0ec8b83039e2ea4a478b65049e465c5d083a70e95093e0ec830104e107beaad801c83b30b8c329852d165209c46cb8ba1134e2ea4a478b651b4e255c88b81d9167e0bdc3ce8baa83b3059c59482e30a5a194c6cb8ba1134e2ea4a478b651b4e255c88b946f1ade1b144ae889912c61e0c202939901e206740b2844503b221bc208842d032226dca418b75060a1e5c45b832f049e07bc48e49a785c6194c594842d0c7609c417089a705ee44445d58b53173226e63939468934f2cfc4d38b750a5a194c6cb8ba105c62ca45d5811d0e16255c4ae895f222e2264445801928de2d4c39089b916ca1e0c1ce944a937310c420883c3227a216c087946b2abe17b42f8818d07d249a47fc49af83d60e7480749a7975614b41db84090ca6365c5d082e3165209c4170811d0e16255c4ae895f222e226444580191ade2d4c3c9958d134e2d940f5878308e609cc04e83d1129603c419749a7885e065489e85f312f51e76a388b528ca714b45948b11038e2e0c0e48ba905c6102c13882e1247a0f0c2b6865322ca2eac5a987271276473c3748b990b062e3a329cb291622071c5c181c9175248f42b682e304e20b8459f8bab228e1c2c4af88390b021d9c37488888a73008cb46801e8a5b14b45948af703962e0c0e28b11082207345d4881f276a2dd40ae812f0a720e641df8b65060a56a46928ba08a73207c20893b516ea0e947e7452d96522bdc0e28b11039a2ea440189af05c720145d5427185c62e0c138852d0f3a523c5b28539175a194c46fc39b134d194e4dc852d04e21e74a478b650c4a194c5ba8305137e09c429c8bad05c62e0c34c8b29083e237a329c2710ca614e629682710f3a523c5b282e317060e9c1718b83084226e429682710f3a523c5b286250a722dd418288df137f444420b9197173244345d0861b2be1237e5d589b90a5a09c43ce948f16ca0b8c5c18b3f05e61c2c492874b117a2e848c188df08e514e65d5852d04e226e43ce948f16ca0b8c5c183bb0a72465c5d082f50e9514e65d5852d04e226e43ce948f16ca0b8c5c18b3f05e61c2c6d0874b20e21dec5d0871b2936044429c49b98f3a0b8c5c18271100620244d7c731175924c621e8ad10bbe04f406a47fba28e44fc492479d962214b413882e31706071c59493bb16ea0e8413882e317061a645d68809175610841ff879d1732376c4b188c1089a0bb44ca479d853209c2296c2e3170609c457b81cb03a22ca458881970c8618943ce87d508820a2c4b394ed13862cfc3fd8b75079624b470f841b07462eac2ff87870d22204c17992f516ca36843a592330ef614b45d047fb84e229443ce46958c4a4dd4886803f0d291e761718b83175a20241388af703a22c4431281cb1652190c3fd8b65075224c459f9111082e443c5cc910d007e02ac34a879d16ea2d4c18295a9174226bc89c493185c62e0c1d488090842074458881cb165209c45d58925117a446ca1c8a3917311fee1718b83101209c457b81d1162218940e58b2907fe10546e0937502321a545ba83a30ff644440558b990f3a2d4c5d582ed2bda376a3fdca390ff51ff638587748ff710549ba86251b82046434a8e2f14fe4c4a34ac4391262024442542e384e24be413882e3275a103434a87fd137d0b8e13892f90ff62bdc4dc89c1167e2d9457b82710e3a2ca4208881f2d56118c5ba815d086204bcb0d8b5303d60b8c7d749c193722d945d682710ff61c74594863b085a104440f96ab01164f9c5ba839916a604bc182820306ca22944b5939d175526e69e082708ff709c497c87fb137226fe5888af716ca03dc59f8271038a2ca447f8643103e4e540458125077224b40fb943d175526e65888af7038a2ca42198271081a4ef23fdc27116222bdc0e28b290866103c9de4271975209c43fd8b8312eb073c59481d715ee193c8978b75231a2d4c0ea8b11102a0ffc4dc8b3f049a0b944ba8b652bde0e6c5d091f32936287c45e809d1732460c388948a9373193c8978b75231a2d4c1458967232e2e844dc8b652bde0bb45d549b9a9d651ac04884508ff709c421a87fb162210449df47fb84e22ea40e98af710364f82138cba904e22d4c4dc8b83039e1fea4dcc27116a62ea421889b911ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7251ec0ab052900b60168a3d14b228d24ebc80710223192016ca3d03c2275c52b81e12222293452c968f29ee10ac53581cd005a2bea535c60f14462cb252ecb2d039a2bea52bcb1b039a2ba2526caf3039a2c9251fcaeb1437073458e49d7947a252450d8a3d1b2e444452c89d7147e2e9a4ebc1e1147a2964b47911113ae2d3c5a38b57144f15cc23849d7947a0f0c52781e11b2e29644eb968f129244442148a2714ba21b452b8a4d11a929764b7896128e2369c5b54a5791ee4742526ca4d0156291a527c1410206061a526c9491296233408185ef0be2291c12b809b018a29740db4a2788520784b47911116d22ecc6d3895712c2445c47b8d6f0fe21e4c3908db1144e23548e84a27a4c612bc52385ef144e55ea4ebcb2716362c7459789d71659292e41183f4948f00743db9490947b28f440a8a3d148720445c34a3d83c257ac4f38a1b082e0784af581ab222228f43238a43039e2c9c5928b1b163a2cb41768573091257bc390932f163d290e8888b7f170e15cc0f08b210c6a2d7420b95eb035611c45c04a3d83c2444451e81cf164a2cbc58d8b1d165a0fe417685732841290625b801c947b0784af5841703562d2c5c08b5d16422e245c389d328e128ae4f38a1ba27a48d4a3585ef01560074441c14b11c5097e319847083c3065c32494bb1436105c88881e1087a095489185df019e021c05894eb034e233402285f3053a0fd49bf936883c3286c0f08883100628ac12f8a35900e20445d948839b02192419d8a35147a14f4a5d8a59174e2dec3b4888316d528f626a8afc946b28d4324853d22220cec30894bb110628f451fcb51172e2d8c5d284052c46006251ec633148228f451f8b4694832dc43b48b60947f18cc51e8a2316d128f63b484710ae62de251ac53d0c920cec3088d8129762bb457a888315d60e7451a4a3b900e20446034a2b910614f20f0ca2b03c2200c51d81d7101e232457e4a3b90060f3c4648b88879f1f9c51741e19456286c88881e103ae2bcc3078a3b29762bb420b8649224606f41e783e302a2055457a891d003a02c4a7581a715d61e0c07883050736500251dc88315d628dc57a911115e6183ca5d8aed073628d251bc4170c5223344a3c947221928d6a5d8aed060a105c3248783280203c488681a70bde02ac05881e5010e03bc1f085de83c32bbc0f094bb16da192489181bd079e0f8c5c0891d010e53ac3b48b5c83c352ec5b68aef082e035c44181e116ba2e043b4c39f0ed10f3e6ba83ce946705b4a75838d03ca055404388231239220e0b68882945f20544038b889457286c4f38a2480db279ca5b81470bb22f9492e806d0bde0074513c09111992896a5a83e1296e051c068814313b642aa511c0190ae61af250dd18d14363c2ca5d94b7018a1d6c50f8a1b1e1652dc062875b297607545b68b4b1712080c50c8b86943752ec6c0853d018a296450f81d315fa2bb45748a1b15f5287e5818b07162e2c5450dc20314330bac39391270031283e00a8009024d2836390957a8d9300e43644a0981620072502c43d04aa105c4f384810bd6035422894fb2245120609e81030901280e206947a93f7530c4b542438f16090c46fc27f11bd27de33b92f28b07188c32c8583140d260e3e688770fa51a5e17b8255081e1a5c14a86b10d9a260a4fac727049a083c4ab49f1860a50ca4f6cda30aae48f24f5c62513ce105c027910d0026276a4f4c5eb0bee040c98d49e7882e582a4f1c3c322c92786926893e93bf1c9c4c649d991da45f24ebc01913a7459c6d349cf815617bc0a1845101dd13ce17b84f2905b20b4484499b8c9a573431581b525fa266c52a49598826065c1838145087252e412c868912b127361e1881b2da90a1613e828507e9271e2f68e2e9383043c0c34949821a02c44a547ff8c861104ada87fe920f207c9f347858f0a252448349bf8fae46e20b3c62513f5015e0b38056800f059c00340f382ce03ca106c167041920c60b388309213059c484467182ce19c2483c167120d20b60b3882c904f059c41349bb84ae12aa4dbc4170d2926ce30b87832b7d26b62c084f8934f4394b1a90c493434d448e592f4932b105434a426fa236572c13791f0931f105c3fc426f8bc209ba4bac0d52ab5247628494f891bf1ed470348b7902a33ca3cec30527c5194e215961e88d753bc135436b93761f82171c4351036517a138c0f11ba507660ec8653175209c434c8bac84e3194c5d4836b17060ffc0ec827105c2202421082e315ee4eec5ba89ab0ca62ea41b58bab170620241ff846a85c72eac1b58b83084220243298ba907fe0b8c0ec827105c20744588841722221a545cc8b751bb60e8c8ab465386d62e0c17181d912ea2eb44d9899486d70b8c0ec827105c210cc20782f716a6194c6d188ff018a04b43ce8bad0a4e2afc40e87210f2611841cc836a8f3b194c40f82e3175620140ec8653081e10cc4d681d9086611841cc86430dd64e249da8b6517421da45ba46539752194c3ce881b17591e761388ba90ca6116c1718bab10220bdc5a981d905c20064393842b12d225ac4b6852d223622944498b9922222c440e9913315ee1dec3ce8b652a222dd4101839d060a0ae41b280c510df04b4994479d83b210cc81882088ca70b8c13882f716a6103c0ec843305c211841cc8653175a0a2c4b380c31962) (ReplayFast.packedGroup 6 0x22e4a2645e9900e07340168a5d0bd22c6210ec21d15fa18cc0168ae70812334457d4d3788163342609c573141508760e9821d29762c1c0168b1516022c5c211872705ce14b22f4c5730e4e17a210ec1cd03a6304460985730e12202c10e4d3195d2349e0e98b029a3f02744a54d1b977207245e34d198ae62d5a650c8071022328268ad43916853426a1c8b44905b2c5c0528b448927124c41681d715e53346402962495b7208c56d45839006160a3fdc8130ff51be637c926893b704344ed44938a16124a23fc81308fd2f2620b8bc8959f0654ae34a9b88062b3a1a1c343153527061de89c093330b9c4cc497b885e25ea667c7d7199d2af62138cd088cf28bc2334a8b883e2af2171c40d05c5253e322894e83bf1104545400783be001a680c3fb1a3133f64098da0842f079c10b4cd18266334266fc63f19bd124e249882d03ae33ce2b98afa99d300b459d482d89262e1c2b98b7e88ff1c24ae5446f8f5e11ba23ec47f08fa20b2116c24d0459339e0528b3698bf1dac3c24c1587f630520ddc3ff0375124e24995ea8bd3102417391ce8927124c0168a2f18bd124ea5d84931191162e3c1839f060a03ec2f4420d8b160832116c407031e0c141164cb3882a04640d34c8b8e12322a655cb9d173e1c9c5a74c5f952e075c5bf8b892ca22cda54bcafd15ce59445794a8d932659d252ad12307c62a3452a499384a61e340104493abd6317c2578cab0c8a065c4c984930baa331c6de85df0bde18043da83e107ae55ac54b44938ca232ac62f899304a6054441084af0f4e124a655c6451966317c2c9865110421e9c4ce8dbd0b2a124c4b395ea98bf317c01686510b0a32aa4c9c6511325331e3de85d899871ef49404cab91aa32aa659c4af2312317c01683c51966022477b4cb38f8e02249bc88d099571c6c99f8ca99906420262fc02d05f131663de85d686db055c3d8836c985f462461796889847109c62c46ed807a128a25ac4b50dda308a62cc42b1691292eafd8a4a985f4624b214c2b8fb2552a611c7ab0dc52fe65d98573173d2b860a08ae097eb1e4c2e94bf38d4a56225f3c647265d2f769a796869793042c50440838b1a2f0c5de8082978700f401c85b4977b018c03393e4975b12bc8a24bab8f6a16da5d4c6450bbe2e860a881e48af315e47fb903d0452420a3bbc3f50eee57ec2eb4b298bde17b45fc48d191a22ca411e82311fd12346468904488eb1eac23a4b99807a5a425c7d0a9044a4152063c673018d180e3018776970719fc3784b75a66217625b2d23f123d21e60cc88788c0f1db43034b538a96182259fd509034d2ca64688efc96233e8479181691fad123e24784f495ef48dc0348a7895bf019c2ea47778c021ddc1fa4adb803a282404d491d84ae2472237c46f2bf6096256bc003081e09f49ac46d5a3121eec36a96130bb12a261018a8895a745b4adf4acf860a03dcade4a43902a290a565ccc7198a11ec6614ac989de00f427b4ac78826452a38cc71925d92b160a394b70d122b52560c41b083a2d220fac1f504fd29ce24d86b314e52af6210841b18a12ade23c8540956b0eec5164a93aba61eac5494a91807a4c0a35cc03b0d711cae0cc95348ddf2a44057801c8927547470381e50aae1cac13f84930dde13ba26dc4db161e2bd407b8b6294631f5412a8a309567105c5048823021a06ba54ec3a707422d6a169c2d31539267e1da899e955f12bc94b4aa99702369c5ae4aa794122332551caa31b592a962f7926e95474fdc8dd4aa18b1a5a2254ec307072d2a46548801c86a30d443dc83489537000c7fa4a99884210acb4b4a8f81562a3a54bc1e50b2a1564b4446ef8dda1bbc0104a958f761762549c58d0a7611bc24a96c89523208c2824a8f8162021a546c5f101352a1e25d918e950b55ecb444a7d8156050253dc14d01bd05060a58140941302ac5044a41829617540338184943f1e4c53c469799d2369c65540d58c9210f489185df02a203520f0c60d0c1e3162016c65103c200b4612869714b2275c0e48989962e202c58a469783c219440168c2514b219440f0802d184a33dc4f181e1005a26240e48a41160a072458b8b03162a51c44b788f70e4e10b431a865119ee27cc50f80c505d614b45868697108e2c3c444857523a129064c481c9005a2c0c58b81e10ca233dc58a947112d622940e48b03162e10b44f98a1f160e06cc515c39d060a115a4c4c1e10ca200b46128a5903c219440168c2519ee2cb41e19165165e2c6c00c896922362bfc2058ddb164a25bc47b865119ee5a3c30889f3163e080c50c80c50cae15d442388888d7f080cabc46978b1a189c63b43cf8c8a2622016c1e122220f3c526802d2bd64f9c401916505ee10c412a841714b225dcb5587bd2d1e53dc51f8a5d0d2e10b42028ddb12ae21ac88b87f10e4212e4721469783c244441e78a4d005a57ac9f38a5d0ae625dc51f8a592d1e45943e1880308e21014593858d0c521a5c2d9809d08f21d621e7c02d0d7e200c9f38815079e527c5c446bf805a278c20b81ab222228ac35f81cf170e2e045bf8b5d0ae618d423846bf83c22c840f08a2b163a105c0d58b27005a369ca4c896111ee255c88b8417035607845939111164a279c016968f165e29ac35f88890f262b746d88a4094f312ec2ec44b7803a12dc3de8a4694d715bc8e841418282)) (q (ReplayFast.packedGroup 6 0x102c5dc4db983e600726dac721124d366e2c686210c86230c56880cf01aa014c95485da97e31c445f8943897eb539ca1c4bf19bca257a42ccaf315de2be457d8859231a2ba442c86990c8610745f88db50e4e0ffc30d8cd108fe122431b89571b36076488b96a3095e1fb42f78bf49b6b1a6457e41dfa3e622ec44688a103bd21665778af315ca37a43128afb083e0ffc40987091bb6258c46096a31112366c42c8af5122203745754daf9032030a6bdca511af522fe45f943e90b3186c23f895f11ca257447a881307fe189423d851d0eb2179c04e81ad25ea1054078885915d536ae3938926917f22fc60a4da98c7633422b3c9350acd3696321939497b30e841d38bd89b4318842db4d9f87b6096c7194d9d85e62b9a6cdc57115e1366657482ed15dd364e57180a515cd113e202844e9b23105c39c4d7b9032030c66986251af511a62c08468980f28248874bf19b222fc44098c069b2320144048bee9b1f186c23f4d7b8c9e11043ea89670ab60f2a155d3c7055535e63278441051653b49a64023804635e40eb8b7e9af335e441584d51af5362e04e8d878e1604749268d509057008c4158b9e9a8f0274239482b8046075c5bf8023100e18cc10e882b1a8e07645b88d6b06ba04cc3cc896b16c220dc488914d172d36168b3811c905736140118d7b1a8e201c415918d086618cc5a7939d12d2446c08e8b3b0c9a263ca8985df172e0344017897329d62d826c2c0231739360e3bd82589aff25ac41b914c9af7008c5264d799a8e008e0118a431af2008c6bd84d5146935ee01181d310222c526bcc023102229726b8c8fd0b8d359620693b49ab711ec7e84d5582661e648a64c57a2fe4532567c95728262572335c7832b850966209819708720ed418394152ad60d2c12c928306860304335402383ae008a51fc7a90d461b0474f8e0683eb105c6b2402383ea28fc011821d03b218c46ad40238046135441586311aa928fe10e81cd03ea28fc62a8631159e15cc62b4a3f80460b8c10e81d90c6228fa6b6c57327850c460998131163d07d6011860f043a07346b68d711e162444a7581d916422e0431884410c9e259c14594ed025a2e1c2b987090cae244c48a88fb223635643ee87930ef607940688e07062207d43464d719ada0734011821d1e16105c0ec8b5d16421104327873912e62e026b6c023043a0b8c6b881d30c1e07645828b150c6235b26b8c1d90c62135451fc60f14ba28fc6b6c5731ad34f0cad144578846115a6b3c7c7207d3596220864f0e7133d612d8d089377208c6f9402383ae008a475c3e907b60d32335c9bb0cd50bbe1fc82ef03d655d41e883288047008c5c488eb043a008c67a8d5a9abf46345a54d5b966e124c5c348eb843a008c0ec81cd19ea23ac0ca860f16422e1c2b986571226245488b911b1ad600645b68b4b03c6263c5544d5390f2049a4c7c439131d23ae7858023804623ac10e81d90c622d145fc8d1091d708740af81d90c62183ca7b8bf91766195c48a911b0e12568c3ee8b6b0ef60efca75801b0c9a23aa59fcad70695115e1d2845682bf074c58b40239aa608740ec802308662cfc6418d5b1222357c2b98d651a2a2d0c326918d001a0024659895f0812177c5ab815f013a222c126911505c209da6afc6330c1e195c4898915222e446c68a8019231a34445984b3f843a076401186330c1e357c48894eb1aca195c4bb8b3e9acb10cc3198573174a19342c495130bbe034409684ab16f235ac3cc9422967f244420881951226245488b88f31ad6355c88a83b1060e4b3459f8ad701e20d2c3bd914f16a200645d24d5f843a07640118d5b88661044319860f1ab6195c8c68d5e9ab715cc6ad4d5f922a446c48991171abe2d5cad18b469abf00646adcb6912e61fe45d24d5796f200645a44023839a18cc0118b191aae3442011c60f039a18cc01186571aaf15cc59640239226445c6b58b1f07724594596801914ad007e011801f053601bc92095449aab074c5808d110ae62c526a9cd530ae6074c58a4d53909e18cc30786571226445c0e98b1500324634693482b843a076223ec82b08f9354617884729a9f1c849714d4da44e0b7a10ec2dd043a46345264d4983d609ca6a3c1d31619351640188c908cd35062e887c8952f0fec1fc8b3285bb08748c682dd1a822b9251dd2632af617bc717480b9a1a14ea16ecd41043a073c54b880305ba2fbc405949f17e10b7610e843110060b7451d4a97843a52646a0802d19e62a5a6a1c2f103d63fea6a0c21d1a82200c0e6949f13ad31063888c409a833504a4c821c9a8300b40e68a5d2d1e124c58c4d09886e483261ecaff014a2c62567cd111879124e2b98d10843b124c52c821c8557108c155421d843a34245678b4e9a1308745cf4acf843a124c526853d018a18cc674824d100e2e74655899985ce2632155c2031ca9087610e8b59043a3464016863316ae2cc44058d10843b124c10e82ab0a7a031457e802d15f600644b6889313322b9a2f4c4fb159d0aaea7b88070c6608740168ae71826297210eca35092608742f482ab0c920cec29e94bb086600b46848bf919062e9c5bd896111721da404e8b6b19662ea2155c807085618cc29e8411005a320c71785f1055615cc0fd42ab805a18cc68a8b4312ae445c68887f10ada0aac46a45e98bd253da45cc60f11ee) (q (ReplayFast.packedGroup 6 0x1dec3e08ee50f6e2e542ba918088d710cca3b8d8103b2200c1e08ca512b2093c33190310ef61ed423593ab003111ae5bc87990406417a185c3c90dce2e24517846b005a07644ac83eb170e2db400c879912d620dc4b4911b005a076420983c10ca22084185913317021dec6ac9031025a24ac428446b945e0fac59b8b8710e600621f5c46b086651dc8b183bd0e4a0fac17d8959049e30a41018663206207cc3e090451fd208fc82c43eb8e4a10cca3b8d81077a10340cb8651194a25641278c390cc61934005800d022640c40f9912324221e243c787b50f820d240c689fd0b3218b4acf83eb0ab237342ad86e3093130e66c0843328ee200c4ac8c3912d2446c1de8663022640c40f980b50ef6373438091ee921f0ef421981170f1e326c8988dd3121e53b40424ca588660bec8b14725877a44f442d810f28d624a42f687252a2511ae2358b0890a30d34082838c88d70f04087946b08d6583c495446b882a0f04494955e8793214437383c910061bac3738851145e0f261e48aef079211ac7858023170e00644b4911b2222047459b446b97120f2620683bf07922b8c7138e290866235c206864d2a26177ca7680d10bfa252c65283af26990f26219802308d638b43268611077e10342198d85162a1c9c00c896912da446c449845d22460b84062951505720f2410187e11b062c1a716c023086611ac58b4e29886611aa713c8ab0439389621983b11c4358bca594d85962a2c046c2801894332c5408e8b00915718ac99588ab035921460ce864d03a63c2c57e8afb0866103489185df018a034450c820304022bb418383b1236600bc23087b52ad5122e428806b0afa122c52f4d218c661c9c386946685a711046908be70f62055c1694c3980322de46b58c3884af095c2824e15806e491a407c7991ad64e1c6ac46e783aa1b9c4078b471606205442d85c312522d3c0ec8b310c6226c668c8d10901f0754373880f005a07644d88b0513ce385450b8b6a9c2b0ffc40a95111c2e2d6a4d8c1d51252388458b88df92ce11041e08e1504121a2481889b10f12237a710c1d507fe20544ac8b07005a076470bc2e91c2d203e0ea86e707fe203c5998b05102a38845b58eb313362d8454e81ba9c4318cc4cd8e1996c233445b4480f8dce11141e0880f1c32216c087946b227a18442f68e211c471c948914e21a8d6027442d83e10882064c5a29649173e1decb204e1987fe10740ea8b01162e0b9469d8b07102a07545808611162a1c2c225480f8dce111432887e7101e386417e933f10421c6c70ecc83212938661ff81d510b62c041728ac503b2203c0ea864d225e2c1c70bc3a112350c2e1e0878f14ce4f6c3e987cd0616407a70ac4410f3e26c40898a16902f2e9c6b58b728e4b49a40c646e78e4a075c3738ae903ae1114785891115ea183440b8e1515ce00b488881d915e618c4679847fa78611fa70ac415023a1c2c4ab895f222e222c00c948b15fa027414589671966069c07281e490031ea4400472583ae2bea373c1d715d5117e373872508bd07fe7c88321064a3fec0ff90929c2758648b84e0f88020934214939314d938262008429062d381631d81390f32503218dc61f08020294702943912ae2584457883b0635099e1828401117a099c44b832a9c0b1c4405295432871099e45d88bd115e446c1334e03aa3e09ca700c403049a451c0f5870b277137b609f953097831014a58492f880a446c5e04317849a1c2c18c831704ca37b2442c439125d0c6644283191bfb552413945038a8246dc24a85029bf709bc45e40ef87b203ba6fcc00d0012058a124cf1702e63e6211ac235049208fc1129062849340bc1198fec846b42dc8048229209108c611a8231046609247804231a0c608c479a423d9bf237ec11e823f1e6937ee78b8241216d37e6804902f04923bba11ad0b71e2e08d48244df5ad2a3c8a6f9c047093d355679590f1046a416a62bc6371aa90c36186810727f52af631b8abd0f3204cc62b4a659ade25ac4528a649be3194c4b44def87764a1a6f6c2e726c137ae9db896c838714240e14de78746246a558c571156122fe1fd88be9bcb0ecc5fe4de387fe0e6c137967886af224c1ab82b69bc318ec21581390f32575ca2a896d07a24eda2e4c5890b913766af383c71235375e950957b0c8a33ac542491b8842246a6eac3050736579a6e7c43b2b61112e1d094188893112c2244bff97fe4252224c44920e12ffe22390ba93570bd44d54bfd860e558a5efc09d28d5200621d91b3264e3a7c4004bd58ae24a8a5dfc1050226007242ccaf910b2373c6ea8dd717fa27b45ff871d177e368c31e918d17aa1c9c402881f272a1bac3328bfb17be04942ab95f49baf37546e78dd71b4652ec38e918d0c7a2bec5718c2315d21c2430e840b100a1c9c3f18957222e1fb43c9881f271e19942f785530ba5371e2c08dc69b9f2bcc57d8de1100a3784572863b1bb2207c57d87091b9d37866ea8a5915f9377e31294809bb31894a408dd595e6349457d81d91baa18dc40f93cd0e1220146e7cdcf27ce2b8c69b8ae89bab37546ebcafd13db27b42934dd5903e4f3457e84350c822afcacb82e30e120d4c57a879f024a479457584db1ef61e0c3568f7c9b9f1c6c05f8d931ebd29d61268a749b97459c9ce4dc98816249a6e3c4af1b8748b492f4dbf880a) (ReplayFast.packedGroup 6 0xfbe0d88c0e84a7073431a81b1062a094c48883ef0ad22974a7b8ae708121c2c08e892b124e2584444872111ee14b4348857d01b23742296c7470cad0fbe12981b1062a0fbc0d784b58b7e27021f7c253021e252c42d8c83013a44f42f685ef077e10340d88431242630844e0955f05c2063456a83e924d233ac16f872107de10b4a3789692306446c25a827503d2254c1a744b599d214b45a143ef97662d145fc8b9f0812473a129c1b1109e0efc20681c90c6a06c418a8b1714322a245808b15085a10244ab87510e1621ac88b84312426249c6b78a490e421e4c58780271256222473e825303b230e4583830724f60e2456c425384a629ec1658dbd181612e438d84b507de1bfa61cc139101d30a609c8b069843043c20a8195060e10dc40a8c6893830f04087894b10b655a4b398bfd02c62702399cc8b19091cb61e082530f4e397c399872d06c6264caac87ce94f71ebc53d48eb9842043c20a9561295623ac1f0803b03ce0c04a314c21821e105418383b32ac1307e1a5800317bd30762be836a9837010c9fb4c0b8c8a4a84162957b19d52f7e1839503153e2efa5e5c0692aa92a7e0cd8cf494af51ac42d96732ad2058a282c7890a090d161a292e6945f33b46b58cc4803f0c1c206801e920b140448248478916076238fc2f505e22cda348c62b0e3e1a42165c847059626120f7c2c5042607ba50bc3071a12282e001834a8a0b1e3428283630185275e26490d893133cc477085c11e41205693d83888a0b1e343c487b50a0912d612984b500411d4e7eb85c121a91d1e6798af28e831d4c3a0874721e11d4e87d875321e5201e86885c11fa114161b18e0684b7096c2824569835e265c0f995eb05c615a4a7b8611100e213c3188a5d281625a44b7911b11ee047432b8ae719e64444526447f902a15cc23f4569abd60b8c41581cd165a213c8888a2e85bb19dc33987b283f71f543258568835f07640d7899703e6285c4eb81c90852064428582dd077a10340168a591312043ca358a35013a07ec13c8b4283f728d4016850b190618d42b989e103f62d124c4c989162a2c041e48b1684f3093413c49d7805a29644eb8b2d0ae65a3c58c8a0b165d09e6a1c84090e2209e250bc1af132e295c50b81c914b22a7c42d81c9005a2a2254fcb9d161a33a45ef89e09513361458b4a1794ae06bc4cb81f3005a087432881cd19ee2bec50b8ae694af06bc4cb81f314ad20d641a811c94af2c9452c8283805a2cb44eb828311122c6451fd68f12550a0e0168847130a03143908b192d1e0a0c5974a2f9632285e8be809d13c127f65e581d31821278612682e713c2047213cc95712be22bc4458303205609e245bc1cf16491bd604e846c88d70ed4ad041af83e606bc40888b71006094cb37821d078228bc37a846b153d06be0ec81f3035e2e1c0e78b2c835f265c0f989fd2cde303c10e83c105da1944087802d05fa1c6c50b81af1042387250bc6510b0a235483f41af8f4e1054129899d1cfa17bc2ff827f035e3aecab949fd83e62c8431a89fd005a2cdc2498b7e93fb07ccb3749b18e1610246d54997968e1d463a881f312b20b8c4008b5910b6043c4a58807169e02744d8802d123234645ab81d9132e2d224d8c95910022c6c42d8b4f05c62d64403863513622cc24cbc70913ba22e44b749599636073c5a544939022124a4aac0c51a9d24ae308811d0aea4f0a48cd13d0be6043c0ca83bd081a10bc18385cb050a0eba400cb1b03922c0a05ed577012602f23a8c1f314ad1b9e0e681d318150a4e149871283e724ac0f986e7168e1d445a58d8103b22464652895912aa2d5c5ac8b49169e27748b3880092ab1c946528959123210cca3b88031b0207641de8c1d183e306c610870913ba25a488d91ef2582198a487cd6d13151d465a584331b0251dc0ec88030c6224646528959121e2d645a88b490b1235ac3cc8750925707cc5a3892b03e6265c4aa882b15d125565748ca116ae255459891111a4d25565ac811d12ae445c693840d1c4e25540ec89999ad62d224cbc2e312552556712826a925707cc3738b4a900320444c542bb8e4e0a0e126899883e707cc373828305762d74207885103e60a0c15d86e716ba00b40ec8b6b16d22004175896b12da229444984330c9a54442ef912316b604b40628799151121be20788519036577215dc1f3057620445b442bb850607cc3738b5d166609345b4885110de193c759896716b60314211811d12ae223415d8721103633e2437c1f316d2214414186e716ba36040ec863108662ccc1268b6b0e4e25544c64283850607cc373855909aa2d72141c1f30dce2d7414186e30ab121461738b3290032dac00c8b688dc71934208890d036a544a316c33d1e7a3bda2adc43311ad156657581d316090a0e4158aea83e715640f988df050515660f9828312320a0c0f986e7267e34ec4b380c5166e2db45c3824d0846080c689811c89330f04087946b2c1e285a235c78d04fd0d4617586e90ec90a0e0f982e303e6193c22087d5032e3c2c4b3828b29da1054adb80d1043a17f40d3846b147e53ac4958997050635e434683510f8632c2235c64f14fe0ed440043eb85720f44062886f28a90f261738d208617067c2d041f38dce0f241f583c1061610cc6c0947703b2200c318846b176632944ac824f0cc6002c006903103e6)))) (q (q (ReplayFast.packedGroup 6 0x12e24885b926b6012a242c71b0ca232a4220820912ce16142ab94f30d950a9e24282a71c0d1e2e11681af0487065c3278ccf0882090c22085150411121615384848efb0514ac042f98a2a1c5a0d7c1af102e1df411681af03b2236c0a38a5f05f25964b1d42f9845a06bc0ec858d0c92051c2ea928b296e154c99f82f920fd1df60d7822d032e211a3bac305073603f23a8c305073633fa314c1110c52496c2da878b2cfd1cd6a888b6c87ef1b2c33143c9a31a2c0a15dc70918e106be0d7822d293602746cb82bb07920fdc5ce8b43170e2fc4329d18d16ad0fde11681ab07ee18c43298b3b19a246345984653845a320ca4d809d03560fdc6cb86310eea4634a8881f3267e2d2c3298b488bd746345a743c9845a526c04e8bb3168a27848c68b58835f193415d8631231a44bc0f985eb031e100c3a8877d07922d0c5ab81af16f10f268c681f3080618c411683c919a22cc21e4c573231a19348978c2307921c340ea8b4b11e21cd23becb3b19562d3c53a8b708ea32ecc5a2847d13c22d622f5cb17162a2c045868c13160511f64168b9e8577266c23e86310bd610cc326918d2a22448c5bd80c5166a2de415d8b488e6b18c46dd892b169917ae2f5847d0c9a44bc0ea8b6c8bd75a7423ed18d03e611f41aa822d003e17ac0ea818f06e22e1c59b8a81169518be17d846288fb0d54116801f231a11f42f5c3c30cc6145417d96d5049e1f04316447d88fa0dc228ac115092e16e218dc24d031e0c6a278c39d2449097e1fc8652845b08b412f84d5231a266c99f82fd09031c6c641908484bf1cd48c681f304be2e9c59e8b9716a218cc2008cd11749097e3a88735231a097c0ec822d047352dc0a38a25001a0434317823884bf54442c481f30c1a097c2028da70f06255c4ae895f222e23d44458d6b0b3e2d245b88b350a2e1454a464451a25e05141dd84f10bda0434af181a881df5734077813d12ea1142077c43d0bd6177c08184810bee03ba3a8c7510efa36045c4477d8e6a07648c681f30c622fe42384751a31a11140f9951116b25924af78b7a8e6b266c11644f1a25e05144f443e5903657e2116c3e5045a3acc2788b3d231a07cc39a818f172e2dcc3a88b508e6b2c3c278c22d0eb646340f9879b231a08b41f28c33139a13c2116c01f045a2cf4587818f03aa2d8c5c08d8103b2463439a422d87ca1df48c681f3045a36043cdc1d90d231624348422d83aa007c1b88b3716ba2dfc326918d225e2d2c5b68a9904591df63be879b1612205e6c081d88f371df45849511086619342ef812d162e203c583477d803e2c14580918d16060b94a8895ef160d1d46126842306351d3617286538736246a1f2c611003e0f940c781d50ca63acc3a68b3d16c62e045b98407060a3acc5b98967018a206c9f080c305c25664390953f16a11d361f2865303aa1d6c00f853f03b216243488b5c8e6b2d44a888ba716e637c440b472fa9760762329c3e503aa063c00f8653167a2d8c5d38b81174a36040ec918d2a222d445408b728ca70f940ea801f0ca636040ec8589231a07cc348c0ff0d15194e1b88aa9170e18cc4ab9117273a357a1f2cb0f07ca13c429fd18d139913c63ad81d90b1218c4145813d025a259c00f8b051432255c4ae878308e223ec47a859f0ada285423c84c103ca1294b1d807f09e10f9658783e52a222c5c8c681f31b0207646d38957222e35ac58343e586e20f940ec94b50832051ca5b801f160a18cc6d3878308e2255c4ae856d222e23d43f7879324ba2f94552827b0b0e167c2d1847901e218bc29f43e586e254441f28d6b12d2446c8c68da703e511f66b58969223628620d7c65329a5007e3088315003e06bc23e45c5862a11f62b4918d2bd506be0d7831504f106be23e885b062a17140d7946b2ad259cc08783c117fa16fc42145c588fa30841e0810f030e295ca35885b2ce60634934913d0be2007c328871b078255cc3978735132623aa27fc11300fe063223ec01f062a09e460743e596da07545834371962e07545c4401f862a0dc42b4918d003d094e4fd8d6a82bf057c57e401f862a0dc42b48431081a094c58c884f032a0efc171921308c22cbc59682e108121c2c08e895712be445c44583e503b2277458f801f060e1ed4505948687cb04744af888b12ae445c427821d22fa027449f83cd07ca1c8448883150ad20874348850101b252821b8c31504f20dc21f7c409223d0dc612982e32d1e2c6418a8b2d023a255c88b83710ea24e74597437184a62c64596870b05c60ef420684312426009c1b88b2d023a255c88b968f09262c944958889165e2c7c16589dd03b10dc6183950324f60e2456c8e73142d09e68c681f284a706c431a81cd039e09e41298bcd2cde2fac2498bee84a709e40e7837112222e041b881b104f2094c0e7863507de0f0489e85ef021e59bc5bf943912c223dc5358889133a061c5fe8a5687df09e40e78b3680b704e42c48635032215cc384865711724d1c489891512c213fc27e886b11f623846ed91ef1f2e35642e28bd50a420f1c3be874d0f36016c23e437187de09e61718253839e07341298aef12a6094c4e0842d28d6027489e85ef0782043c48881b12cde10540e7863503222e045bf8b3706e209e44ab89611696445c47b8c211ade29ac5b68793111230e493181d89383073c5c4495384a6) (q (ReplayFast.packedGroup 6 0x7846cb804b090a04744af888b03de100438581eb05e209cc1e88a6d003e0f0c23f895d113217a43658271163e04fc19582cb16350cae3db912900390b2e025805903c2365c0f7860f013a165a138c39d06564024194877b04e21c6a0f7c01f009601640f08d9707a507860f08b3d03c22d0c0f082cb0a1a01642748525168a016431a8da712ae445c9ce8b310822007cb0d946f0e4211c42b9857516762ce40f78985166a30e40ec4525803e2cca286c2cb03c20bba249c3db27350bbe0e48b00859707840258b1883c3012c0f08059059613a448b801f164e2d8c3088ba509d22e9c216840108220f0c385811d1362249c4ab895f16a21c8488b888b08621fbc46b879305c207ac6c38273013a092c49981a70b2e17b42f88103021a079c0d78ff8859707840258b2703922c3a141c57d20410786286828303c201641e186350322104400f82cb09260bbc0ec8a4f102e1c6c641961b2dad0bbe30685890d1e11c407882ef0f29124e16580590786124c0ec8a4f102e1c6c29245cb973e4e745a7452580b20f0c165849303b2293c40b870b1b4e257444c87830822007cb0d85250ae6172c17d8d428b970f0c527843111ae0b8441a86e50e16361c11e809d0b2e1eda292c2db155e2dc2249c5250d1d0b2e204805909d20f0c208860d003e2da45b5870b13620474493899712ae1c84218911711ae586c6b787930926076425782cb1475124e2748b6b0c1a26c44cb86351872124c5ad8b6103df10449da85cb0c5657348be910d015a040c0d787b703de1eec81f478b813a278458d450d85061e2c025850d00b1205eae6917d015a291a286c4e907861044596968f165e1e0c6d3870b12ae257488b88991b6e2c6c286852581e2347c6c3428385060164025801f07a6205c40d81c9162a1e0c3858524902f007c025805903c20a0c1e98635090a07245448b171606205c2498b0c902f369c4ab91171ade1e4c0e484850e16100430689270e4210c41e1898503b230e43478b0701e237b40c6860f00fe1edc04e81e704b50a0e02c804b003e0a0a307cd8709090a0e1e1860d165a2bfc58e84090f0621a4385811d031e03fc592895d12c21a3c44c883b03b2068452c8b2f05062c6c218850d07b220fc58f8427060a500c132832e8a1b10c4204845d05c207aca518dfc83c314340f0801f0096016427488890c1e0f0c527819500d65a3c3148da7125611c44ab8bb311aa445c322862b22fa23b4280946f0c125794a96460f947e2da2286c04b00b207842748c6303b2007c444860f12561a3c28680f10f2b49cc5ce462992562cb2307c88912562da20f0c0590096078452c85e9911228fc242cb2d03922c520f0c48500960764318888903c207244958b1483c3076431881e08a4b441ca539100890b007c02583d387a62c7223fd37d1e7a06321e9c1c916090c361e1818a85df50e44ab910b0c5107860f0892b18c21a4462e41e19256304202cc1e1166e0bbc30781e1061a50e4388895f11ca0f4c02c8b81022236b40d5929108f20f7c04e85e90a490166025830d00b2078417787112872257c472896111ee0f4c23f895d1132007c5ae8783095e4a5c16d8b6c88ff222428e847f17010f4e177804b03c20c3400f83d317020444948809d090914362b78d10890b2d746c38b8687a70f4c0ec943912ba23d44ab860f0b1234445908b5d03221e0c28643d38c6218d462a42ef83c201645bf42db880207ac16d41e183c2012c24241e1839e07841e9878b0096595c388895d12be258c44c888b11820fecb1f8737074e0bbc58f80f115691e2e025801f163918a64f794388a3b04442c68629252111fe2b7860f08f629ac239c5e30a390f4e02c804b116d07860e78473061a0784088804b252202741e98bf116350f4e18681e102224a441e98059009659ccab492b723161ea43de884283c3073c0ec805900960784318847308fe2cb239bc41b2d3111ce02c804b16490f4e1e9830d02220164025801f039e4a445928b1d2cae0274388895f111658fc23943d380b2596c0ec804b18c6007c0e78b25163a2c9c2c496570f061c44238895712ba23d4286859f07a6145cb1f95208cfb23b423640598096016459b8485839e2c6216dc39d0655016600f8059090a06445c38b5d08020474385895712ba257c44c888b05b64cfc5a58429062e383ca2542db80b22e1c08e895f11161c2c00f8b5d061a1944ae6830103ee19f46a88821013a1cdc16d448580b2012c59042dbab9a18ac98c81ad02060f5c1ed81e706020b6a02cc30d0096007c0e783fb163a2cb4179805905fa2c6c20e824d0c22047438589e112be506404e888b062e526caba8e3d0646529c72340598096073c596801f163a0c3408e870b12be222c02c8b27090a526a02cc11d12be222c38582f30096007c0e78b1d07f60c343c18059090b02746a8405992ba2264ae6862b263206b42cb80f102060f6402c8a1d003a0e64a818b1e861b012c60742478dd220d209fc13f061908b6307847e833304a40cc924a835f0eecb0e84371bda0072025c04b231a27340d7404b8f1606bc220822d090a15b446a804b0222259ca4d820924d2010c12387950319012e3c580bf045a121446a801f035e11044b380d701a20174104807f00951e6e0ff90708923010c2dc87c30cf5121611681af0f16463417e933f0909) (ReplayFast.packedGroup 6 0x11c458445058f3225ac452879c88e314fc0259111232e00b40ec86310c22006c5c48b8116fe16243148b21032230e45b684710ade2df41dd849716ba043ca35818712fe063224bcda70f062b3a238c53f009600b40ec9197170216248888b7f082e18c430882a70cae2d744898915021e51ac458911b18d202743bd95230a1e1f721f7c53f1ad6355a1eac01b16f50f2e067955a86db14fc4f1804a816b140405a42f99b02149213cc6e3059502d6313840f0866065c3268663199e177c08a80b5092e1df42a2950d23b90476011801b15f9030e28290308037047429f8279003e030c328802d184a0764888801b045b18c40e78b25045a2cb200dc651184a14fc00f95eb28d602ac04e802d03b218c488884130b3a18440878b8717022dfc38485730cae22e41e0891512c223843ee8bd50ef6222400d855c84f30be408ec11d04f10be608e80c316ba073c58e42719b1e2dc20dac41307662a7c3358307075e540c6dc411d823a030c78582710a7e030c0da8eb3023a0754583839b08362c5430884052d362c0c17695ef28322c3c3848243161909c629f80c3036a1d6c0ec82710d222e045c38631048620a45bf42a78c6214fc23842718186047458441fb854e0be20dac11d0186303a08ec1fb0a7e0f2c32784410c52075c145896729da2bec30881b515ea1ce420b8ae707aa04744b188c10ad22bb4901836d029e0764390827107de2bc433e852e836b14fc6d38963118206d40ec802d29760f542b48aec836b14fc6d3896111ee1844318868f0a5a03c40da93188797030c29f83cb2bd6465c025459d835657aa1e5c0c30a7e0f2c016804b2bd50f2e06181d90a7e0f2c2dd95ea879718c40fd853f039e2c945968a27164d07ee061853f03f6191c016821d009618acaf584410516259ca7689d502a223b498c83cb0b1a1cea1e5c53f00960c548d8855723bd07ee06181d90c961bd4220862912ce53b406881fb0bb60f2c0dac0b303690f2e0118aee83f7030c0ec86f512ce0a2c31484410c9618c40ca87d5115218ac888850103f606d42ce83cb0b321dcc05988e913ee4b3a454c53f004614bc2388bec8deb18c4061853f2bd6012c888919716fe2e042388573170d18a629f8811009516ee888804a88db2e941798b3c87ab367457d421d8a7e0874016804a8187513c06142a58a7e012c00f8aea843714fc0258ae68187086c0f9864f032e030c0b2853f00461f5440d8a5909aa506c48081d91a621e4c31881d312e62c1c5878423026616ec46a88a88437030c0b282ef1436030c10d81d3004607348888afe843714fc061802314b207644b986310a7e086c0e68b19163618a459389e10dea2c8a10dc1cd1659030e15284d511d611b415281f3062a193c10d840f086a1f545748ae31b7e063c40d941b1202030c57687930e420c14101839d05d60f549f148eb88da2bea152c46d15d2086c475802d03b211b4177840f222214bc5268a5d0e1214fc5728aeb080a568c4ab895f103620e49da82a515d923ae236884e80b7027402d48db96f21b9e48c8b6888db4fb410d42ab886a206c9ef421b8436135429f804b15d2086c0f982ab0a7e012c00f8dbf15ce27846c9846c8c6b206ca30446d93c2027408e8957049a14fc5718af3031e4e4457694bb03b21a441388af508da2bc2155c53f00962bea136c53f00962b9429f804b0c2218d45738a5d023a27844b0809d11ee45f4296421b903610d43259461295e2404390879304361044317421b8a7e012c00f8d1b04da086c15582f11c021b9a453ca57030d14fe29f8a349023229c08189db1022004c50448a793ce08241f08417034e273c88648118c9a043408189db03ca29522c5c6310c66301229dc1970c4e30ac686858d152614ec55d453f9486162c26a853f10210f5645383d51126092c15c80c528a523564818e4911b920464088b1503a62bea29fc53f0b1720442c548b780c6056a2c5c6510b1613a452e42ab976a2eec5db82ab0f3b0e743ce4337a1c640841208f22835349549be81a883fb105c0ca8287050a07f40d38677066d211e20088468dcf1b9c5e248ab8f1209fa423c7830e222b4a214c4291455210e2f681ac907f0bbc41a81c91771124e24996aa906b0bbc0f98bc69057446c430840b1a520684380809d20211e463038b830f2120a6309890e902f31246c78c468f6f104c53347a19532325c2118ccc8f2b0fe417494288563165457042a590d610a40c883051f2e22bc15282b10ec51d1e384839b28311cde88d8d8e89e30c1427842538f32094a365c805136119ae1d98bde8437086c4fe460f8c2a2ac2306c617286917a632488288b1712145d7456987f21cda297c74710b114962088e26850b000c142450d8c863642283c6170cd512e620888aa85df0c542b44257815e095a165c1651055008e0b28022848f1eac25c41ef8a5e141a0f0c4050b1501664029420809707bc0f080590096365c1778b1883df07bc0e4805903c20f0c123843510361e82123c1e100b2365c50c8957222e2c5400f8b050786091c0f78a89162e2c0c6b78793059602fc2cb86cb035e2c1c6b581d90b1a2b82165cd8b08d9091e025888900b207846cb804b090a0bc42ba824684e318c449541ef80b207846cb804b090a1c2c1e181ef003e11fc0f58271103626bc81b8b1f0f52384c2d6427180b2))) (q (ReplayFast.packedGroup 6 0x407460a88bb05a22bea017c019003e075c0e78ae5231a006400f81d700362bf40e7853f106a2ba41fc804b15ce1d34576805b15ea00640eb81cf003e2b9421c8ae9088a3c2c29f864d224653b42ef80d10bb600bc04e80b317e22bca02dc01f0032075c574844500962b9c126901d0c22073c41a83f900362bf42108f0b0a7e16246d387830d1e0a9c3a5895d0ada0c8447a89451c06167c579870108f259ea025c019088a007c785841703ae073c41a801b15fa2b9429f864d00962bd46ba810b131e0e343a88aec80970064222801f1e16105c0eb81cf106a006c57e8ae50a7e369c347895701e2445c0d389dd016202ac4428aec803f0064025801f088a5a6a025c0190a7e012c00f8a05005a0764888822c803f02bc29f801903aa016c025802d03b2007c0f98b0307f219348978e17160d02be314801e80b7007c29f804b0032075400d8811162d007e00c853f009600b40ec8631039e111400d8651184a256459791972222596c592801f1659008e6d3896311821e5200fc53f1445006602d801f033a213c8c6801f033a016c427840b03a6063c29f82ef107e2ba400c81d9043a00b4a5d8ae715da09349c889571b4e14ec57a4019803e016c0e9853f033a20fc3488af515d20bbc00d815f0c66102c3098afb068200640118969015e2bc202dc05b231a016c00f853f009600b40ec81f3062a1a4405b840f27e6072408e80b516a1047602d80b70a7e0724025840f27e6007c01681d903e61a4418a811d016a2e9208ec05b016e14fc0e4811d0096103c9f9801f005a07640f98691062a1c9c0e680b509e22dca0e6d51100b5072629f804b003e00b40ec863103922d5c4148b4e8393047402d853f009607cc01681d9039254441b58b788393047405b83c300b614fc025801f005a07640f986910c62102c3098cd100462e5c1fb8b8a823b02dc29f804b081e016c9f9801f005a07640f98691062a006c5d380b5003e006c29f804b005a07645d9863110522e7a05bc53f003e012c01681d900b607cc34886310816184c0ce801b06e22d2c5c38b8100323344011896916fe58ec057d11b1839016e29f804b003e06743288c2500b6278c400405b803e067429f8485003607245978651184a012c01681d90c62102c3098727003233444b48b2511e6446c69491330e021dec1e180231112016c58f80b707a639445938589101e04b42be818b030e01f40788bbf0b4202bc55b40b78a7e007c00d81c9165e012c01684f103b1016e00f853f039206742428613009600b40ec801b165e008c4448651184a0f0c00c8969223644cc3bd8d290e0218c42058cd1164a103c2bd9373120a2c9c6d383d320620db4183810506960cac0cd8ad6804718c429f80b6803f016c00f8023231a213a011cae300360bbc0af855916061014319801b0596184429f8b15151236dc016896912de076488d88f712e61f843f180b70cae2c3c3bd8701161615b46ee401f80b6008c08e918d003614fc52e821b05960734888917d1632007c04e8d871639086e52e827904da44448be8d8b043509e6152897715d509b652e8a4d0a5e09b431986110a7e35a208ec023231a0aa2011c02300b60472136c01b29ed08be1ce822e823b006c08e8279023a1b8c08e82f903b207cc2028433082214bc153826d076e1fe45eb43b785f20764318843308221fe41db434195f60d0457943b797f63344600426d80361fe4601411d8036297408e82cb039a44448be878b1631047652e82ef00362ba4136802d2222162c526811d068333442028aea80472d2c1a0842b0c660aa40f984050c22006c29f86511042008c888933f05fa39345c38b37273a1c2c126892f12d1008e319805b00462fac5e98cd117dd0d0600d8b88855357ac02dc47100b60aa48c6834086d714144ee434188e2016c15481f3080a0c5429f804b081e18441a089692236369c3f18b0f27e62c5438480b516190d0629f801b162e0aa4025802d03b22774b4e42a98a7e012c4f1880105522c341a083b7161e2c542b6853f00362c5c025802d03b218c4308939d0aea25a4585890522360dac380840523de3d941e943b7868214fc57f801b162e012c207802d03b218c4308858918722c1c2bd83b726e612149ce857512d22c2c479911b1b4e0f4c18384ff06da03c408285a306561dec0cd8b3e86db0c1c2079373076e15ec1d78187031a2b5c0a48668868314fc00d8b17009600b40ec86310c220d0424242a98a7e012c207802d03b2006c58b8aff055215ec58389dd187225a4587911b0a7e012c20783c308ba12141f095a30f6e0f4a154c42b005a0764318853f05c226e4242405b8c5211c41b6847100b614fc0259111232e00b40ec863100362fe41548b9d164a172c5cb8c3912d22dc488d89191b4e2d82154c53f0096444400d8bf9232e00b40ec86310c2215cc5d28b2d0b12064461c849711b5016e29f804b222200b40ec86310c22006c02d8b9d0d7a172a02dc53f0096465c238802d03b218c400d8525132e016c5d28ba7164e2d8c3848cd10e4e10ac48c93d5078e2dcc70282a92889016e29f804b232e14944cb8471005a076431886110cae244c88b805b273a1b9c1f7405b8a7e012c01681d908e2184400d89cb17662cbc5b5891928d6016c1ea45258a7e012c01681d90c62006c20282a7174a2e9c6688b5088e3) (q (ReplayFast.packedGroup 6 0x446c452890b04e22de213cc9ff04f10876057801b02ce200c0b08c27043a02ca13cc3f9172a2e7c5d98d17174d09b634b8da72b4633ba133cd07015d08be5b98a9d0e9508b65bd8a9d0c1a2e9a10ecb6d045e2c82059d19719e202cc67d4161815e05849fa421b99f631d467687091a8507564b481d52236369c5d241d583aa25c20ebc61b172d068e05788031a0e01ac0d14161815e200c1dd801b1a0e0a6403580ef034604448cb81610319068e00d80af077603bc14c862523b618fc68385bf03ae068a077d2f526ea165c086810301dd068e05786250036367c1dd84370b7e0654b399569263e063408681a30a5626fc9e741d78c7e10dc3128195082e095402789bf07ea005410980d90b322d4c46240ef803a0f64a8140af80322d9c00d80af0862365c0eb83c32886235c17080ee83af006c4f180ae81df00644018411175e2e8c5a081eb08021e0c30b8da70e16380c4ae895f07a22264445832f1a0609d2057c019005e02bc40488030036462c5d840af83ae00bc00c8b7708360e6c182840500362ebc1048b9b01de18ac59580af02722ec421f911116820bcc3858cfd124a1d2c6f1877b11762e8c125886b114204447cb83650b7216dc0628201092a163c1b182de8413006420d801b0c361c246c7941912ae0b84179886b222e22845a08d6b04aa28145d88b2b087e04e47cb82d506c9075e01781d703ff204c0f9c019175d075e01781d700320eec00d8baf22222d040f9877b0f062e8c0888dd30b724ac45c884950bee163c64e882106c6373a0f9c01908a22cac20f83a719f9075e0178019003611445d78b9b1656363c20f896303ab230406e41d3880a11343a785e104cd02f6280862b2c8a477c3808d46815f00645958b77175e0c141cd81391a7d0106a0b95ce80370104a47801b168e01049e680af0c6e0104a47801b16ba0ffc14c8e18815f0104613948f00362daa020c01916aa006400d8041015e365c27483c3017a4b343928803194e32e465f8cbd1022185c6b58c6d12d21024385917a817b13a4011885b00322cac5bb8bb117362ebc31c81390f32334439383c704065152057c0af017a216ca358929013a12640af41cda9ce1f820afc019170a2ec45cd8b4110122fc205ec01900362d9a057c0190036010401183c1021e16fc5c28b771582229c00c8b8522222e6c5d7861b07fe204c17687090895010600d80410046012e48c8de48083544400d8023082a043c6b98c690ef6010400c8b2b170a2ec45d1863907fe202430b87e112ae445c9ce8bae8083105408783bb060e0ebc0ca86fb28d6216c05e402380322d9a00dc01b00461c744f58625267e35f44018c270082012c9dd899b015e057c0d5811129360f5c0e09569012249a4248820882bf327c12f8c8e815f3254057962b192502be6468d6b192d012e011801b184e02bc02086251afa266c683815f080a2e9c31b804a837f5b64385870918f9057e0d5811129360f5cab4931f04120634021810b8f8616e2020c0230c4a006c6be88030f0616242cd80af0b7e057c3128d7d1006341c035899b0e3a0bf490793bb0c86065497a910d2ad20f5c0e081bf04121be42a680410ede51d43aa402380322d5400c801b021607345d780231761073e6d38ba2839b266c75981c9803210742028baf17362ddc40982ed0c361d1a085c10b00322ebc5c28bb1100a502c6cb89690dae2e8a085c01909d22e12057c8110035008e00c82ed101a097ca888b768037008c00d8445062a02bc088811d184e4bd48cb81c9013a574417e81cd1896312461d825f0e16310c1dd810b031a205c38d803703fe34020e6c11125ea027461381c9232e10145978b2d163218dc3fe40af804602bc58d41c99026202463240af804604746138b2f164e2fdc0578b2c823b006459540238036111401181cd232e0bf499f811125ea309c08e85bf16b2202412f8b49021607220e6c01916aa0476011801b023a465c22282fd267e044497a85bf05320722085c11102164bd20e4c3150e36320cb398ebb2ad23d9c0d98fc102c60eec0c680370f35042e1dd810a823b00645d7801905da204c0c8919729362d0404e8e090e1622fa011c02317ee04745a887830c2e369c4ae88f50b12341c14c8b4d2b8a2d3a08ec023023a18e420281c90532012a0e4c01b088a072499f82fd053212020e4c5890c4a105c886815f81e21a2a011c019023a006c5d18b5517622024011411d8032006c6138ba316aa008c4098bae821704fc4be8186816f185c3c185110a2623644d940b58c2e1e0c479911b1862169428789b28167189420b910d01e2444467687091781016e38582ba8037016c00d8b2116362cb46cb9479164e2cbc31b939d100a274a00dc05b00362d5c5a584111b2e51e45a88b59100a369c40f895726e6445c4cc401b8c72016c9e6801a80972e945d38cd1172d006e02d840500362e1c668804b16fd02be6d386371b95016e00c8405170a2d545958baf1b2e18e42748ba317621e0c30b939d100a4e9a025c299005f00645c2402d80320af200fc0191761006e6138b888033007c00c81d7039e111429f8f0b15ca00bc0ec821d297619242e28aed15d60e6c00d8ae901aa0f2c46180b32632176c078860d15e9006e00c81d7003e14fc222802f03b2171457581cf15ca52ec576839b005a2a5c573801b15fa) (ReplayFast.packedGroup 6 0x53c0a989d909aa07cc00f82e505f218dc2048cd101b60d8a111c1a7035a46bc11143f78866544c00885de81d710cc208819507ee544c2ef80eb00220fd42f9932a87ef10cc20885ed0bf621e499543ef9b1e0be21ead11119b10f4e18280f72b4d0f2e8888cf683ff07fc01743b789d600f4250421d87c6564410e4019803221621d3c01919010dc600c8c2c814f0064053436d803226f21b5c01916ed0d8e00c8b54868300642bb42f980322e6a177c01917450b9600c8b4085ab006458942cb80322be215ec01917210aee0d491208553102c2028b04845308a482242a7819e12aa13dc80919dd09e667288091a090246048959e84d302ec98f40138026142413442718c7a268a04cc643109602643c3426d8fae1f6401042678c7634da131c2eb05d22e1a117c58125ed08b600c8cac843b0f5c801421b80ce12f2104c6251b81075e30f818f03ad07f686996352201075e07f85891b4e255c4b088b1107602dc9c54111803607640ea863d0c4a198440191db0ada309c0368a970532341c11c8a450a3a26840fe811115162d845b18b6916d62c745af861b1bb611ec179863b0d96255c3ac9419168e445c04e839928564bd42cb8a4f0f2604340c941118e36291454b81110842075c5ce8b79165a2e9430d8d1507360c140c889570e96098c42341d785e6075c1cd820883af1d2c0eb941884130bcc11741fd8036076468387af077637bc51693d1021a0212088cb9f04f22cbc5d38b95029a4a5c23d8fd30aa604420eac01900da006c0ec8b67168208e4595841f175e006400d81d910260bcc1d3874b19fa46fc5d141a99856202a088c1b31ed902b608891bb293636b460d95cd030a4c640568140834700645b38ba30c1a2dda0b0c53326a103f66fa80fd21c6133c86440fd89a659a2057c019170a2d041728b5480db006c0ec804f1bbe006402782bd0036076402789e313e60f0c52789492222105c0ca880300da114c0fe80af00d616140d189330bde17b407e814b15be0c3207ec82314960fd414e85d30ee237fc3e740af8036076402789e313e60f0c5278949096e004c05580fd1266498c2f980ae80db013c00d81d907862524888841711ae0f8c0b0858500da068e52780ab14120504af28a8682c30f0c5278949096e058405593f1202105864a48417149e235c52383e3147902be20b8195149e291c0098a4a80db4f14808404f8412013c00d81d9029618f4312866113ce01b48ed91110026005425b81a3015e1c843c98195082e09540b0880300d61ddc20c910d01e2443c04e856d184e06ac10d81a9045a07543f6421b96ba2e045bf8b8716fa101468b420980da006c0ec82090f4e105c0d58a050f2600645b38b8517622cac5d1880913a635ba104c01b03b201b44f381a2839f279c20b910d034e29f455241a395ba36c40c9c14114f200720b0c9e7082e1ebc0a681af154a02ac0d6406d902201b2081c01916aa2e14174816080db006c0ec806d0f5e1e9c221810282c300645b38b55170a2ec45bb8ba3101257ba081c01b03b201b43d787a72222105c0ca81030c4a013c00a846f247e02be0a586450cc212ec47187bd0bfe57942b5406d8036076403680af15ee2334552814d221e444408140af803607644f38417123a05042ec827b154a443425d80ae820700645b38b5503922e1207ec4170bde1654559860281df00640e78b66815f04340818ada8037006c057810f01de10c442d913d09e60ef44a585ed1c46006c05780ef09e612d2077c01b231a03bc05783c10036308408785bf114d03be00c80af021e578400d8a0507823084a478b8516562e6c5bb83ff0c3604e40778bb1101207343bd819306060e8407e40ef803202bca47801b170a30845bb810f2bc22e6c1ff8415032a28c45d7830310260e8410440b3901235aa057c01b015e51f405782990166058410d8c670166086c34380af184e189400d8b6b16c22da459986370842202430d82f31b1e2fd4a0c895712be2d6c1cc88fb11ca20e468391db01de4f245af856d013a068c65d85230ece04442f384c30e92061a10dc0af016606a6887809d232e2d845b48b631b1e1c244af88e51a0e2f545af416196ba02ce057801b28fa02bc9fa80af0532058405786250036099c3e180b31b3e0c040d481110356526c2dc83d72ad2010c9199504835302bc31280b30352200c0b08c27043608742108270843b02bc6138161100602cc31281a90436341c4d0826c84370c0413c871b043502ce057880302c2309c00d8167232e02cc10e8a8b04e307546b58b7905ea08ba059c0af0c4a105c88680f1232e200c0b08c27045a02ca133c0af10060584613801b0b7e09c4133918d05762684154826d054e03c464182ca854f0a9c97a42cb85960e6c12f860d08d90b2e5e08b7284db1c6c1368957222e35ac5178b7915961c2486542bb8222526c153d569054d0aa6057827102c2309c13c8b88854f4bd40c3967302c50a96321893084f32dec5d98ba7168a0e6c20d878319f909c6057880302c2309c312801b02ce105c0279197221a03c4138806500c20874545822d054a1c8416c82e104f10a9631b81d50fe109c6057919704ce189420b910d01e2443c04e804f0036059c4018161184e062c10e8a8b04e20b84116827984be08ba138ca8b025a18945e5872104f218dc3f8896912d6))))) (q (q (q (ReplayFast.packedGroup 6 0x274052809b1686154c94185812352174c43b9663172509760f9881f03622bec0e28d65162a24dc0ae40b9881a02e2127d04d219a0acc7b5423186fa3c22105c70b0812106c17983a3283107e640c938883ef200c9c741eba91e35ea0f0c80512e5060e31b8d7f2855043640f86ea82130c1c60f9414817b51049e988ca814f0d8c0c181f303c202f417b82e5081207e4401820b004e07dc08483f705960434053918d0239043607791471b2e0b52053c363017a07e4401818303ee078401381f305ee0b94204820b0212008c170819103d6206c00f842d06320f44125863b07ee0b2c22c8431088a255c4ae895f10d6445c44c888b1ade51bc6a887930e4202746f6961d0b2e007411882c5049e029c12e82d5021a252a12ec1b3033e09747b040a785960b942048c091f6a1c6c28580a71eea097619781150f060bba127cce1029a17ec5668a710e3508c616f94950725082e218836b073a0e9401182cb05c64ba400f82ef084e185c3f1895710d6445c6b581d9251604740c889271ade1c841af8359181222bc062824b1bae0b7a0fcc1f7086251740164109886210341838815069502f608480bd08b200b205ec1e103ee060c17b82e50212008c0f59009080207cc170871b07f208c4401881b003e463408e863b08be10b40fc900b124e1fc4629923b0c3e25a42b682d5230602f20fcc02306da07cc39181f9200e1ba43a28283057907e628587c11066403425f857d0f021dfc810890911de0d02084c1f7081a10c423082f705ca10240c181f703f20d3c3bd843103c2009c20684771c560ebc08482cb10061f7c4ab886b222e0aac401836b003e35ac3c681d9030e0de4945812d181604748ac8c0883f3042416582f7030607dc0f0840d049e0b940f9843101e2043c08b866b05aa0bbc203861903f23a041058803228e255c4b091171076068415580a5003e0be408782d5022e0bbc30c836b1ad6076494586450d0604746da955c83f3103417b818303ee0784127802708620d1415f825d2aae08d43e0846082130bdc0c181f703c21034127810903f1093e1f687d91cc6555c1a541f983f2007c40d824e83f307dc206843108c207dc0c1840d06920c24181834f075e0dac401959b03b205943da8d2d01124634a6d8dbc821310340f0802703ee060c12788031036007c084836b060e25ec1a587b52b1904260b281f9084e0bdc1728409081a10c417080111222042408c811d05de064409786170fc6249c4ab895f0e42445c450888b1ade079c1398277115e0274181836122fa0b0c38d904884e7092c1e88d4c849f1034118c1f72555078617b81e083f3463467b41f788b60efc016418385ee0b840c1845503c210c41df82e50812009c00181e903ee07e4b0d8023001a19dc16a83b907860c4c1b582cb07ea226c1e9418385ee09cc79e937928b207cc0f0823103060b1caa78803100a16b400f41e1849e0b920c1c27300460bdc9ad8f3d26fa4de4a2c80030462553c15f818321763eac192910883073abc170845903c233840c182ca84e707a417b843105c20a440f982e50e161024757845105aa114c48882ef0c2e1f8c4af888b04ea09cc04e824b0686252a229c40d0862524a228c1f305ee0b94148840d1b1a07a421882e129261c2c694895f111620e413a87cb013a0be42a0856d0ece1ba42be82bc85230bdc20684830522069c8c6936d031a33da055c0ab02822b52221d38f03b10fe63398db282ef188ca1b416b82d63dec7e681771dc505ae0b58f9902d23c5a0b5c17102d63b721fbc3ab00450e9e399870b0e22342a19dc70b182d0cb6384870b187d0b6e6208c5a858330643888c3484a704c40998c4e8357007c40681f2801f0dac0118411001e0b2c03681ab05ca0bbc3c182231366093e38581f28447257444c82da801f004408e836b0046088c17781f30492007c4028a6506ba1e4c00781d88493206c0164223873e1014182861701f618343c1832d113a239c8a781d903e6201412440c9873e0c143c193b2802300441118411097214f471785ef0c92360421994ed29d2577c06442238022360425c8019086619242ef833b29761c742088a8f034e03c41b583a503e6088c124ca59003d088e4028a3303450786124845b01d73e440b98f0c819322042ad8011097210cc32485df29761c7420883a70e360efc3e3961b19d62712008c1d900360324aed8e1f00220b0420886e30c9a29fc1fb81a6802303240ec801b08661044008892d0162210c2ef401183b2006c8888019231a0324219871d082203ac2308803049e576c70f94c5025a0dac1b183a52992080c129801f02e6259c0088f8881d710cc42e84110866032411180ab03b2006c8888019231a1c7499b87c500d24cac5048bc90c160dac1b180eb05de108c12581e1077e008a160c0c903b2006c2198411125a243499489c70bbd088e0d682230bda53b20a7c2cb06d6008c1ae801e819310cc42e81d90036053c0a9895b03b2006c0a7815313b2006438e80c91296282493483b9074e1c6c124c24902f205d476e40c987721044219845d0f8a06b42f981530192076400d819507f24a742289239008a110c1608ce111a1110e38e814f02a62764225844288a306b42f98153029e32cc4dd444b83e61c2417c444383b2006c0a9929d029e276400c8f2b02f242ba1fcc71d03b2) (ReplayFast.packedGroup 6 0x1f1c3df817082db598c0b6961082e34b54330416d94e64cfa08ccfd5214605c47904087882e56ea016c02d005e035c16580870046065c8c694bb06c60dac0e48d4509161da4177402d810e0464401802c8233004416a861f01ae0b2c043802301ee063c21984050c92065ca5d836b060a0e7ca0181a30ef6163429d8a5905f2007c213853d231a177c1b18151157617cc18d82e5081e00743938ddb02323a444ab41198896007417c83132bf619dc342859324c6154c2af82bd0e2a15c48774087810e296408c4147a31a0d8a08cc147010e0b4c06b8197005e3514a4c82cb06d6007417283630746082c0dd861702320be20a3ca33010e035c52c8cd8810f021c21980d70c920b2c00f853d231a52ec2ef80c517520d8c611812d06d6004416a801f086602e4170840d003a0e9410188050e4e0ae41df888f1122446c452913306ca1dec181956a82871c2c40289f50fc5046624582ee810f463406b8cd9010e0d8c20a8dc11466069c315809d02bd021e06b82cb133e0dac01783a3003e06ac1b1802f01ae19240cb8cd9297605b408c8a3306d60e340f28087015e0b94891850914aa0fec1268c1507ce069445d8609041e173450641039222336206bd4b70206051c0c58187007203440a182b10d12035c02e82392db5040e0a3875b2516360432483bb0782093c9388aa51426040a127c7bd028e52dc127938f0cca17bc2a99688849f52dc3c9928b07820eec3ad8d81018a00bc011836306d60ba453b88bb035615a2110c41d049a37ec60a420d85e23522104c63b273907e62638f2883e7408482b8f251df5077e26989d6836320643cf41838bde4552085d05320be17047db40d597b22f8c5ed40cf9f16067c7a040a387ae4ab2050c5f12291026e55291da811711245ff40538396006200ec1f300a6200c33281f3003a2cb40458b8700a620245d988030ffd014e00e8b2d0ca607cc00e8b2d01162e1c0298b1503a22bec9dd8b790742026c0ec83ff1c2e0ba45d9881903bd014e04d81d901162e1c0f9801d165a190c00d8afb01422da44b983a9174a4e240fc8bb306ba2de421c850d109653b42ef8b4300a62d5c0dd8a391739014e06782a70bb6014c01b8043021634b2050c09b03b2006c57d808b170e007459681f3132a07ac4888b7917662e943cc81330305026e050809b162902860508b69003a2cb40458b8703a22b1457d409b81422da40f9801d165a022c5c3841504124dd408c809d01aa2d5c04d8b9d14662fc45a140a1803a2cb4a5d8b7901162e1c1cd830501422e943b4943315f608e458a40a183e6022c5c3801d165a190c89c80a1146e2c540e885e915f502860458b8701464cfc05040a3803a2cb40f98d9b25162c540e88afa81432d0c2c681f3003a2cb432191392712022c5c394bb16f20e6c6698bb30842065c2b481d3117a1dec88d87571a2a2e742948582813707cc00e8a391659022e04d8b6901162bec00e8b2d03e6207c6d28ba501422de49da94bb081e07645a1875d1a3a2912050c09b16d207cc00e8b2d1b4a2e943c1881f00222c540458afb01ee102c30f88ff025a0e7c06483051536225444e88a111ce20ec283938b03b223249c78bb30c46109c5ce8c8306d20d94382870f0a36028c05093e70f2e16941068b5681370074596810d03e5022e00e8b2d03e610cc0458a0316d1022e00e8b2d00222c5421981f3103e51ec6d28d7d081e2e943118b4310d22e7200ec1f301162bec04d801d162a006c6ef81d8803b022c57d81f3013600740c8822103b218e412781b10c4618845ce8ba501fe162443480b51686228c20793e726e62d5c5bc931d0851093e04d881f03e508860f9809b0c7a088440f86608443026c0f9808b15f600743108ba50c462e744348b43081e03fc40f92f914b24f9c9da82e117662d5c5bc839d04060c143068a6f112a228418e87e927c506c60f993cb0135044e312801b0885026e0d891f9170e022c57d801d062a01b40888b428117022c0f98113176651e404d41138136044c0ec801d03e610441108803276a2de455e8ce3174908860f9835d16f206de20884d6822707cc0e58b87103e044a093c58d0b2a049a089c1f30c7a12c404dc1c5162900765b481b103e6007404d948f23f1026e57d801d0117072c5c3401d83e6207c1718d6517662de400e8afb038a2c54312939912224e3c0788ba503b2185c62b858911fa347492c858111e62e7426c8b92803b07cc40f840d077e044c23083e307c2022c6b2948f247a299c0c58187007204140db863d271e17bc2f88aa50baa1eac2a9866d0aa2019c546801d0dfe14d404d41b7974a07cc98e8d1d0b022e745c996551ab5044e1df81f3103e10340d8812d04ba51dc9b99489247a0f842188b791766299c5ab863b174a044c0ec88450f3234742c08b9d172659548a6847b274220dc110896b2bb2093a089c1f3103e0974a3b83e1247a0efc2068113031a0d2401d858123d1044e0f9881f04ba4e3c3118b9d081a4dcca3b84310c7a17bc617814b07c2299c5d2948f162a187c2059489176618ec91e856d08320f8c97c812d077e03c4089817b177e09cc0d0885f10ca218c43588e511ea06dc062858128da2e4c05f847b050e147c29088250bce1f6c2d2427383e6207c9c78623173a17c42f7863d081a51dc1f08a67291e2c541f1923d077e)) (q (ReplayFast.packedGroup 6 0xbc66c83c1026a007c0b8918d06c60bf40ab4135827e101c0c7816d028e2034179824d0e4e0b446db89df117625b41ab91f281730074203843305c602e409a801e827f106420d8423084e00bc053801f10360a2209ac61f05c2050c0534105885637ac3f940f385aa33dc0798105184a04fc05f82f9027e0b9400f861d023a00740a481bb026a0d8a0ddc2f905ca029400e870d0542029c38d82f11e8905261e186cb037104fe1e1801f05f204748b2836304ce007209ac01d0046100c6d440f381e6041608282e3184904161248c2481e7047400f863b085a33dc16a8c250786187c20580f3054210c48b280a705ca4f84909845d1006008c00e83d907b60f7c8a3870b12ae249c43591170e421fbc9cd80c518124dec1b583051ad60d7c0ec9433079e0bba079c2d5023a33dc612801f0c7610b41b181bb003a2014104872712d225ac4b6911b114a224c899877b020a0f44079836b026a008c1758203073a4f6209ac727078640c41758203026a378491a81d8826b08244b6889312d62294393842d05d6080c6f082b903b203140d982570dde0dbc0a08a1e81e70b5467b801f023a10b431d8c2506c606ec00e820912d225b444981050496201488d91330ef61c9c205861f124e1c0420783c3085e15ec07980ef060e1ca41a58343050e17d46fb40f385aa047467b801f184a06ec4f981d9081e15ec170842f06c610b431d801d041225a44b68893020a09441e88805223644cc3bd896f10da20e444b88610e4e102c30f89270e061c1c38083c306da4f6c28a813f00461dfc0a482b9181208041038205025a04d41c98671061e20c43d680f303da0684194809d0466140c2b6876482930d8c00f8727018a06cc15782570dde0cac0a482bd03161ba40328fb916ca3eea082c01d100a446c899877b0e4e102c30f83c3031e215c1818105004603bc182831f0a2a0dac415842f027e0b844c682b7018a0804ad786ee820b1c9c2079031069a0414175898d056e031410082030dde0dac0a4871283770d8c30f82e50d9600720dcc3630357029c90941a78c4a4bd488694d500c207020d2c91b02a905c6145806912cd05b631b815482af0a8417482191d09055601681d8807f10540ca830708761bec3d88be725da0e4436d803f1d2d0536087814d15a9039e073801882a358dc0ef81f91e4103ae9c4812481cf0494696403f859a4bb2010c0e71401002e016803f0aca1604a6f86490ad603ac005802107ae0f8406b887100324bf40a8938f19864a043da80e72ad604940d54151a6ea2a3c719403f807e00b40108dc70372035c4388019011234aa01fc02d0042371c0dc80eb08660f5c01c8047007e4dd42ec8157116a598a075c0eb005a19242b58509144103ae01081b903ca03462ca9688804300845d480210c92070c2b54021805a370c8c68197005a03441ef86490bbe212c2a68dc702a2035c438802102aa05b431289c30c1207dc38d858701d505b60168dc702af035c35d415580221034207812510921c6c05f8c8310823ce2010d4bb001246340aa919d005a03443248dc702a20f6c06b887102ae0044206840f0e361bfc01091a7238a00f481f40218e36049400c816d0b26207c0108171023e1ae4b31416d8b26207c61b81710d4e1ee40d2415782ae035c0168dc70111055ea5d8009231a05548ce802d0c92371c438815702e211d41274157805a035c438801902ae1f0c3e08d2d008e598a0abd4bb001246340aa919d032e00b406883df0c92177c425854d1b8e054443880d70cb618242e7815709361bc4b3141578032097469687cf008e1f1417f8bf3267e08c20aac197005a03441ef86490bbe212c2a68dc7231a054406b8871003219cc24d8b290c12069c2c38803103e031c075808905fe598c11887c7267e34b42098417024903ae00c86bb082a270c99f82fd01d603c484286870d1606fa075d2f50df203ac3438f8d01f606fa0a8c0d107be00b40cb81c91096153493040e78eae011cb5440d1805a212c01681bb0b024d9c0a8815701ce21c406b864901a2036c0f2816d02aa05c4508808904ee09f402384752cc509f600c8d2d0f7e093a13bc0db1422035c35d846108c61efc17d827d207d09ce00e820f902620145c44155832e00b41f8854d039221c4068816d02a2079406d858102aa055c06b881f041e467436a867309361aec0449662841f207c2c08871041e1604044420f87d21aec00c820f1a5a09763e3824facc608e68d3903e841f011c09296630f821f1cab541c98c4245a20ddcdc30059039e073966d005a160403585f303ed039e01688710c92212c2ef8dc701a205b407381c91b8600b48c681bb0c92177ca5d819707ea17bc32d85d3185e118c23095fd239a0cc423a903e839300b4438884b0c92177c068816d01ce46340e4922d0cb618ba0e4c02d10e2212c32485df01a205b407381bb903e069e01686490cc105b631289c31c65039e0168dc3005a19240b68dc729da52ec8c6819707ea035c4388019034e174c0b8860303560d0c073929b0f9e1b5446841ab811234b20d3c197005a19242ef884b0a9a05b46e394bb07ea035c43880190b9e182432d80891a5a039c4c141a5834a05d484d90ad0986428a0d2cf9f1f46130c7cd416d805a371ca5d918d032e0fd443880d70c921aec04483c506660cd4b5482ff02da) (q (ReplayFast.packedGroup 6 0x54c66d4023801e02e4053911105f206540f183630046012c01783ff19a20072077c0a7001e02e40a681c08097003c0538307017210540ca8011085e0ec408e8911222a118407782ef100604bc00f804b003a185c0b686cb12d20b9488d83cb050a112cb2f834a814f003c05380fb05c600ba07dc10303b203ec47e911b03820b2c053800f0172072c08e8171003a09ac1f74103801e029c05c8a590f4e00bc08182cb021e1cb400e8363027e0be42258d8f12be222c0e7946b1d460b9209fc00f02060b2c42d80b8820700b40538a5902ca336a07dc00f0172006c0a28793027e03ec08182ee827f0dec05340fb8172006c165861706d6003c09f80fb005e0ffc1d1801d04160b940a7844b05ea50620a7c0b900360f520a2c36b0172006c1658133001e04fc07d80a7028a0bbc30b914d0c720474008802f003a0ffc1d1820b05ca39a41b182ed28320f54225414581722444007412f85c6003a07dc0a7001e0b8c0ff40a7803e029c055c8050039029e00f802306d6003c05c80a7002204741df891105de185c077801d0d9605b4172896b0156444445282cb05f204bc66883c708ad03be0dc800e814f007c00e802f06d6029c07782cb0396047407d88bb222e35ac0aa40fb805e0ffc1b580a701de0b2c0e5811d0746109c0a2844c81df0ffc1b58427001e02e408795e105f2376c4b188c11355029e017836b05ca029c16580b9001e043c0e082e50e160ffc1e085c31aba04741778617124e1c8442d946b227a06342f892692ae5029e01783a307f60bcc0e5891b02aa0472011c63b01dd003e011800f03fd008e0a78023001e02e401781d50596029c17780fb0752068c4b9872e829f003c05c802f03aa336a053c00f005e02e40ea8cdb0386029c007802f017207540fa814f146e07620fac0a7131e02e20e1c0b903ea029e007802f0172075466d918d05ca003c057800f005e008c05c81d505960ea41b180a7003905b66db947101df05b408e40a78e160882007c0b900220474007841100465aac9da80a71006206c00e801f080a03bca388da92dbe25a417c809d23064444172870b287d03be05c8011023a003c20896ab276a029c40180ef003a26044ab41c1817206fe00d81d8836b45d40da40f781ee2df415e81c3103e07e44448da5021a06fc0ec81c116162e345af87830a0e23e441e8a9b16de29445ca81e183c200720dfc8890386070458594bb16de07dc40f810d1b4a4e3c0df860b0c4600645c58b8d16be102c0648709003907de016888883bf56acad641c39112070c9f083c32d06103caef41c3903e0af20e0c1c1002222220e0cb7d01ef22240e080d7057a070444484450d76483c3128cd303ee077c5c994bb01ee2dbc0e183a307fe113445e911b1b1e4f720e1c2bd111228e400c41c18402077c5c984450d760af40e1880303822e540ec888915e20ffc6f38b6f0d2a265420b8b5f16720ea4385822103f5080615e81d90386200c0e08b9511124eec5b78d6b12d2446c00e8d8f05322e2a0e1c1c1172a076415e888904024eec6be8b6f0386188c6b58969003a1cdc5c54201857a222422284e70d7507ee4438b4c83f3347400c41df9726111435d8889057a45cc0b3914083871114406827883830af434c8888837f03c49cc8848837730f459241ab9a5600620d2c3a51945055e2fc8660828f1bf438c41439ec63f147e583711f8d013ea47804e826b072c0e88afe820b127c5e8849c81ef106c2108cd681e72db45c08b0913e22d72040c0810112019c277400f801e02e2055c0ab0171030e183842f052502ae4a4806d0036043ca3580ab03b102e607980b901ee0dac0a180c3081e36041e194ff10a24fcc0ec8803003e0b8405387991ad60074101816d0e4e25b4082889307d5030e0a180f706d602e407982d5018604d20a2c2ed028d04d601783fd003e0074233802f05ea0e840d240c386d600bc20d83fd028a0d8c38b81ff0c3e055c09a8399018608b20abc01d05ea00ba09ac25528321134380844b117a2b1c0fd8134828b00bc1b5814511be08b20a2c01d05da106c1fe861f10265064226844b117a446c12188df01dd050e66c801d059603dc1b580b901e6050c011897706c60b8c00f816d273a0e94101896b114a4ea40aa4143862a092407980f706d60b2c00e801f100a0d740aa40f781e6544407b4135a23603ba07bccd9017203cc16a840f2d560074a8d801f100a102c30f816d014e1c9c668939d05f225a44b68861223620e43f08d290ef61c0412c802301de03dca8882ca81ef189c00e80f70342140404e85430ada15f41a882bc817302e400e82e501e60b5409a83630286546c00f816d100a21cc6db4143803a0b9c126870b05aa187c21c8407031e00bc0ff81ab2b9610740628957283222bc4468cd90732051415a4135817203cc09a802302ae050a0d5d4b919b1055e1da82a1035504d615080b901e6036c09a87210286029c249414385aa00bc0e88ea5059504d607982e5003a02e406d870b05aa187c09a802f03fe259cae5801f12ae05b44bc41358e16101ca8d801f02da20148a3895712be445c44587f1079a083205cc2d505ca03cc0c780b9028604d20a4c24d05ce4d920a1c02306d60074016824903b2007c5408146826b02e41b5801d05ca0b54017822d08361fea05cc36b003a0b9407982d50172) (ReplayFast.packedGroup 6 0x2364e496a2800f044c00380e915fe0764082800f16121604332880307760f0497b8103160a375406e407dad4616045d64007822603a4082800f000e00742c092f7016d001e08981f700fa567c04680bf013a03a400b8105001e05fc1cc81c707760f040818b5d003a001c0ff81d8800f0c1421282610c7204e4003814519aa037410795e6800f100c182861d031e03fc9c5858910be218c45088b1115e038c44c836509fa0ca40f6800680fb044c082807d001e06040d98f830cca060c10081c710060e641dd83c10f863684079420182fe003c08281b309be01f47c181830ac20764332880301d20eec1e092f7040506ce08980e9020a003c0d98987028906ce082800f045e0f040d98113038e166c1cc83bb04e603ca0d9c1b3030208141e08f3701d22c74590859b022607dc00b851b040226cc4ae8899143a0eec58f420581d2090a0ffc4af045906ce0c0820c820b07dc0748113030204140338085007a00dc0d9801703fe051400f820c83ff04140338085007a003c0c081fe836704140338085007a003c0c081b303ff18841058bc2836704140fb80e90226003c0bf8b0f00ce021401e801715fe007c10290c91fa206cc7b58553267904160fb80e90226003c0bf818103fe09a40828679040a08c43e3824b161e005c57f801f1fa2434c0d98f6b29a2155c3688991219a43443f480dc8497005c0a2801f1f3603fc12181c707822d72121c0ff07822c72118c2310486092600b801f028b051459342439f3a067c7a64231a1922c3c00f8b0c845b18f42ea8cc70bde1982106d3811e95041600781810c4204142da820b8b7217dc3e18660820b003c31081f702fe060401e81051b1201d40ec85f70cc21ef4103c12f040b03dc00e4203965e2c7458f8b21003a0bd412f41ff83ee003c0c0818303fe00f403a849c83ff003c0c18181267205fc00781830ac21994074811304061f0c0ff420387820764332880307324bdc1dd80f30402040c00e80dd05ea3762100cb1d0f062c9a0ffd0df21ce068c86740758c4201d20abc5f102ad07de14c800e83a7201c8614113801e05fc0c092f5006e006c0e9811303b209c496f8cc683a7003c0c092f5006e013c0bf801b2ad2044c0ec8085198e138c91540e9801e05fc32193130bbe0f5c074862513d60a6471740e9830205fc007931303a603a40fb41fb84c62d2a074c17f001e190c2ef843d07c60f5c01d803705fe0a5499f83c1007605fc00786430bbe0f5c01b83e3052a0a640748f4283a706040bf800f2776190c2ef843d08320f8c1eb828b07320bfc0fd8201007600dc14a82992a9a1c6c0ff8f4319063e447fd819f064e2c04583880903a50806007817f262606040fbc1f7246107fe38d83a708fa3d120fdc17f05162e24007817f0c86177c21e83e307ae4c4c0fd92311c1600dc17f8295003a2c245a58a83166d07ee007817f030201fc0fbc6430bbe0f84b519627071907d625f848681ef1ba407b41e989a203da0f1c4cf01ed075626680f6839f132c07b41c3899203da0e0c4c701ed06e626280f68357130c07b41a3898203da0cbc4a901ed064e25380f682eb134c07b412f825e4362061c3b10185046e409820a8133046c04c4109876604220b8cc910f4105b635483b682bf011c24f84a10b522374035880302b33474007415588120c5a0a9c6a91be5054614d9250829f2ab4007414da22200620a3d6531cb1051658781c71701040e5b681c7160d037658b81c7171102de0a280f716422cbc2108aff0c3e204c09a8ae5184a0a6400b8d8f0e1225744af896311ea239446080b703b2040c5938c7b01ba2c72081cbd508f6162418540b79b1e257c4728709026a2b9407b881315fe0ff40818b270c1e02dc2f18cd11635040e03586210b1a220c01391690576142402e40b79b1e257c4728957222e1c2409a8ae50532204c57f859b17aa183c23d809d033e06ec2f185e70b2e040c05b942b0ef62c743c983c1206248d40c9414596422cbc2108813184a18fc09a8ae515fe268cb518581002e17bc2f88d8f12ae445c0a281d924c65094a6c41459b1e255c88b96a30c422c9c2c08421102618dca058d6b03ae50ac3f88b1b163e2c743c98721086e0eec27f8ded03ce49aa09fccaf28dd04be7ec85c121ed04760cf8ae2821f03940ac87af2481040e593861729c6169207ec9a9003103ee19682da81df199c92f40ed83160062074cd77160902e60ca8197015f04d459081c51611029e0c68d2d0031025e07480ed00f1024e2d3837680f306140d5404b81fa13e407b403f8ae203da001c003234e4d2c29491aa805f01e407b402d89ee054407b4023acc603da00fc47b01ed003e05380b9001e10540ca83b501de007c37d86a30d8200fc0378023248217f4327809701262952011c00f0172029c07783b50096007c3d48195082a1bec18394152a561e240a38e0719b5007e00f800f0172029c6b982ef009600bc1838415032a03bc01182e50c2e2024057877b266a25744b188f5118200b41b18437102900b6165804b005e305466d8175005a453c0ec40af803e012c017880900460b94077800f014e0ed418380b9082a54941a581e901f60d8c057824d0206251404e893905f1040e02580ef014e003c05c815f19b609ac21c8e2081f7003c05383b501721054183834b0006012c54f89b518f2)))) (q (q (ReplayFast.packedGroup 6 0x166c0ce8011003e4f242f785ed0be60ddc059840f28f61e441f186ad0d6a0a7413495ab047502ce0ce80bf19061c6c84e8f4f073a35da055c3c3001e207c69789828133006404c87830806004454d889912ba50b400e4099838a2c7200bc355033a00440078435157e053c0ec82e3002e02642cd80ab163a21a43c180ff1632103ca3d801906a6049417283ab02661ee47bb40ab93da003a04cc017001e022c4f68b26811733540074017802e014e0e28018802f0b8c0ce8017086a003c3208011078651ec9ca840f16c62cf4641871b017e02941ce8f48802f053c0ec81390c720b8c0078abf0f2610d40ce818f002216240e2801928f6103c641871b017e005c59980ff016a35c200bc0a51eb100460298b61002e2dfc00882e3173d00460298b61002e2dfc16a8b0d081a0044592800f0c7602ac1df881f27821184170801d086248f45a7856d273a1c9c4b4893b22361b94a944017888a014c5b08011164a003c00b81cb291e0062029c0530032022c5bf8011164a003c0598b3b02220262059cb7f00222c94007804f0133071c586408b81162e7c007881f07860074402809927ce04145a782030d7e2dc204cc01d100a003c9fa8011164a10b418a8191167602fc641871b1ebe42ec132847f206d022e2028011164a003c3208a51184e2dc4586861f038e2dfc21a947b272a103c5cb8b3b19061e0c11187e480a70044592800f01162e7c0e28b0d00a651e45bf408b80222c94045880916fe071416a8b0c81170044592808b03962dfa045c011164a003c04581d91bbe0714586408b80222c94007835d038a2dc40db8b0c8023003c321809916fe022c00c80b316c200445b894bb03b24e545288b9703c22e7a008c011173e02cc5b0808b003202645bf800f0c864e545cb80ab0ed100460598b61011600641cf830501322dfc0088b0d001e190c9ca814f172e0764283941714dd02ce0078099021a2dfa045c00f01322dfc045810d16c1022e00793bb16e202645bf808b173e36040ec8011161a187c2058643272a2e5c105801c8133046c5b08149173e003c0598019013207445b88b0d136e2cec00e81550bd502ce0a48b9f101207340ec811b16c2108400786432776006c5b88b0d07360c143cc80b30eea097c0c7896912d604b422788a50bbe0d9c21e82a3169d073608d8b6129762dc404c81ea8237003c08d8019291e2c3430f8149173e20241fe93bb16e20f0414581d9016607344b4877b223634a46419031054a385c5a7428b823607ae06b8018823705245cf800f03a22c344ca891116e22e5c40486172a5e076400e811b14662cea04cc149173e003c0e888090ed22c341ae8b970c4a07642c6809907ae251c9ba40998c4a143442580992c5a4bd20a4c699001d014e0078b0d00a62c9414581eb003a259c4e18b6105e22cea029cb0d029e06fc029408b811621bc59d408b801e1104a5a81bf161a063c20593bb16e2212c062808b16fe149ca44872116c20c141f28b4f02920072045c261001e1104a5a81bf161a4eec5b8884b088a106c00e8a450e361fec1cc8daf10320b3c04542f185e2003c1778b0d03a21fec00c839b27762dc2178c00f083629445b842ef984e003a088d48f022105a60b48f3a85d702bc00c42e98c4a5a8c04481bf05d219e401e8aa285d3022403686250c7e198438d81bf291e36b4175811119062cec1748b3c85d706fc6d6806d0e36207c6418b7f17020ba600f907880db523c03642e782de3c4a172c1d901fa057409284db06223df216dc81d29390b6616c800f05b60b941a78b99014d0b6e16c800f05b60b9609d881f2d6d0b6e98482d9a34e003c4c3934e85070a0c00742d5a79a003a060c0c1072d06961d681a485a7139c00742d183f60bd400e42cd817656ac0ad42cba19643c40d590da85870b0c00e42c78a9e5a12161c709002d0b06401865b140d0afe0ba8293057b471487842b99e56070c86d42b7801212f215ac63d040251442c6817d18b10ac687890db039e3caa157c63d254233ac2b042ab8f8e012a153cf2b0533432c0f490f0852b3cac86581b921b50a4e0f190ca85230b04580870d0675016e02d8c730e160072144d0f902ea43aa142d0d321d6078c7994135a97604d2141c81f1ac909f63d786d884f30ed43c78c8881fb03f400742778c4635f213ac255086e219c6a942718a5216ba0fccafd001e20640fc426fa10641dc0d5907a84d710dc12a950684cf1d4c87441a581aa2f8c0d24263803e3c6a12cc55304b109767b58f6f03563dc212cd2a10aa20b6212bc0e3134909467ab8f4b03563d4a04ac63f24a60254903424f801e1f1c68e424d801e1a4c31e93052389092e2c0800e84872aac00742318cca003a110c63d235506862008f4504ea3d7c0d0845b06423d2210cc1cb164d08364028c5084171e0c40281cc840b3f2485185c12165080631e86210cc21634b5485b50d661f0c3da80a7196a0802074c0e921bd0206040804a8407386c9e982188403127c8968bc3014d07fe2c084af09dd07b620683bd28b5055638582f3101a1084126822104de05544b485e51b6d06d621b81b4836700fc07b876682ff3f647e881e91dc1033e06782251e8d044e33393fc820b103c9b941038c3a007c2e440f38bb2138c04d40e98e7e4412071c3c3000d0276552938e800f003c0bf8105000e) (q (ReplayFast.packedGroup 6 0x3a0dbc621001d06d6321800e835b15fc00741a59032003a0d0c81f001d0676330800e82e7197c00741678cba003a0a6c65b001d050e32c800e8267189400741278c46003a084d07703d23c22060c00f0a0218fc31184950a8d02ae30c8dc880e710ac2138c4502123132026c1731e55009600786010be617ec1f98605004900d62a49280802b003c3128417221a003c0368035020a00541e2800f082e09540ca81f10c0a17ec30086250cbe009633096a3058100560078167002a01b40399241082e53a401a810504aa02ac0608437042a009402640d58d4a1ab43e74025801e0fb41368391023e00944d6800f00da123408d402584da047c3ec895100d6008c40180250fa5013643c8a09009902ae0078167002a01b403992410c4a105c0ec803504aa065406a82050dbe232c72e838280e74444007806d0032003c0368105006a084c1e2806500de02aa00ac00f082e1894886800f006a01b400a800900e601bc0938560802b003c6038035002a1654072813311961ebc007863d0bad04ce007863d0dbe1b842ee411b8156006208cc5d10045043e0ff800e81ab5a8c4a840b1929a02c201ac00f082e1894886800f028618f408c8035020a01b40b38625032a03549339239024e444495e80c102650356007810f0232035401a810500da030408d4143a222003c0b3803500da0574082811901aa00640a1800f00da00640b38035062207620a1cd2301823b7a090c55119b90466007806d020a00d41e2410f801e01b40a640d5801e00d4082806d01820352080cd07001d0356007803501aa18fc082806d082e059c31283c501124b5ca748cb70b020184033880324a64c04174801903b20814188867502850356007863f020a01b420b825502ce06541e280892afa4b5ca74858100c2019c2b193010aca18140ec82c907ea57ec10240c1834a0352058c5d9023207644c481b903a500d600784170c4a00d48864081807e0042011c4f5004500d600780b1001e4fd4007806d018248e401a80812b1e24f44684081801e24f4401843700da105c12a81670c4a0654080838f0f9e0fb42d885ab010219644e186090a960b7a080c437137e0e14087927b07ea0404038848f00d50306007803500da1894888801901565a8c04440ab9a4602aa026d10f001d00d6007843700da105c12a8625032a0674060827507ea21e41ba859b06e628a40ec81a10f8e02040d68121009a1f0c3e380351acd013612a82871d8e0b5a01ac04d06aa0a84044826b00ce0a1c42a80e9025e074c08586a100690686007819500da105c0608ce304e900d601a86c3042221ec0fa40c1801e067421b806d0c4a18042fd80c10b661f0c9c440c18fb20fb43648a0f247203041cb8673023e1ef43d781a1097a008a0d0ccb7001d0676007843700da105c3128195033a09d491c83ed0bf60e5c3de8660833b003c21b819d0bf606843de938883430fb41cb893d1a6a27e41138e0c833b003c888819d0d5e4ae43bc828f221d06760078255082e06541ba85a9199204ec312829d179206748ed800f082e095431281950cb20364304854b26e1067600787c9269219920c8d6a3001d055656187f71a7102c6058910e8267004400e8709215d046e6918f12820b241c00740ff9992233c02540c9929a002499640b38266083412940ab85ce3b82052c6af0dd9026620981b502121f641c4403f807e007202ccdef01c64a5c25d92991459005e0078d25002d014e1dc8da5103e1e3c45982790a721f4c3d68cc1190e1bc200bc01700a602645ad840316e60074007881f0022029400c87090eba21a40e281d9166a2c7c0a7840f27ce10cc5bd86651692118c2b682e100b1029600b805301322d6c5b9801d001e207c00892f90786003c384886913662cd44ab840f05ee445c16d94ff16922dec1048b1e8133014c00e800f103e294405280ab020a529c641809901662dac07f8ba68167067405f819f100a3d7a04cc0a5001e207c0828c8300a602aca53877b25f20b8491e856d0772294400e80110c3a067404c811b068e201488e9037047e42ea052c053033a049426d8099801e294400e881f00224ed420780bf19061c6c79c8fab100a20b2029c283001e043400e8017103e004458f840b00a6003ca44947716f610c46d48b48802f003c40f8ce30132005c5d380b3164e0074007881f0022029420683bf08c210c42058da916a1029604c8b63080602cc5938017174e0074007881f002218740ce8da90e1220140e28b511bb600649f3895f12c24be40558b3d017e529c445883b05c202940d040b38132005c007881f033a00446d18da5021a2e9c154801d100a376c4ab91171ad6055204cc00f103e026408680c901660062064c00f0132043400b881f019105560ec866501f3155c2a9800a819300740ce859b02ca049407c80110c3a0aa438480c916d620147d580c7231a49245a387271f590266007881f01320efc16c815500320044530801f0112063e84d81791e35055604c83bf081a005c1aa800f103e067491e947b01560b643c6878902224f242f78155257215440f6891f0fa2008c97082691106227c0514155801e207c008801f003a4334869873d0e86432ca6690c8823715545a241119a5e003a04cc099001e207c059ca61016502d63038235047a19cca2040b381560f0c007881f02ae) (ReplayFast.packedGroup 6 0x4dfc06381a1034a00048c6813d225e46743d980d50e2a1bdc0f2803b299a0bfc19e4001814e008401f8027028606840d288030e3601b42de8a91018e01aca66826923d208a401d80a5003a004400080f7204602f48e08381070e09541fa828d04de014c01b90a4817b03dca66812d0e361c04035833d019e0b84140828d05fe06cc1d784371282250c1fa886b22360e1406a87cf0e2a1dec37b80c51812478c60640a7804216f454880c70e360684100809f261a01b40188059299a47a405e8037007600740088145003e03dc80a8225209d027e0448020807f008406384a5043600a60188088804f008401380c7043600fc044402780422a4406640218042029c9c18027299a012a013c14d028600840539383100601ac01480270aa6027a013c0a72706031c380802700461bdc337409fa99a008a014c18b02350086063880300d61f1c0ff814d0042008c014809f0d621b3204fc7c703fe050c06380210046154c401806b0342053438d802903b606f404f8951207d027e2a4814d02861f0c3e381a1100601ac25d872b04da2a9c0578145003a004404f801f01ee3c7482782272029076e0be82c701720062014c70100f2009e01382c680431f1c0ff87c30f7a031c014853127061abc2cd802100f21c5495c96850de6087486c90f71f4643d487990230d8e1dac0ed86a104f1087610e81cf0482406210ecf2d1e5e3cc4775821d1db509e61938784843b1b140ed869b064e317a0ffc04b021e58d20cdc3d7043903360d180cd05e5055e0e681b70105043e0db81f080b703ec0e5805a815f02bc6f441078d9e0bcc16481b902ae0534087819b018e07fc17f8301231a01b4134810700220514122801f219507fe36782c9018e0bcc0dc8157029a043c13c415783360c0433986cf059206e40ce81b70936031c0cd81570ad60c2c0ff8279852a091600e8709002107fe07182691c16260c6e284130f21066e36786730cfe06841e181570616260c0cd81b9059215ac13c94cd04d207fa114c0631bf202120cdc3c30342260c36786730cfe0f0c0c69355031606840ab81b9059215ac13c94cd0f8a066a10bc1270935041e12a81b9105e088c5e787c1299a16e40518039020e085a0ffce0b033707b40519476821f36240a9810e823b06e4111410f833a1f1c05340ef831a0472055c2ed163500de01b90ac81432c840558b08806f06ac84d403583360a7a018c1cd006e00d401882310306028408784e50f76174a050c037006a00c4042803b014200fc17c818300b20abc0718081171e408201bc0e3039a018c03380652d1217bc0ce8037152a436201bd0a30466414a01ac0e301de01fc01b803b007201640c381ff200a00d485192a1045100d601a85d108ea429201ad0ad2146173401a41ff81c603bc01c8187006e01fc02c803b03fe173495085d1006a44d411f8237844a416210fc1a10fa100d60e686d3006a07dc41986f103820b040d083dd1ac2371418041ff8076406403f805903fe087c112905283ff00ec86c816d847e4062077c031010a13b40874031839a00c40ff8bbd1f0500c601e816d0d6e00c4077416d8f4640643d180e321461e8c0b6823f21b1084623a81c116e90376413887d0421026e7cf8f9b03563e8a02ec1ab21f1004e009805c807f07c40ff803f03aa060c0e6809b009605ec2ea8067021e4a62052c0dd165d026e11887bb013600fc0bd81f1024e07fc0ea92cb299900fe11882450f8207fc11b80e303e2049c052870104d60bc40ff930d028a07c40938011021e00fc00f89a6848b091411b80e3030e07c409381ff014a07340c18a4104620d3c155803b0f9e174425642ab839a1eec35585d2848b08dc0f88127039a08c40c182450f76174c27294cc848b07fc0f881272c4208dc0718187014a09143e792b30345091611b80e3030e07c409381ff014a13bc2e887cf01aa529211bc1f1024e07fc11b96352b4a06343e38230846f0634155823083ab011c6ca40979bf2058c24e809700e90706353811f0f99068e0d190c52186070486441a3834643540d590e28347068c0ea90d880a708dc1229022801f014c007417782ee003a036c06d001d0b06160800e855f0abc00742b5856a003a100c201001d0c2e9fa800e80fb01f4007422d845a003a046c08d001d03ce079800e813b027400741138226003a03ac075001d0886110800e812b0254007430994c2003a181d449001d09de13b800e85f7377c00742f9a666003a0abc157001d0bde34e800e85e748bc007404f809e003a178d22b001d0086010800e81d703ac00741c98392003a0d3c1a7001d0ba697b800e8137026c00742e79996003a172cda5001d0436086800e81df03bc00742df9b5e003a0d8c1b1001d060e0c1800e81430284007422f845e003a152c2a5001d0b6e6e3800e85b311a400742d79342003a16ac4b1001d0b3e4c8800e80ab015400742c990e2003a154cc87001d0a8e635800e853b2944007428f8e62003a145c9d1001d0a0e66f800e84f330dc007427595a2003a136c757001d09ae91e800e84cb51ec007425fa6ea003a129d377001d08f69c7800e847751440074223a712003a10ad43b001d084e9e4800e841b4be4007420ba4d6003a101d2f5001d07fe930800e83eb199c00741f1a3b6003a0f5d21d001d078689c800e839b18f400741b98c7e))) (q (ReplayFast.packedGroup 6 0x7dc0088517012a04f2018c1f700610166125820a807300d40528059003900c600380390f2606940188803006a01740ec81bf003a029431b806100b30b0c05b805916110186008942b0e6e25a202ec08d002500e600980e3030e01fc018803501e61f3c0ec81bf26aa00e4271805d03ee018419e82ff058608d495d96210d06082a030cc7f254206bc06f92c480bb06640094039840a04bc11f88548027004c03380e3253d004e00380130f76004c00387c7030e00e48cf81f71b12000401880350bb20e4c0ec81bf040a074c12481a7179e21540d287c1048a029407490ff06461e645ad40138026176410381d88027001c00987bd030d004e0fb80070002200c0358181007201748d3801300ca091411a405d83ee001c00082450595004e0dc849d0026127a018c1f725fa06d42ef83d7006204cc0368e2e806354440da8d631c3600d417f80e3030e4bf404885df01ae1a240cd862d03b2038c003930b0f760392003c007067208c41258231035a00c40038061231606e4111867900ba0e5407187d080bb0c2c01a801d014a02d4402805c80c308c40dc803500620764185930b1b12088c12486d103a5001e01a80610426001c1188187023200d4003818704620bfc01881d9240a154407286d1020d0466125929929a2019ca6f4061a5fa0184a888e1b006a0bfc0038231030e4a6427681078fa64d5419e40e5806a0bfc102822b088e07ea05ac249218500c6018823d094a1fd201ac20d016a038c0d0826b006a18d41bd830305c6022c98b86d1024e1f4c30382452c421ad411a4035834200d400e81bf037207dc1848223048a004400b8b0f162e007c40281fc816b083401a81bf016a07dc083819104960c242f985f5036e012c016845b096606340c580e5008e198c094816317ba25ea083c1f7016a06841e1821f0fa606340c5813b2566008a05ac0b503420f0c10681c10222041c37840b5816a138413540b58da600d4b42830c806b00d408881a1078607049988035034208f42f7811108ea234a01ac111006a00c425281a1047a17bcb44817b0296046407187d30eda021498f803b016a103c13283e101460d24af940b5806a07dc08c80e3034200c4252823d0bde5a240a5808500764a5c38d81ed190602d208cc031094a07340db858d04764bac550817b175500d61e1818b031a07dc01a8111043e472c08c40358316052c0de81cd036e163401a867a837b17cc01281f0834f06dc0c881f718f506660db819082f31c6c0bbcc831eb101de03b817082eb004406a801c82e3004400e94cd01a905ae0d380390b7a509c97e415782ae19e20b4c1270339057e687881319e1054e6738b08827b3d6c2328f5282373cdc0b48ed480bb01748694095a4360252087c04b03461294018410983ee043c33c40fb962e1e6458340ef8086011c10140ed824a482c206934081ab1c2400140c19a663aac0f48e78816704c405940098602231c17f40038012030400181c321c9000e00180090572435a060c00300120ae4793400980060ac40018009052901360d6801880134d247ac80091f4a06e406087c70406013407740c18d52088c10b819c801306b40a940038006002423c82a680133cac07d800301aa1b4c060847900123abc40187c700d642bc163817901d903ee10980d58182000c23c8009026606dc0a691010022007400f8b0f002e204c5c040c19e56000c0f190e48013049c0d6943680073abc00180d50012049c0dc81ad0a02090c0bb804302b2200c87886a90da6592c26e815f22d2333c49a85672d0a076412780c10e4209fc0b581890f76007407e81f9072636643b081710c6e25943f840098006002406acec51d061aa434f40098006002486580d5234e254406489c481ab3abc2a481c9057903460c587bf0f8e0272004c0d100120a4c86340d18012000c75780d101aa07248e282bf21d9034600180d101ab032487840d18be2000c75790f1238a054c15d400980063abc78f8f351a7a1aa4068849b093e06dc004894d22d215240f840d18d5234f475781b9035a140412180430942088448f85668007000c79540cf86ee06e42a485a6819b06b42a492b30392472c03c4003819a1b9400189511aa9000e0ba90e51d5e07340018241204903363728298817b06b424e40a7a1d63ccc0e190e0814306dc0939350813f00fc04f80a1039e3dc415690f281433b5c1568f2c813f43741568f6e80e73ccc87c81e921a5016632a8d6e80a703ec0e28290807f420c78481cf20f500de14d91ec804f00dc85140218212420a000c1a10042000404f802725fa018494c8007030d009e01f800126fe031c0d28053004e07643d994cd040d009e0d0871b013e01b40108a91004e00fc0008011034a0294029814d02860204380880300d61764663968927ca00c43c987bb0f6a061c2ff8145006e00e400f86150332104c0508059151610b403940a181a200740528081018e1c0405381e7150a1c843b184470141029e92494d1150901664a08943222e238423987ee80a7027c02c81d9004e00041dd81870e3601b401f814d028600840d081a51006029431b801d007203c454880810e024a64918806500a603dc1c987210f261d7c3f5405380221bdcabd856b0e2a530427d81450b12007c30a85a11cee4bea000c021239a008404480a70042018c01f80270286) (q (ReplayFast.packedGroup 6 0x26c0e68143006500a601d800b007a4634014403d80ee001453480228053001403b803b0046009c018800b002a00a400c403183721bdc99d402980b60ac2013c00500ee00ec011800b004e00a4015402f836a026a015c063035a04cc0238023234e06e42a680d901a600c40498091002a021c346402984a6041429995c8804f06b40028077007600a401f8023004e002c21881a100c6011c0dc854d0aae036c06c80930f9249fc8b580a90e361d02014c00500ee00ec0118027077e332400582c5207d009e00581ad01b60baa005c00500ee00ac00580e3299e509c07c803d004d00360d08276801706b403b8005005600bc02681b500c6011c011854d0062001403b8023008e018c015802f009a06d42a680930016003424e859100e9002e03b8005005600bc026855705be03e42a681b5008e008c014849b0cee166416087c900160dfc03c402985ca00a2026c063008e008cb1e9605037206b42a6849d036e45a42d7961500f100ae0d6803b000a01dc0dc802b009a00a2005d23f00160b72026c00500ee008c03381b70a6e0914158402b800a01dc01d8023234e00ac04f804d07722fa42bc404d80ee001401d8028805700ac035802b009a00be0028077006a00a2015c02b00be04cc093802e80bf00ac0d08212805f005c581402b82ca0224002807700530bfc168803e804306943d29685005500260008c8300050016002807f005e008404480290aa6254403b805f00e200241e28551024201ec46283011932296a03dc1ad059e0ce400c807b012900262a98951086e1544004812080ff00bc0108089000a00a42a9807703420ee402b933700e60574aff807b83b202cc0bf402f80ee00140148021011225440d682388043001407183bb037e00a44a88077035a00bc05f80bb097a19cc4918021050e40fa017c0290aa206b400280e307820eec01a855312a201dc017802100fe09cc04a4021806a0964010402f835a33242a880350aa62544017825906020024051807b018e0ada017c03505fe0b44773402983ee01dc01d804b234e020419b4005894a00a400281f701090016002826b000a154c99b803502b20ee41df84a5005201dc0178d410b9a499c8b780752c4205d2017c159000a0bec1df8035094a00a410981b7024a01e2002c005094a00a40e6807702b20064017804b02ce0b9c008853701420ddc8e580031a822c4428c811a805f001403b814f094a00a40ac80190a92029401780b9011e06dc0e481a900be4abc3e4408f86ee1f2469a808e814b05640608073002200bc69a82630392057c402827a800b01dc0ac80a50102298c95084a50052043c00281f2814b056403b81cd014a469c053822306ed029e53192a1094a00a43e480f500be0332052c0d706161294014814f00e600d400e8805014901de05380e300ed029e04480778f8e05640b8406b81c60132015c02b000e0222028c11d093900ae01580a7050a01441448f3280a309340ac80c880573f7c03b80731e6643e401581ad21f2073c8708ebf00d6033c3e4402b9e66073c8708ebf00d6154c36e81ad019a3dcc8d38951097a15448169061220600ac36182b300a1023e0d680cd13c9015e01a80fc80a30774028830b03b202ec7ae808f0196015c429813710fd01de79981ad00ed02f616b809b832a14cc12f8203082a09c40f7409580e60216000817480c73ab469a81cf1d1d011e7558e8d039e34ca019c027023a013405e803d008e0a6c6954027810a008c04d80890066008c0718027088e00d40df800700c62c240cf80ec810b02140114033804600ec0138033010b0174044403b81c60222019c0df03b209bc1cc80e51f4643648648197032600cc81180e910ea213406f81d921b2065c011826f05fe0a8404a9565058a094496e825c80674324019802317c200ec82c82ff0602382c04281dd05420a1c12e806304a2023c7ec80e106b60372076d31f04a103a6190838b04c20c02072c0e502da0e64011803b0d010396011808903560e6401191e9007608fc80940df8046034601a808881230c04048803e816b4d2c89680ec813b00d40484095804e025411f82331fce06ac7f24095846e408a048c71f003901fe17f843f0011017e0aa805f1572089c708407185fe0086168802080cf116c0ce4065aada4a6a024c40d077e10bc18387af08d609f40a38a52808b201423e4005999201246c686b7269e0f04002841303ea044c08b82a318ee1644a0a8045031101760bd8006808b01c40b181eb054a07d491f81e525c5010600380350082062c0c281cd029e08b46f783c1014a2014950805d18b216542c68129008a40fa02ec1bd000e08c417b809d019a01ca020c0f700ba001c0c583c1030a01040db811500ca1ef4109406583b2001c0978951207e4fc400181f704890176003818b0f8e034408e8041800e062c1dd83c1030a010402e806500ce092c0164067a54200d40fb824b032213e40ea82c31389019612580fe80bb001c0c587c7061101061e09457006a05140ec80f107760e6402087bf268a253442a8989044e352c085404181ee162401a8fd900ba0104030cb6d02722c8202ecc2915fd01060e38619163e2c74182805d0ef601042d1405d8f0643d2018c5af2395004e003818b039a060c62c4007802601fc003803109da13ac45687bb05e203cc0ec826703a6) (ReplayFast.packedGroup 6 0x3400581f7002200740098007000a07640048b810e12003c00f81fd0002000c0ab90ca801f06e400281d900260054005819104960b6c03e84af011a17bc1188721018a174c09687bb027e2b245d08b20801306e400281d903ee001c008801d036e08ec0c8800101060352002c00b00122c24080800503ee001c2df800b00220074384800f00122c22007c1b903ee0064099819d000200a400190af006e05bc7ed4009802a18dc0fb80070032002c008801d081633445a581c5231a2c82003c013002a002c0fb8011003a003c004863700362c2400b87091316102c4ab895f19a2092c435911710722d2c3f787f11ad646343c9872116da2c840028437292e001c1c0937b018a06cc17091910139005e00a87e70016109c39a8016802700543f382728013076400a800b01ae2c8431d81f700220024584861d001e092c3f38017004a007410787091316102c4ab8927007221ac3908793000a091c003812d1812031400987d103821bc2009c24b029a0004757894e801f06e400a800b03ee004400e823102e60bc430d880316121c244c5840b12ae21ac00781d90026035c0968b21124e2554604400f837208c4401800b05e22c240fb8011003a00544c58957222e07845c08637281635ac0eb8b4b16da2d7404c871b001e02fc0bb4015801600345c481a5051e00340058b09029e07640d281f700220074384808b170200545ae89b312ba0c2447a8102802b0034005808b17022c242058015029e076414e81a502922c8403081c515de0f0401083e12506008c02a88ab0f99008e1e0801500420f84941814f03b206940fb8011003a1e4c091812b0046255ca16877b0fa608bca6640238c72162447d85c680430694a5681b1023e1e343e94015801a002c0fb8011003a2cdc386801505de003c05f871b1e8a0b3c17e4015801a0b3c99f400b83ee002c00c801501ae00740fb80111b1e255c88b88130016006400a951103b24634010802316f6502c5a4402383ee00548c681d9003a00446c789631182255c88b881307fe35ac5ac82ed074247ca010c149002b07dc0058019001207dc222801d102600540d2808b0612092401390d2802b005458b801d03ee00446c78957222e2bfc31d8813083e35bc00580190e1221ac4af883907fe186c493872104122c0c01080fb03b20b6400e81f70022363c4af883910261c2417a81b2804335bc3c9801d0c76107c0fb8011077610dca4b800707024dec17a81b3018a016200ac445003a071c05b801d03ee00440e38d8f12ba22640118015163a0e6c1828a6f01162c9a00ac1c7034a053c14e801d03ee0044409800b00320f04003821505d215b41678b1b108a122439083090042537a005c1d10056002c0e58afe8017002c1ff801d102607dc0088d8f12c623040158219036e111400e81cb042a244458e8017075224942268b19002a02aa015c01d03ee0044384800b02ca00b40e88b0f026600aa016c1d1005e244400e81f70022363c4b188c112ae445c40983ff005900be017816503a200c4582402f82ca00bc0e8803101162c5a018c1b703ee004400e8709005700ac169402f875200740fb80111b1e258c460881307fe1c240b2842103a2113417683c9037206dc11181f70055002e0e881f70022007400583ff1026363c4ab8963222e23040e58aff005b00b4583841b0746113417683c8805b007414e8135162e0764a0583c8801700b40dc801d03ee004438481330b360594222800b033a0b5c00f8001219500b60dc81330b3605940fb801103d600940c8801f02d602f4002818e80570644014c00102d6000a011c29d163d002601a804f061607dc09981910012017412b8202802f005c216841f1711005e5908421165d003e0a98010801b00340888004801b06e40d08223022206e402b800d03420b5401a800f002e0194092956d016a04348cd821110ee02c200bc05701a234b2007c035001e02240d0802700e6012c01195ff002d003e0dc81a102d100360d0800d0f5e087c0e087cd0222012437886d305161e42006c1a102b200a40dc800d001e015c0d082d5006a02fc05d8c6f018624840ef833e80530684aea8028802f06e40d082d5002e0072014c1b9001a003c02b829d03420b5438d802900a63d62014c1bb03b200ac022801c801b06e4217829d03420b5401a9337001a0b94086846101ce03ac2078e1502f21c6c00e84db048a01147d5400f801e06840ac824b055200c41418029005a4ae40174029806a00a2018c1a102b200d4034815b2c0a31bc007824b05521c6c014802f8372068416a8035059a0a6c01684a3052e0042007c035006e015c0078d2c805b10bc0d081c10fa6087c35983850046012c1259472801f06e401a829b03420b540a8800f23b1005e00b8805162d001e003818a805704c47ef4029aafa22da013c005238a0ddc3e9400b82020baa002c077000a002c01681090345002e0138035000a01dc01d8023001600a418581bf00da02b401580ef045a00240b0825b028100a601d80270016463403b80050782008c66483bb003a010481f817d237a01bc33981f709360ad404b40278016009c014802f04ea02ba017c029004e001403b803b00164cdc0d093e7035a008c00c803100a60ac2014c00500ee00ec01180290342094c299804300a100a600280770076018c0118029005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39992 : (runProg 6 (evenMask 217) (s39992,get4 s39992 0) p39992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s39992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z7511,(R u1 Z4 1)⟩,⟨Z936,Z4138,Z936,Z936⟩,⟨(R u29 Z1505 29),(R Z5038 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3506,Z7662,(R (R Z188 u72 72) u84 84)⟩,⟨Z1125,(R Z4454 u120 120),Z1125,Z1125⟩,⟨Z1733,Z5476,Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6550,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z481,Z3721,(R (R Z7826 u44 44) u108 108),Z481⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z4753 u8 8) u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5779 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨Z605,(R (R Z3982 u8 8) u72 72),Z605,Z605⟩,⟨Z1400,(R (R Z4852 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u103 Z2061 103),Z6126,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2964 62),Z7206,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3314 u120 120) u126 126),(R (R Z7539 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z988,Z4202,Z988,Z988⟩,⟨(R u29 Z1557 29),Z5114,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z6444,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z256,Z3572,Z7696,Z256⟩,⟨Z1148,(R Z4538 u120 120),Z1148,Z1148⟩,⟨Z1762,(R Z5583 u120 120),Z1762,Z1762⟩,⟨(R u49 Z2531 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z506,Z3773,Z506,Z506⟩,⟨Z1321,(R (R Z4773 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1947,Z5982,Z1947,Z1947⟩,⟨Z2787,(R (R Z6849 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z696,(R (R Z4007 u8 8) u72 72),Z696,Z696⟩,⟨(R u20 Z1418 20),(R (R Z4883 u8 8) u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2158 u44 44),Z6186,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3028 124),(R (R Z7265 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,Z7575,(R u65 Z67 65)⟩,⟨(R u20 Z1005 20),Z4251,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1595 93),(R Z5218 u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2411 109),Z6476,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z298,Z3619,Z7733,Z298⟩,⟨Z1177,Z4651,Z1177,Z1177⟩,⟨Z1819,(R Z5649 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R (R Z6652 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z542,Z3826,Z542,Z542⟩,⟨Z1348,(R (R Z4808 u8 8) u72 72),Z1348,Z1348⟩,⟨Z1973,Z6016,Z1973,Z1973⟩,⟨Z2844,Z6965,Z2844,Z2844⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4031 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u124 Z1455 124),(R Z4917 u120 120),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2209,Z6254,Z2209,Z2209⟩,⟨(R u124 Z3089 124),Z7338,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R (R Z7617 u44 44) u108 108),(R u65 Z115 65)⟩,⟨Z1095,(R Z4356 u120 120),Z1095,Z1095⟩,⟨(R Z1655 u80 80),(R Z5299 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6512,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z408 1),Z3672,(R (R Z7781 u44 44) u108 108),(R u1 Z408 1)⟩,⟨Z1201,(R Z4720 u120 120),Z1201,Z1201⟩,⟨Z1850,(R Z5698 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,Z3878,Z563,Z563⟩,⟨Z1375,(R (R Z4829 u8 8) u72 72),Z1375,Z1375⟩,⟨(R u103 Z2024 103),Z6070,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2862,Z7039,Z2862,Z2862⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4074,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),(R Z4987 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7489,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u62 Z3268 62),Z7517,(R u65 Z19 65)⟩,⟨(R u20 Z944 20),Z4147,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5058,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3530,(R (R Z7671 u44 44) u108 108),(R (R Z192 u72 72) u84 84)⟩,⟨Z1134,Z4486,Z1134,Z1134⟩,⟨Z1737,(R Z5499 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2517 113),Z6560,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z491,Z3735,Z7847,Z491⟩,⟨(R u93 Z1286 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5807 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2748 62),(R (R Z6822 u44 44) u108 108),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z3991 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1404,(R (R Z4858 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u45 Z2084 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),Z7216,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R (R Z7549 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z993 20),Z4210,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u29 Z1567 29),Z5137,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6452,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3578,(R (R Z7705 u44 44) u108 108),(R Z270 u8 8)⟩,⟨Z1154,Z4552,Z1154,Z1154⟩,⟨Z1774,(R Z5594 u120 120),Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6620,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,Z3795,Z510,Z510⟩,⟨Z1328,(R (R Z4778 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1951,Z5990,Z1951,Z1951⟩,⟨(R Z2810 u39 39),(R (R Z6863 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4012 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,(R (R Z4889 u8 8) u72 72),Z1425,Z1425⟩,⟨Z2171,Z6200,Z2171,Z2171⟩,⟨(R u124 Z3032 124),(R (R Z7277 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3375,Z7583,(R u65 Z71 65)⟩,⟨(R u20 Z1009 20),Z4322,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u16 Z1625 16),(R Z5231 u120 120),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2421 109),Z6486,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3635,(R (R Z7748 u44 44) u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨Z1183,Z4671,Z1183,Z1183⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6660,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z546,Z3847,Z546,Z546⟩,⟨Z1354,(R (R Z4814 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u103 Z2004 103),Z6034,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2848,Z6987,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1470 29),Z4927,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2213 u44 44),Z6270,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7346 u44 44) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,Z7629,(R u65 Z125 65)⟩,⟨Z1107,Z4378,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6524,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R (R Z7801 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u20 Z1206 20),(R (R Z4737 u8 8) u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1857,Z5718,Z1857,Z1857⟩,⟨(R u20 Z2647 20),Z6795,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z567,Z3882,Z567,Z567⟩,⟨Z1383,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1383,Z1383⟩,⟨(R u103 Z2028 103),Z6080,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2893,Z7127,Z2893,Z2893⟩⟩,⟨⟨Z883,Z4087,Z883,Z883⟩,⟨(R u93 Z1493 93),Z5002,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2308 45),Z6382,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3216,(R (R Z7494 u44 44) u108 108),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u62 Z3278 62),Z7522,(R u65 Z23 65)⟩,⟨Z962,Z4164,Z962,Z962⟩,⟨(R u93 Z1529 93),(R Z5069 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6428,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3539,Z7678,(R u65 Z221 65)⟩,⟨Z1140,Z4511,Z1140,Z1140⟩,⟨Z1753,Z5531,Z1753,Z1753⟩,⟨(R u113 Z2521 113),Z6578,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,⟨(R u93 Z1299 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1931,(R Z5865 u120 120),Z1931,Z1931⟩,⟨(R u62 Z2754 62),Z6828,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z3996 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,(R (R Z4863 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u109 Z2116 109),Z6152,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2997 u126 126),Z7233,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,Z7553,(R u1 Z42 1)⟩,⟨(R u20 Z997 20),Z4226,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u93 Z1581 93),(R Z5153 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z6460,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z290,Z3591,(R (R Z7715 u44 44) u108 108),Z290⟩,⟨Z1164,(R Z4576 u120 120),Z1164,Z1164⟩,⟨(R u103 Z1797 103),Z5608,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z519,Z3811,Z519,Z519⟩,⟨Z1335,(R (R Z4799 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1962,(R (R Z6001 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u103 Z2830 103),(R (R Z6867 u44 44) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z724,(R (R Z4022 u8 8) u72 72),Z724,Z724⟩,⟨Z1440,(R (R Z4897 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2182,Z6210,Z2182,Z2182⟩,⟨Z3044,Z7311,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,Z7594,(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),Z4332,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1639,Z5257,Z1639,Z1639⟩,⟨Z2435,Z6494,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z341 103),Z3645,(R (R Z7752 u44 44) u108 108),(R u103 Z341 103)⟩,⟨Z1192,(R Z4680 u120 120),Z1192,Z1192⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,⟨Z1358,(R (R Z4819 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u103 Z2009 103),Z6052,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2852,Z7001,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4048 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1477 29),(R Z4962 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R Z7355 u44 44) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3471,Z7638,(R u65 Z129 65)⟩,⟨Z1116,Z4402,Z1116,Z1116⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z6536,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3707,(R (R Z7818 u44 44) u108 108),Z459⟩,⟨(R u20 Z1214 20),(R (R Z4741 u8 8) u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1866 u108 108),Z5737,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6802,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z573,Z3886,Z573,Z573⟩,⟨Z1388,(R (R Z4840 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2042,Z6088,Z2042,Z2042⟩,⟨(R u113 Z2928 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,(R Z4106 u120 120),Z908,Z908⟩,⟨(R u93 Z1497 93),Z5011,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u61 61),Z7500,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3296 124),(R (R Z7532 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z983 u84 84),(R Z4175 u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1553,(R Z5098 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6436,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3566,Z7687,(R u65 Z233 65)⟩,⟨Z1144,Z4531,Z1144,Z1144⟩,⟨Z1758,(R Z5547 u120 120),Z1758,Z1758⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z502,Z3763,Z502,Z502⟩,⟨Z1311,(R (R Z4769 u8 8) u72 72),Z1311,Z1311⟩,⟨Z1940,Z5974,Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z6838,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4002 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1413,(R (R Z4870 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2133,Z6180,Z2133,Z2133⟩,⟨Z3018,Z7243,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,Z7565,(R u65 Z63 65)⟩,⟨(R u20 Z1001 20),Z4236,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1591 93),(R Z5179 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z6470,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3613,Z7722,(R Z294 u72 72)⟩,⟨Z1171,(R Z4606 u120 120),Z1171,Z1171⟩,⟨(R u103 Z1808 103),Z5633,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,(R (R Z6644 u44 44) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z531,Z3817,Z531,Z531⟩,⟨Z1343,(R (R Z4803 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1969,Z6008,Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z6912,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z767,(R (R Z4027 u8 8) u72 72),Z767,Z767⟩,⟨(R u124 Z1446 124),Z4908,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2186 u108 108),Z6238,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3082 124),Z7326,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3403,(R (R Z7612 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4346,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1647,Z5278,Z1647,Z1647⟩,⟨Z2469,Z6502,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z345 103),Z3652,(R (R Z7776 u44 44) u108 108),(R u103 Z345 103)⟩,⟨Z1197,(R Z4696 u120 120),Z1197,Z1197⟩,⟨(R Z1843 u44 44),(R Z5676 u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2613 113),Z6753,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z3874,Z559,Z559⟩,⟨Z1364,(R (R Z4825 u8 8) u72 72),Z1364,Z1364⟩,⟨(R u103 Z2016 103),Z6062,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2858,(R (R Z7017 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4062,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1485 93),Z4979,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2239 u108 108),Z6360,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7377 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3496,Z7647,(R u20 Z161 20)⟩,⟨Z1120,Z4426,Z1120,Z1120⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z472,Z3715,(R (R Z7822 u44 44) u108 108),Z472⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4746 u8 8) u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1870 u108 108),Z5746,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6807,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z3976 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1393,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1393,Z1393⟩,⟨(R (R Z2053 u8 8) u39 39),Z6118,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2942,(R (R Z7181 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z931 u84 84),Z4124,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1501 29),Z5020,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6404,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,Z7506,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3264,Z7513,(R u1 Z6 1)⟩,⟨(R u20 Z941 20),Z4139,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1506 29),Z5041,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6414,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3521,(R (R Z7667 u44 44) u108 108),(R Z189 u72 72)⟩,⟨Z1127,Z4466,Z1127,Z1127⟩,⟨Z1734,(R Z5477 u120 120),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z486,Z3722,(R (R Z7829 u44 44) u108 108),Z486⟩,⟨Z1254,(R (R Z4754 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u109 Z1905 109),Z5782,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2736 62),Z6815,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z3983 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1401,(R (R Z4853 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2067,Z6130,Z2067,Z2067⟩,⟨(R u62 Z2965 62),(R (R Z7208 u44 44) u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R (R Z7546 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z990 20),Z4203,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u29 Z1564 29),Z5117,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6446,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z265,Z3574,(R (R Z7698 u44 44) u108 108),Z265⟩,⟨Z1149,(R Z4539 u120 120),Z1149,Z1149⟩,⟨Z1763,Z5587,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6606,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z507,Z3774,Z507,Z507⟩,⟨Z1322,(R (R Z4774 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1948,Z5984,Z1948,Z1948⟩,⟨Z2789,(R (R Z6856 u44 44) u108 108),Z2789,Z2789⟩⟩,⟨⟨Z714,(R (R Z4008 u8 8) u72 72),Z714,Z714⟩,⟨Z1419,(R (R Z4884 u8 8) u72 72),Z1419,Z1419⟩,⟨(R Z2159 u44 44),Z6190,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3029 124),(R (R Z7272 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3353,Z7577,(R u65 Z68 65)⟩,⟨(R u20 Z1006 20),Z4314,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1604,Z5223,Z1604,Z1604⟩,⟨(R u109 Z2412 109),Z6478,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3620,(R (R Z7734 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1179,Z4654,Z1179,Z1179⟩,⟨Z1821,Z5653,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6654,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z543,Z3827,Z543,Z543⟩,⟨Z1350,(R (R (R Z4809 u8 8) u72 72) u120 120),Z1350,Z1350⟩,⟨Z1974,Z6020,Z1974,Z1974⟩,⟨Z2845,(R (R Z6975 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z776,(R (R Z4032 u8 8) u72 72),Z776,Z776⟩,⟨(R u124 Z1458 124),Z4922,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2210 u44 44),Z6258,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3091 124),Z7342,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3454,Z7618,(R u65 Z116 65)⟩,⟨Z1096,Z4366,Z1096,Z1096⟩,⟨(R Z1656 u80 80),Z5302,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z6516,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z429,Z3674,(R (R Z7797 u44 44) u108 108),Z429⟩,⟨(R u20 Z1202 20),(R (R Z4733 u8 8) u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1851,(R Z5704 u120 120),Z1851,Z1851⟩,⟨Z2626,Z6774,Z2626,Z2626⟩⟩,⟨⟨Z564,Z3879,Z564,Z564⟩,⟨Z1380,(R (R Z4831 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u103 Z2025 103),(R (R Z6074 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2864,Z7057,Z2864,Z2864⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4075,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z4991,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7490,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3272,Z7518,(R u65 Z20 65)⟩,⟨(R u20 Z945 20),Z4148,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5059,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2329,(R (R Z6422 u44 44) u108 108),Z2329,Z2329⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3531,(R (R Z7672 u44 44) u108 108),(R (R Z193 u72 72) u84 84)⟩,⟨Z1135,Z4494,Z1135,Z1135⟩,⟨Z1749,(R Z5505 u120 120),Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R Z6573 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z492,Z3737,Z492,Z492⟩,⟨(R u93 Z1287 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1924,(R Z5813 u120 120),Z1924,Z1924⟩,⟨(R u62 Z2749 62),Z6823,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z3992 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1406,(R (R Z4859 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u45 Z2090 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2986 124),Z7221,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R (R Z7550 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u20 Z994 20),Z4211,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1568 29),Z5138,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6454,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z281,Z3579,Z7707,Z281⟩,⟨Z1155,Z4553,Z1155,Z1155⟩,⟨(R Z1788 u39 39),Z5599,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z511,Z3799,Z511,Z511⟩,⟨Z1329,(R (R Z4779 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1954,Z5992,Z1954,Z1954⟩,⟨(R u103 Z2827 103),(R (R Z6864 u44 44) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4014 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u20 Z1427 20),(R (R (R Z4890 u8 8) u72 72) u120 120),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2172,Z6202,Z2172,Z2172⟩,⟨(R u124 Z3033 124),Z7286,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z87,Z3376,Z7587,Z87⟩,⟨Z1042,Z4326,Z1042,Z1042⟩,⟨(R u16 Z1626 16),Z5234,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6488,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3639,(R (R Z7749 u44 44) u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1184,Z4675,Z1184,Z1184⟩,⟨Z1828,(R Z5659 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6672,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z547,Z3848,Z547,Z547⟩,⟨Z1355,(R (R Z4815 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u103 Z2006 103),Z6038,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2849,(R (R Z6994 u44 44) u108 108),Z2849,Z2849⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4045 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1473 29),(R Z4933 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,Z6272,Z2215,Z2215⟩,⟨(R u124 Z3100 124),Z7347,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7631,(R u65 Z126 65)⟩,⟨Z1108,Z4384,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),Z6526,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3690,(R (R Z7802 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u20 Z1208 20),(R (R Z4738 u8 8) u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1860,(R Z5721 u120 120),Z1860,Z1860⟩,⟨(R Z2649 u60 60),(R (R Z6799 u44 44) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z568,Z3883,Z568,Z568⟩,⟨Z1384,(R (R Z4837 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u103 Z2029 103),Z6082,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),(R (R Z7130 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u20 Z894 20),Z4095,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1494 93),Z5003,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6384,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3232 u61 61),Z7495,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z3279 62),(R (R Z7524 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z979,Z4170,Z979,Z979⟩,⟨(R u93 Z1531 93),Z5072,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6430,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z7679,(R u65 Z226 65)⟩,⟨Z1141,Z4518,Z1141,Z1141⟩,⟨Z1754,Z5533,Z1754,Z1754⟩,⟨Z2522,Z6580,Z2522,Z2522⟩⟩,⟨⟨Z499,Z3758,Z499,Z499⟩,⟨Z1304,(R (R Z4763 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1934,Z5954,Z1934,Z1934⟩,⟨Z2757,(R (R Z6832 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z3998 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1410,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1410,Z1410⟩,⟨(R u109 Z2121 109),Z6154,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z7237,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z7556,(R u1 Z44 1)⟩,⟨(R u20 Z998 20),Z4227,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u93 Z1582 93),Z5158,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z6462,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z291,Z3594,(R (R Z7716 u44 44) u108 108),Z291⟩,⟨Z1167,Z4588,Z1167,Z1167⟩,⟨(R u103 Z1798 103),Z5610,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2556 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z522,Z3813,Z522,Z522⟩,⟨Z1336,(R (R Z4800 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1963,(R (R Z6002 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2831,(R (R Z6868 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4023 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1442,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1442,Z1442⟩,⟨(R Z2183 u108 108),Z6218,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3051,(R (R Z7313 u44 44) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3388,(R (R Z7598 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1065,Z4333,Z1065,Z1065⟩,⟨Z1641,Z5258,Z1641,Z1641⟩,⟨(R u16 Z2445 16),Z6496,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨(R u103 Z342 103),Z3647,(R (R Z7753 u44 44) u108 108),(R u103 Z342 103)⟩,⟨Z1193,Z4691,Z1193,Z1193⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6688,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z555,Z3866,Z555,Z555⟩,⟨Z1359,(R (R Z4820 u8 8) u72 72),Z1359,Z1359⟩,⟨(R u103 Z2010 103),Z6054,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2853,(R (R Z7002 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨(R u16 Z790 16),Z4051,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1480 29),Z4968,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2236 u108 108),Z6354,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7357,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3472,Z7640,(R u65 Z130 65)⟩,⟨Z1117,(R Z4406 u120 120),Z1117,Z1117⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5460 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6538,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z465,Z3708,(R (R Z7819 u44 44) u108 108),Z465⟩,⟨Z1216,(R (R Z4742 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1867,(R Z5739 u120 120),Z1867,Z1867⟩,⟨Z2681,Z6803,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z576 16),(R Z3958 u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1389,(R (R Z4842 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2044,Z6090,Z2044,Z2044⟩,⟨(R u113 Z2933 113),(R (R Z7157 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z926,Z4118,Z926,Z926⟩,⟨(R u93 Z1498 93),Z5014,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3237 u61 61),Z7501,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3297 124),Z7533,(R u65 Z28 65)⟩,⟨(R Z984 u84 84),Z4187,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1554 29),Z5103,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6438,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z244,Z3568,(R (R Z7690 u44 44) u108 108),Z244⟩,⟨Z1145,Z4534,Z1145,Z1145⟩,⟨Z1759,Z5550,Z1759,Z1759⟩,⟨(R u49 Z2526 49),Z6592,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z503,Z3765,Z503,Z503⟩,⟨Z1315,(R (R Z4770 u8 8) u72 72),Z1315,Z1315⟩,⟨Z1943,Z5976,Z1943,Z1943⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6841 u44 44) u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4003 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1414,(R (R Z4871 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨Z3019,(R (R Z7250 u44 44) u108 108),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z7567,(R u65 Z64 65)⟩,⟨(R u20 Z1002 20),(R Z4238 u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1592 93),Z5208,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z6472,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3614,Z7726,(R Z295 u72 72)⟩,⟨Z1172,(R Z4608 u120 120),Z1172,Z1172⟩,⟨(R u103 Z1809 103),(R Z5634 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,(R (R Z6646 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z533,Z3818,Z533,Z533⟩,⟨Z1344,(R (R Z4804 u8 8) u72 72),Z1344,Z1344⟩,⟨Z1970,Z6010,Z1970,Z1970⟩,⟨Z2841,(R (R Z6925 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4028 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u124 Z1449 124),Z4909,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2187,Z6242,Z2187,Z2187⟩,⟨(R u124 Z3083 124),Z7328,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R (R Z7613 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z4348,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1650,(R Z5281 u120 120),Z1650,Z1650⟩,⟨Z2475,(R (R Z6506 u44 44) u108 108),Z2475,Z2475⟩⟩,⟨⟨(R u103 Z346 103),Z3653,(R (R Z7777 u44 44) u108 108),(R u103 Z346 103)⟩,⟨Z1198,Z4706,Z1198,Z1198⟩,⟨Z1845,(R Z5689 u120 120),Z1845,Z1845⟩,⟨(R u113 Z2614 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,Z3875,Z560,Z560⟩,⟨Z1368,(R (R Z4826 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u103 Z2019 103),Z6064,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2859,(R (R Z7020 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4066,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),Z4980,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2240 u108 108),Z6362,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 Z3169 62),(R (R Z7378 u44 44) u108 108),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3498,(R (R Z7653 u44 44) u108 108),(R Z163 u8 8)⟩,⟨Z1121,Z4427,Z1121,Z1121⟩,⟨Z1723,(R Z5469 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z475,Z3716,(R (R Z7823 u44 44) u108 108),Z475⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1871,(R Z5749 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6810,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,(R (R Z3978 u8 8) u72 72),Z593,Z593⟩,⟨Z1394,(R (R Z4848 u8 8) u72 72),Z1394,Z1394⟩,⟨(R (R Z2055 u8 8) u39 39),Z6120,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2946,Z7183,Z2946,Z2946⟩⟩,⟨⟨(R Z932 u84 84),Z4130,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1502 29),Z5022,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6406,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,Z7507,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u62 Z3266 62),(R (R Z7515 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u20 Z942 20),Z4143,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5046,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3527,(R (R Z7668 u44 44) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1132,Z4470,Z1132,Z1132⟩,⟨Z1735,Z5480,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6554,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z488,Z3724,(R (R Z7830 u44 44) u108 108),Z488⟩,⟨(R u29 Z1255 29),(R (R Z4755 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1906 109),(R Z5785 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2742 62),Z6817,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z3984 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1402,(R (R Z4854 u8 8) u72 72),Z1402,Z1402⟩,⟨(R (R Z2082 u72 72) u120 120),Z6132,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),Z7214,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R (R Z7547 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z991 20),Z4206,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u29 Z1565 29),(R Z5123 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6448,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3575,Z7699,Z267⟩,⟨Z1151,Z4550,Z1151,Z1151⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6610,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z508,Z3793,Z508,Z508⟩,⟨Z1323,(R (R Z4775 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1949,Z5986,Z1949,Z1949⟩,⟨Z2792,Z6857,Z2792,Z2792⟩⟩,⟨⟨Z715,(R (R Z4010 u8 8) u72 72),Z715,Z715⟩,⟨(R u20 Z1421 20),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2161,Z6192,Z2161,Z2161⟩,⟨(R u124 Z3030 124),(R (R Z7273 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R (R Z7581 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u20 Z1007 20),Z4316,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1606,Z5224,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6480,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z300,Z3632,(R (R Z7741 u44 44) u108 108),Z300⟩,⟨Z1180,(R Z4658 u120 120),Z1180,Z1180⟩,⟨Z1822,Z5654,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6656,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z544,Z3829,Z544,Z544⟩,⟨Z1352,(R (R Z4812 u8 8) u72 72),Z1352,Z1352⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨Z2846,Z6977,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1460 u84 84),Z4923,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2211 u44 44),(R (R Z6266 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3093 124),Z7344,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,Z7622,(R u65 Z117 65)⟩,⟨Z1101,Z4370,Z1101,Z1101⟩,⟨(R Z1657 u80 80),(R Z5309 u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6518,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R (R Z7798 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1203,(R (R Z4734 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1854,(R Z5713 u120 120),Z1854,Z1854⟩,⟨Z2628,Z6793,Z2628,Z2628⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨Z1381,(R (R Z4832 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u103 Z2026 103),(R (R Z6076 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2865,(R (R Z7088 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4078,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),Z4992,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2305 45),Z6378,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7491,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,Z7519,(R u65 Z21 65)⟩,⟨Z953,Z4155,Z953,Z953⟩,⟨(R u93 Z1527 93),Z5060,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z6424 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z194,Z3536,Z7675,Z194⟩,⟨Z1136,(R Z4498 u120 120),Z1136,Z1136⟩,⟨Z1750,Z5521,Z1750,Z1750⟩,⟨(R u113 Z2519 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z496,Z3738,Z496,Z496⟩,⟨(R u93 Z1292 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1925,(R Z5839 u120 120),Z1925,Z1925⟩,⟨Z2750,Z6824,Z2750,Z2750⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z3994 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1407,(R (R Z4861 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2110 109),Z6146,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),(R (R Z7231 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R (R Z7551 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z995 20),Z4212,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1569 29),Z5148,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2381 u126 126),Z6456,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z282,Z3585,(R (R Z7712 u44 44) u108 108),Z282⟩,⟨Z1158,Z4556,Z1158,Z1158⟩,⟨Z1789,Z5603,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1330,(R (R (R Z4780 u8 8) u72 72) u120 120),Z1330,Z1330⟩,⟨Z1957,Z5996,Z1957,Z1957⟩,⟨Z2828,(R (R Z6865 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4015 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u20 Z1430 20),(R (R Z4893 u8 8) u72 72),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2179,(R (R Z6206 u44 44) u108 108),Z2179,Z2179⟩,⟨(R u124 Z3034 124),Z7289,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z88,Z3382,(R (R Z7590 u44 44) u108 108),Z88⟩,⟨(R u29 Z1044 29),Z4327,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1628,Z5247,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6489,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3642,(R (R Z7750 u44 44) u108 108),(R (R Z325 u8 8) u39 39)⟩,⟨Z1187,(R Z4678 u120 120),Z1187,Z1187⟩,⟨Z1830,Z5662,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6673,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z548,Z3854,Z548,Z548⟩,⟨Z1356,(R (R Z4816 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u103 Z2007 103),Z6046,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2850,Z6995,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4046 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1474 29),Z4955,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2230,Z6278,Z2230,Z2230⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7348,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R (R Z7636 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1111,Z4394,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5438,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z6532,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3691,Z7803,(R u65 Z447 65)⟩,⟨Z1210,(R (R Z4739 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1863,Z5724,Z1863,Z1863⟩,⟨(R u124 Z2662 124),Z6800,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z570 16),Z3884,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1385,(R (R Z4838 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7132,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u20 Z897 20),Z4099,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1495 93),Z5005,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6386,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3233 u61 61),Z7496,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z3280 62),Z7525,(R u65 Z25 65)⟩,⟨Z980,Z4172,Z980,Z980⟩,⟨(R u93 Z1532 93),Z5092,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6432,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3563,Z7681,(R u65 Z227 65)⟩,⟨Z1142,Z4519,Z1142,Z1142⟩,⟨Z1755,(R Z5538 u120 120),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,⟨Z1307,(R (R (R Z4764 u8 8) u72 72) u120 120),Z1307,Z1307⟩,⟨Z1936,Z5956,Z1936,Z1936⟩,⟨(R (R Z2781 u120 120) u126 126),Z6833,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z3999 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1411,(R (R Z4867 u8 8) u72 72),Z1411,Z1411⟩,⟨(R u109 Z2122 109),Z6156,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3011,(R (R Z7241 u44 44) u108 108),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,Z7558,(R u1 Z45 1)⟩,⟨(R u20 Z999 20),Z4231,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u93 Z1583 93),(R Z5161 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),(R (R Z6466 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z3595,(R (R Z7717 u44 44) u108 108),Z292⟩,⟨Z1169,Z4595,Z1169,Z1169⟩,⟨Z1799,(R Z5613 u120 120),Z1799,Z1799⟩,⟨(R u113 Z2557 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z525,Z3814,Z525,Z525⟩,⟨Z1337,(R (R Z4801 u8 8) u72 72),Z1337,Z1337⟩,⟨Z1966,(R (R Z6004 u44 44) u108 108),Z1966,Z1966⟩,⟨(R u103 Z2832 103),Z6869,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z4024 u8 8) u72 72),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u124 Z1443 124),Z4906,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2184 u108 108),Z6224,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3079 124),Z7315,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,(R (R Z7605 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4334,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1643,Z5262,Z1643,Z1643⟩,⟨(R u16 Z2455 16),Z6498,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z343,Z3649,(R (R Z7769 u44 44) u108 108),Z343⟩,⟨Z1195,Z4692,Z1195,Z1195⟩,⟨(R Z1839 u44 44),(R Z5668 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2605 113),(R (R Z6724 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z556,Z3868,Z556,Z556⟩,⟨Z1360,(R (R Z4821 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u103 Z2012 103),Z6056,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2854,(R (R Z7009 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z793 16),Z4054,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z4970,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2237 u108 108),Z6356,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7363 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3488,Z7642,Z139⟩,⟨Z1118,Z4418,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6540,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z466,Z3710,(R (R Z7820 u44 44) u108 108),Z466⟩,⟨(R u20 Z1219 20),(R (R Z4744 u8 8) u72 72),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z1868 u108 108),Z5742,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z6805,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z3974 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1390,(R (R Z4843 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2047,Z6106,Z2047,Z2047⟩,⟨(R u113 Z2934 113),Z7174,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z927,Z4119,Z927,Z927⟩,⟨(R u93 Z1499 93),Z5015,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6400,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,Z7503,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3300,Z7534,(R u65 Z29 65)⟩,⟨(R Z985 u84 84),Z4194,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1555 29),Z5106,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6440,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3569,Z7692,Z247⟩,⟨Z1146,Z4535,Z1146,Z1146⟩,⟨Z1760,(R Z5555 u120 120),Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z6600,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z504,Z3767,Z504,Z504⟩,⟨Z1316,(R (R Z4771 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1945,Z5978,Z1945,Z1945⟩,⟨(R Z2785 u126 126),Z6842,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z671,(R (R Z4004 u8 8) u72 72),Z671,Z671⟩,⟨(R u20 Z1415 20),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2156,Z6184,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z7251,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R (R Z7571 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u20 Z1003 20),(R Z4239 u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1593 93),Z5211,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z6473,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3615,Z7729,(R Z296 u72 72)⟩,⟨Z1173,Z4619,Z1173,Z1173⟩,⟨Z1815,(R Z5643 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z539,Z3821,Z539,Z539⟩,⟨Z1345,(R (R Z4806 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1971,Z6012,Z1971,Z1971⟩,⟨Z2842,Z6950,Z2842,Z2842⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4029 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1451,Z4911,Z1451,Z1451⟩,⟨(R Z2188 u108 108),Z6246,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3085 124),Z7331,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R (R Z7615 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z4350,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1653 u80 80),(R Z5294 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2482 u108 108),(R (R Z6508 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z347 u72 72),Z3656,(R (R Z7778 u44 44) u108 108),(R Z347 u72 72)⟩,⟨Z1199,Z4708,Z1199,Z1199⟩,⟨Z1847,(R Z5694 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6759,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,Z3876,Z561,Z561⟩,⟨Z1369,(R (R Z4827 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u103 Z2021 103),Z6066,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2860,(R (R Z7021 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4070,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),Z4981,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2241,Z6366,Z2241,Z2241⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z7380 u44 44) u108 108),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z176,Z3500,Z7659,Z176⟩,⟨Z1122,Z4447,Z1122,Z1122⟩,⟨Z1729,Z5474,Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z6546,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z476,Z3718,(R (R Z7824 u44 44) u108 108),Z476⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4750 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u45 Z1879 45),(R Z5757 u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2720 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z594,(R (R Z3979 u8 8) u72 72),Z594,Z594⟩,⟨Z1395,(R (R Z4849 u8 8) u72 72),Z1395,Z1395⟩,⟨(R u103 Z2057 103),Z6122,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u62 Z2952 62),Z7185,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z933 u84 84),Z4132,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1503 29),(R Z5025 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,Z7509,Z3260,Z3260⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u62 Z3267 62),Z7516,(R u1 Z18 1)⟩,⟨(R u20 Z943 20),Z4146,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u29 Z1508 29),(R Z5053 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6418,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3528,(R (R Z7670 u44 44) u108 108),(R Z191 u84 84)⟩,⟨Z1133,Z4471,Z1133,Z1133⟩,⟨Z1736,(R Z5490 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6556,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z489,Z3733,(R (R Z7831 u44 44) u108 108),Z489⟩,⟨(R u93 Z1281 93),(R (R Z4756 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5798 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2745 62),Z6818,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z3990 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1403,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1403,Z1403⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R u124 Z2975 124),Z7215,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R (R Z7548 u44 44) u108 108),Z35⟩,⟨(R u20 Z992 20),Z4207,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u29 Z1566 29),Z5128,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z6450,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3577,Z7704,(R Z269 u8 8)⟩,⟨Z1152,Z4551,Z1152,Z1152⟩,⟨Z1773,Z5593,Z1773,Z1773⟩,⟨(R u113 Z2550 113),Z6618,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,Z3794,Z509,Z509⟩,⟨Z1327,(R (R Z4777 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1950,Z5988,Z1950,Z1950⟩,⟨Z2796,Z6858,Z2796,Z2796⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4011 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u20 Z1424 20),(R (R Z4888 u8 8) u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2170,Z6198,Z2170,Z2170⟩,⟨(R u124 Z3031 124),(R (R Z7275 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,Z7582,(R u65 Z70 65)⟩,⟨(R u20 Z1008 20),Z4318,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u16 Z1623 16),Z5226,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2420 109),Z6481,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3633,Z7743,(R Z321 u8 8)⟩,⟨Z1181,(R Z4659 u120 120),Z1181,Z1181⟩,⟨Z1824,Z5656,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6658,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z545,Z3830,Z545,Z545⟩,⟨Z1353,(R (R Z4813 u8 8) u72 72),Z1353,Z1353⟩,⟨Z1976,Z6028,Z1976,Z1976⟩,⟨Z2847,Z6986,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R Z4035 u8 8) u72 72) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1469 29),Z4924,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2212 u44 44),(R (R Z6268 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3096 124),Z7345,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,Z7626,(R u65 Z118 65)⟩,⟨Z1102,Z4374,Z1102,Z1102⟩,⟨(R Z1658 u80 80),Z5432,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6520,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z3677,(R (R Z7800 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1205,(R (R Z4736 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1856,Z5716,Z1856,Z1856⟩,⟨(R u20 Z2635 20),Z6794,(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨(R u16 Z566 16),Z3881,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1382,(R (R Z4833 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u103 Z2027 103),Z6078,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2866,Z7113,Z2866,Z2866⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4079,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),(R Z4998 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z6380,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z7492,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,Z7521,(R u65 Z22 65)⟩,⟨Z954,Z4163,Z954,Z954⟩,⟨(R u93 Z1528 93),Z5063,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3538,Z7677,(R u1 Z195 1)⟩,⟨Z1137,Z4510,Z1137,Z1137⟩,⟨Z1752,Z5525,Z1752,Z1752⟩,⟨(R u113 Z2520 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z497,Z3739,Z497,Z497⟩,⟨(R u93 Z1293 93),(R (R Z4761 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1930,(R Z5849 u120 120),Z1930,Z1930⟩,⟨(R u62 Z2751 62),Z6826,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z3995 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1408,(R (R Z4862 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2115 109),Z6148,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z7232,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,Z7552,(R u1 Z40 1)⟩,⟨(R u20 Z996 20),Z4219,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u93 Z1580 93),Z5150,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z6458,Z2382,Z2382⟩⟩,⟨⟨Z283,Z3589,(R (R Z7713 u44 44) u108 108),Z283⟩,⟨Z1160,Z4567,Z1160,Z1160⟩,⟨(R u103 Z1796 103),(R Z5604 u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z518,Z3810,Z518,Z518⟩,⟨Z1332,(R (R Z4783 u8 8) u72 72),Z1332,Z1332⟩,⟨Z1961,Z5998,Z1961,Z1961⟩,⟨(R u103 Z2829 103),(R (R Z6866 u44 44) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z722,(R (R Z4016 u8 8) u72 72),Z722,Z722⟩,⟨(R Z1436 u60 60),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2180,(R (R Z6208 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u124 Z3035 124),Z7308,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,Z7591,(R u1 Z89 1)⟩,⟨(R u29 Z1051 29),Z4331,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1637,(R Z5254 u120 120),Z1637,Z1637⟩,⟨(R u109 Z2424 109),Z6490,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z340,Z3644,(R (R Z7751 u44 44) u108 108),Z340⟩,⟨Z1190,(R Z4679 u120 120),Z1190,Z1190⟩,⟨Z1831,Z5663,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z6676,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z550,Z3856,Z550,Z550⟩,⟨Z1357,(R (R Z4817 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u103 Z2008 103),Z6050,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2851,Z6996,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4047 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1475 29),Z4956,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2231,Z6286,Z2231,Z2231⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7352,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3470,Z7637,(R u65 Z128 65)⟩,⟨Z1114,Z4398,Z1114,Z1114⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5439 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2498 49),Z6534,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z455,Z3694,Z7808,Z455⟩,⟨(R u20 Z1212 20),(R (R Z4740 u8 8) u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1865 u108 108),(R Z5734 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),Z6801,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z571 16),Z3885,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1386,(R (R Z4839 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2041,Z6086,Z2041,Z2041⟩,⟨(R u113 Z2927 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z901,Z4102,Z901,Z901⟩,⟨(R u93 Z1496 93),(R Z5008 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6388,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u61 61),Z7498,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3284,Z7528,(R u65 Z26 65)⟩,⟨Z981,(R Z4174 u120 120),Z981,Z981⟩,⟨(R u93 Z1534 93),Z5093,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6434,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3564,Z7686,(R u65 Z232 65)⟩,⟨Z1143,Z4527,Z1143,Z1143⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6586,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,⟨Z1309,(R (R Z4767 u8 8) u72 72),Z1309,Z1309⟩,⟨Z1937,Z5964,Z1937,Z1937⟩,⟨(R (R Z2782 u120 120) u126 126),Z6834,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4000 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1412,(R (R Z4869 u8 8) u72 72),Z1412,Z1412⟩,⟨(R u109 Z2128 109),Z6178,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3012,Z7242,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z7560,(R u65 Z62 65)⟩,⟨(R u20 Z1000 20),Z4234,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1590 93),(R Z5174 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),(R (R Z6468 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3596,Z7718,Z293⟩,⟨Z1170,Z4603,Z1170,Z1170⟩,⟨Z1800,(R Z5621 u120 120),Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R (R Z6642 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,⟨Z1341,(R (R Z4802 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1967,Z6006,Z1967,Z1967⟩,⟨(R u103 Z2833 103),(R (R Z6910 u44 44) u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z750,(R (R Z4025 u8 8) u72 72),Z750,Z750⟩,⟨Z1445,Z4907,Z1445,Z1445⟩,⟨(R Z2185 u108 108),Z6226,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7325 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3401,Z7606,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4336,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1645,(R Z5264 u120 120),Z1645,Z1645⟩,⟨(R Z2456 u44 44),Z6500,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨(R u103 Z344 103),Z3651,Z7771,(R u103 Z344 103)⟩,⟨Z1196,(R Z4694 u120 120),Z1196,Z1196⟩,⟨(R Z1840 u44 44),Z5671,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2612 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,⟨Z1362,(R (R (R Z4822 u8 8) u72 72) u120 120),Z1362,Z1362⟩,⟨(R u103 Z2013 103),Z6058,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2856,(R (R Z7016 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u16 Z796 16),Z4055,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1484 93),Z4972,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2238 u108 108),Z6358,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7370 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3495,(R (R Z7645 u44 44) u108 108),Z141⟩,⟨Z1119,Z4422,Z1119,Z1119⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z6541 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3713,(R (R Z7821 u44 44) u108 108),Z471⟩,⟨Z1229,(R (R Z4745 u8 8) u72 72),Z1229,Z1229⟩,⟨(R Z1869 u108 108),(R Z5743 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z6806,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z579,(R (R Z3975 u8 8) u72 72),Z579,Z579⟩,⟨Z1391,(R (R Z4844 u8 8) u72 72),Z1391,Z1391⟩,⟨(R (R Z2052 u8 8) u39 39),Z6114,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2939 113),Z7177,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z930 u84 84),Z4123,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1500,(R Z5017 u120 120),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6402,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3246,(R (R Z7505 u44 44) u108 108),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u124 Z3309 124),Z7537,(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4198,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1556 29),(R Z5111 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6442,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z255,Z3570,Z7694,Z255⟩,⟨Z1147,Z4536,Z1147,Z1147⟩,⟨Z1761,Z5571,Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z505,Z3771,Z505,Z505⟩,⟨Z1317,(R (R Z4772 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1946,Z5980,Z1946,Z1946⟩,⟨(R (R Z2786 u120 120) u126 126),Z6843,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4006 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1416,(R (R Z4875 u8 8) u72 72),Z1416,Z1416⟩,⟨(R Z2157 u44 44),Z6185,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3026 124),(R (R Z7258 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z7572,(R u65 Z66 65)⟩,⟨(R u20 Z1004 20),Z4250,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1594 93),Z5213,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6474,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,Z7731,(R Z297 u72 72)⟩,⟨Z1175,Z4620,Z1175,Z1175⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R (R Z6650 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,⟨Z1347,(R (R Z4807 u8 8) u72 72),Z1347,Z1347⟩,⟨Z1972,Z6014,Z1972,Z1972⟩,⟨Z2843,(R (R Z6952 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4030 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1452 124),Z4912,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2189,Z6250,Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R (R Z7336 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R (R Z7616 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z1091,(R Z4354 u120 120),Z1091,Z1091⟩,⟨Z1654,Z5297,Z1654,Z1654⟩,⟨(R (R Z2483 u80 80) u108 108),Z6510,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z406,Z3671,(R (R Z7779 u44 44) u108 108),Z406⟩,⟨Z1200,(R Z4718 u120 120),Z1200,Z1200⟩,⟨Z1848,Z5697,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6768,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,Z3877,Z562,Z562⟩,⟨Z1370,(R (R Z4828 u8 8) u72 72),Z1370,Z1370⟩,⟨(R u103 Z2022 103),Z6068,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2861,Z7030,Z2861,Z2861⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4071,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1488 93),Z4982,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7382 u44 44) u108 108),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩⟩,⟨⟨⟨Z182,Z3505,(R (R Z7660 u44 44) u108 108),Z182⟩,⟨Z1124,Z4450,Z1124,Z1124⟩,⟨Z1730,Z5475,Z1730,Z1730⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z478,Z3719,(R (R Z7825 u44 44) u108 108),Z478⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4751 u8 8) u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u45 Z1880 45),Z5778,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2731,Z6812,Z2731,Z2731⟩⟩,⟨⟨Z599,(R (R Z3980 u8 8) u72 72),Z599,Z599⟩,⟨Z1396,(R (R Z4850 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u103 Z2058 103),Z6124,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u62 Z2953 62),Z7203,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z934,Z4134,Z934,Z934⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5028,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z7510,Z3261,Z3261⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39992 ok39992)
