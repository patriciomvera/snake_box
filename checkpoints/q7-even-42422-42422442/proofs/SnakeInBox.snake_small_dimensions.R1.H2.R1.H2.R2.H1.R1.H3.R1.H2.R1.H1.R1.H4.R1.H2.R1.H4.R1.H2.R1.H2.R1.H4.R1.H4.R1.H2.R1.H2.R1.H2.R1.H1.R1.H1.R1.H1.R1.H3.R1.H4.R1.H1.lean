import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s23739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652339056726) (lf 57349) (lf 57349)) (node (lf 7046766629) (lf 1130534359360454692) (lf 7046766629) (lf 7046766629)) (lf 48933703852101) (lf 62129856913489)) (node (node (lf 110512261111943) (lf 100066832859176) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 138003205521488) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 134154915709076) (lf 3187075)) (node (node (lf 12147957909) (lf 1130533257969762312) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925142) (lf 6051207677487115059220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587295) (lf 3195205)) (node (node (lf 1302683) (lf 1130511268542185492) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 17181884534) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 105563317338136))) (node (node (node (lf 4630585349) (lf 7379517368183718068248) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1130534359494672422) (lf 128104447385737) (lf 128104447385737)) (lf 128107668906181) (lf 16577896691)) (node (node (lf 11476787339) (lf 117659287601196) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158069854226) (lf 1130533264412213352) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 135804116066455) (lf 3195149)) (node (node (lf 87421443301511) (lf 882790748511567884) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 9002749780780306956310) (lf 106115288719513) (lf 106115288719513)) (lf 1925349) (lf 3490135)) (node (node (lf 999903581552459926) (lf 1130511268676403222) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 9076843009546522525732) (lf 12819226783) (lf 12819226783)) (lf 132506789159081) (lf 109961766567966))) (node (node (node (lf 13221798021) (lf 100066027552796) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1130537659237564472) (lf 1417261) (lf 1417261)) (lf 14966907023) (lf 140204310421687)) (node (node (lf 9961448981879698046982) (lf 117659958689846) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 107761266884616) (lf 101716973625493) (lf 101716973625493)) (lf 14564384921) (lf 3408159)) (node (node (lf 7896026205551422750854) (lf 1130538755796418572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 127554489745446) (lf 1548443) (lf 1548443)) (lf 6778560549) (lf 3211625)) (node (node (lf 1026915284316102788) (lf 12349300792) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1459221259681832964) (lf 16175177963) (lf 100067101294636))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763625100) (lf 1130538759554515012) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16309215443) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 1130484879457419272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 8560027917512914272268) (lf 65424633159703) (lf 65424633159703)) (lf 761885) (lf 3244337)) (node (node (lf 119307280507017) (lf 1130531059349127182) (lf 119307280507017) (lf 119307280507017)) (node (lf 532541) (lf 127556637229126) (lf 532541) (lf 532541)) (lf 7047274535) (lf 3449251)) (node (node (lf 1035923583082487942) (lf 16846323828) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13490512007) (lf 132507192090799) (lf 131953475846196)))) (node (node (node (node (lf 1161938600137375748) (lf 2080894) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825541129) (lf 882796796832153638) (lf 3825541129) (lf 3825541129)) (lf 48933166948361) (lf 7584194665)) (node (node (lf 110512261243017) (lf 8855401018067335692328) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362461225) (lf 130852286480464) (lf 4362461225) (lf 4362461225)) (lf 65426915254343) (lf 3260675)) (node (node (lf 12147925125) (lf 140747891343368) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 7305649324896429572116) (lf 1515577) (lf 1515577)) (lf 1585320401457348696) (lf 3342661)) (node (node (lf 10478164998020038606868) (lf 1130531059751780372) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 8560036937906308562980) (lf 4228309023) (lf 4228309023)) (lf 57731139051561) (lf 139648178307096))) (node (node (node (lf 2483200005) (lf 9371810764144247308312) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1130538757541249062) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1044953874296258756) (lf 9224480056519836713138)) (node (node (lf 1206988890263601156) (lf 100067235512366) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12282388627) (lf 1130534364192292972) (lf 12282388627) (lf 12282388627)) (lf 9076770979996205891734) (lf 3244303)) (node (node (lf 118207768879239) (lf 85221547048972) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973658265) (lf 107763145932836) (lf 101716973658265) (lf 101716973658265)) (lf 1990891) (lf 3359067)) (node (node (lf 10773132750418941878276) (lf 1130522263792844822) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1441187619047702584) (lf 1153049059096592422) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1049465172316979368) (lf 139648580960286))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (node (lf 7315234829) (lf 107762542051396) (lf 7315234829) (lf 7315234829)) (lf 14899789966) (lf 140204310192311)) (node (node (lf 10671480971) (lf 109964048269376) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 127552476479496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14564270233) (lf 3227941)) (node (node (lf 48929945346069) (lf 10403037198) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 118759604551736) (lf 1564827) (lf 1564827)) (lf 15638241445) (lf 3342697)) (node (node (lf 10846928735012546469894) (lf 13288824902) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 13490495621) (lf 132507057823917) (lf 1409068))) (node (node (node (lf 13355901063) (lf 9371909846634584522782) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 1130522267014070342) (lf 7449468943) (lf 7449468943)) (lf 16443449555) (lf 9445881521099733975230)) (node (node (lf 10182836929063844724740) (lf 738675560167014408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 118756785979406) (lf 101717107957911) (lf 101717107957911)) (lf 6510338079) (lf 3178809)) (node (node (lf 119309428007061) (lf 1098963530759962638) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094009373) (lf 15570108496) (lf 4094009373) (lf 4094009373)) (lf 7986798663) (lf 3391869)) (node (node (lf 2751782949) (lf 2097307) (lf 2751782949) (lf 2751782949)) (lf 1035945575462789254) (lf 140203907735727) (lf 131953610063926)))) (node (node (node (node (lf 1138823) (lf 86871619387416) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 91269867634726) (lf 101716168335525) (lf 101716168335525)) (lf 57729796874249) (lf 141303419363565)) (node (node (lf 7379454317793297612932) (lf 8855220876281263800364) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583834157) (lf 17181925456) (lf 7583834157) (lf 7583834157)) (lf 65426780905495) (lf 3514795)) (node (node (lf 30238650343447) (lf 10403020812) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 135249997512726) (lf 35737953558553) (lf 35737953558553)) (lf 17181712606) (lf 3260743)) (node (node (lf 103364630364300) (lf 1130537656821645332) (lf 103364630364300) (lf 103364630364300)) (node (lf 8523341855) (lf 7969822192339821985828) (lf 8523341855) (lf 8523341855)) (lf 13282128667113555558440) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 117657945423896) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 101165472284728) (lf 1400875) (lf 1400875)) (lf 1044953874296242312) (lf 16443662517)) (node (node (lf 11610988683) (lf 139649654702126) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 1108016360619688046) (lf 31339638464533) (lf 31339638464533)) (lf 53332287348809) (lf 3162391)) (node (node (lf 100615985488007) (lf 1044920335097200652) (lf 100615985488007) (lf 100615985488007)) (node (lf 833265998702641304) (lf 127554355527716) (lf 833265998702641304) (lf 833265998702641304)) (lf 7852597349) (lf 3408225)) (node (node (lf 99517413531813) (lf 1130534358420930582) (lf 99517413531813) (lf 99517413531813)) (lf 1153027620231151800) (lf 16040960235) (lf 100066832859176))) (node (node (node (lf 4764852231) (lf 9371702681051725103134) (lf 4764852231) (lf 4764852231)) (node (lf 103915460010125) (lf 1044942876092203076) (lf 103915460010125) (lf 103915460010125)) (lf 62128917192777) (lf 1112522164304265398)) (node (node (lf 11745222791) (lf 9372026958916594040896) (lf 11745222791) (lf 11745222791)) (node (lf 9002857884217955877012) (lf 7969741112153366380552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827027) (lf 3162407)) (node (node (lf 31337759285257) (lf 1130504671069667342) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 108864805060676) (lf 2056371) (lf 2056371)) (lf 16443547845) (lf 3309935)) (node (node (lf 10847144912193109417990) (lf 14496784472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 1630279) (lf 1957999) (lf 105564793733166))) (node (node (node (lf 9740061028098481635332) (lf 7084324435803647606824) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384971407) (lf 1071965573368102982) (lf 131403384971407) (lf 131403384971407)) (lf 16443449541) (lf 141304358904001)) (node (node (lf 99516339626131) (lf 1130504670667014152) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 7231862345302922264590) (lf 101717107859607) (lf 101717107859607)) (lf 15101321431) (lf 3506491)) (node (node (lf 972878684850667668) (lf 1130485979774369812) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 130856380121176) (lf 12953559213) (lf 12953559213)) (lf 16577798375) (lf 3383707)) (node (node (lf 3825541159) (lf 1130504672546062372) (lf 3825541159) (lf 3825541159)) (lf 57729259987013) (lf 17114718439) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 1044926383417786406) (lf 128105521160359) (lf 128105521160359)) (lf 110514274869385) (lf 140753663541484)) (node (node (lf 1006739467) (lf 9371765739143089799212) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667130408) (lf 1071975468972752984) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 122610110881991) (lf 3227913)) (node (node (lf 47832447049751) (lf 747682759690207244) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 7231862349700968775702) (lf 106115288719541) (lf 106115288719541)) (lf 876647) (lf 3178833)) (node (node (lf 10551960982613777399830) (lf 747682760361295894) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 8560181053094384680996) (lf 17114341567) (lf 17114341567)) (lf 132506789404841) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 86871887822876) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 1130531062167699512) (lf 15772000427) (lf 15772000427)) (lf 1605772) (lf 69826975260759)) (node (node (lf 11611119757) (lf 105565330604086) (lf 11611119757) (lf 11611119757)) (node (lf 93089501971846011145191444) (lf 140754334695542) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1549287205854838808) (lf 3375389)) (node (node (lf 7895918115861830975622) (lf 1130534357749841932) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 135250937036836) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7315693637) (lf 3539297)) (node (node (lf 125906229469349) (lf 11007123492) (lf 125906229469349) (lf 125906229469349)) (lf 140750441906360) (lf 1941613) (lf 1376296))) (node (node (node (lf 9597689991) (lf 7379517371482252951582) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 1130534361507938372) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1728595) (lf 2056435)) (node (node (lf 82814444134824463330082835) (lf 139651399532616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 90169349013516) (lf 34638441930791) (lf 34638441930791)) (lf 1728667) (lf 3309863)) (node (node (lf 10330573028832560988180) (lf 85221681266702) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150015983770) (lf 135253084520516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892455) (lf 3342709)) (node (node (lf 100617059360903) (lf 15838961772) (lf 100617059360903) (lf 100617059360903)) (lf 12027736550504451858438) (lf 13503584177088541573166) (lf 1425454))) (node (node (node (lf 9740205152083657170950) (lf 9371729708147047514152) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 855780147877691534) (lf 1130538759688732742) (lf 855780147877691534) (lf 855780147877691534)) (lf 134154915823812) (lf 141304291655872)) (node (node (lf 99516339658901) (lf 85221278613512) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505322663) (lf 8781388847497343172622) (lf 135802505322663) (lf 135802505322663)) (lf 17114587351) (lf 3440961)) (node (node (lf 237595) (lf 747682760227078164) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 17181769832) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 92369177608216)) (node (node (lf 57728185999399) (lf 1044925283906158628) (lf 57728185999399) (lf 57728185999399)) (lf 44535120453641) (lf 9372026984762366017710) (lf 131954818023496))))) (node (node (node (node (node (lf 90117) (lf 1835104) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 1130537657895387172) (lf 31338833158153) (lf 31338833158153)) (lf 57729796874309) (lf 7584211049)) (node (node (lf 92919001325701) (lf 7896107275837910876200) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154485289) (lf 127553751547984) (lf 3154485289) (lf 3154485289)) (lf 1761367) (lf 3195139)) (node (node (lf 99516339626117) (lf 1130534357481406472) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 90169885884436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3227973)) (node (node (lf 1269907) (lf 1130512368053829652) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 6789149506826970382372) (lf 4362592287) (lf 4362592287)) (lf 9076870068535266164902) (lf 109961363914776))) (node (node (node (lf 1409392645) (lf 100065759117336) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1098969578946330662) (lf 128105521160329) (lf 128105521160329)) (lf 119310502109321) (lf 16443662547)) (node (node (lf 765696608578928779) (lf 98967723868206) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12282405043) (lf 1071984265065775208) (lf 12282405043) (lf 12282405043)) (lf 9076798002144061571270) (lf 3244301)) (node (node (lf 100615985504407) (lf 1130511268005314572) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107875993) (lf 9076536757075279380502) (lf 101717107875993) (lf 101717107875993)) (lf 1990885) (lf 3178841)) (node (node (lf 999903581552459918) (lf 891797948437413910) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 1153049058962374692) (lf 17114325167) (lf 17114325167)) (lf 1080992019110461640) (lf 117658348077086))) (node (node (node (lf 1105927) (lf 9371765730346996776988) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 1130538758749208632) (lf 59926403964941) (lf 59926403964941)) (lf 16040648847) (lf 135805995245751)) (node (node (lf 1215997189164187654) (lf 9371909859828724056118) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025317) (lf 108860778528776) (lf 134702591025317) (lf 134702591025317)) (lf 119311441666201) (lf 3490079)) (node (node (lf 1253401) (lf 140747891376140) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 130853024677926) (lf 2056381) (lf 2056381)) (lf 15906709733) (lf 3228009)) (node (node (lf 1026919682362613892) (lf 16845832248) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1459221259681832964) (lf 132507057873069) (lf 105564659515436))) (node (node (node (lf 11208351879) (lf 7896107270340352737310) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 108862053679174) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 1720444884563509310)) (node (node (lf 1220629) (lf 1130485978969063432) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 6051198666989325418510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1826911) (lf 3277107)) (node (node (lf 119309428007063) (lf 1130533258372415502) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 135253218738246) (lf 4094074925) (lf 4094074925)) (lf 7986864231) (lf 3187075)) (node (node (lf 1035927981128999046) (lf 16509747227) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 127008023060679) (lf 16175194343) (lf 1474612)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 1130511269750145062) (lf 7046897705) (lf 7046897705)) (lf 57729259970569) (lf 7584194641)) (node (node (lf 756688309476966532) (lf 117659019165736) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583686697) (lf 138004682096720) (lf 7583686697) (lf 7583686697)) (lf 48934106488855) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 698136016963354636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 90170020102166) (lf 35737953558581) (lf 35737953558581)) (lf 1585320401457348688) (lf 3162439)) (node (node (lf 10478164998020038606860) (lf 1130533258775068692) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 9076545771971115532324) (lf 8523341879) (lf 8523341879)) (lf 13282160193960349040712) (lf 86871887822876))) (node (node (node (lf 4630683653) (lf 7896107267041817853976) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 882806692436803640) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 972888033719779464) (lf 2007157)) (node (node (lf 9887652997285959254020) (lf 105564793733166) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 1130537662727225452) (lf 16308920467) (lf 16308920467)) (lf 9076798002144061472918) (lf 3490067)) (node (node (lf 118209782161559) (lf 137998105182220) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288604825) (lf 108862657576996) (lf 106115288604825) (lf 106115288604825)) (lf 133056612319460) (lf 3391835)) (node (node (lf 10773348927599370633253) (lf 1044920335768289302) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 141300197744825) (lf 1080992019110232232) (lf 94569274638376))) (node (node (node (lf 4764803079) (lf 139648446742556) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 138001863278660) (lf 95119232770189) (lf 95119232770189)) (lf 15973531790) (lf 1144050111280365782)) (node (node (lf 11745222795) (lf 9371846814931498893376) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 135249057988616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008925627905540248) (lf 3260709)) (node (node (lf 31337759301641) (lf 16845488142) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 127555697705016) (lf 2056383) (lf 2056383)) (lf 16443613413) (lf 3309933)) (node (node (lf 10847144912193109426215) (lf 16845946950) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 125907571875973) (lf 16175177901) (lf 139649520484396))) (node (node (node (lf 13356032135) (lf 131951999451166) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 1044943975603830854) (lf 61026049777679) (lf 61026049777679)) (lf 14564352149) (lf 9445881521099197104318)) (node (node (lf 86321931657363) (lf 1130493675550572552) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669491) (lf 135249460641806) (lf 135802102669491) (lf 135802102669491)) (lf 8523604055) (lf 3211577)) (node (node (lf 119309428007049) (lf 1130537656418992142) (lf 119309428007049) (lf 119309428007049)) (node (lf 499757) (lf 16509747280) (lf 499757) (lf 499757)) (lf 7986798631) (lf 3416479)) (node (node (lf 31338833174565) (lf 2097403) (lf 31338833174565) (lf 31338833174565)) (lf 1646665) (lf 16175194287) (lf 1490998)))) (node (node (node (node (lf 1204359) (lf 7379454317788934766616) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 137999850012710) (lf 92919941079177) (lf 92919941079177)) (lf 57730333745161) (lf 141303419363561)) (node (node (lf 900812294652502150) (lf 95669054717996) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583834153) (lf 1044953871208480856) (lf 7583834153) (lf 7583834153)) (lf 103366625961301253300994070) (lf 3547567)) (node (node (lf 47830836387863) (lf 16845471756) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 17181098006) (lf 35737953542169) (lf 35737953542169)) (lf 843877) (lf 3293511)) (node (node (lf 846763051944411276) (lf 1130538756333289492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 8560118002699601379364) (lf 12953575607) (lf 12953575607)) (lf 13282160193960348811304) (lf 117658213859356))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (node (lf 3154485291) (lf 138001057972280) (lf 3154485291) (lf 3154485291)) (lf 181426532737034) (lf 16443547829)) (node (node (lf 95118293049477) (lf 7896026217641687826484) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864357) (lf 1130538762373087342) (lf 64325255864357) (lf 64325255864357)) (lf 53332287348761) (lf 3277079)) (node (node (lf 118208171532423) (lf 1130531059214909452) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845495894168) (lf 129753378816036) (lf 864792845495894168) (lf 864792845495894168)) (lf 7047258181) (lf 3440993)) (node (node (lf 95119098552453) (lf 1130537656955863062) (lf 95119098552453) (lf 95119098552453)) (lf 1153027620231151800) (lf 15906726059) (lf 105564391079976))) (node (node (node (lf 2617434119) (lf 7379472335485979164702) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 1130531062973005892) (lf 130304812884133) (lf 130304812884133)) (lf 184725470322760) (lf 1144050110474928310)) (node (node (lf 11745353871) (lf 139650862661696) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 8560036922513145774088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056415) (lf 3211559)) (node (node (lf 48929945329673) (lf 882790748645785614) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 13153992772) (lf 1400987) (lf 1400987)) (lf 16443547813) (lf 3342703)) (node (node (lf 100617059377319) (lf 16846094424) (lf 100617059377319) (lf 100617059377319)) (lf 1468229559387750471) (lf 69826438324271) (lf 109962840309806))) (node (node (node (lf 9740205143286557491204) (lf 7379472340983537303592) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015105872015) (lf 1130534361642156102) (lf 105015105872015) (lf 105015105872015)) (lf 14564237461) (lf 141303419248833)) (node (node (lf 10537312403) (lf 882790748243132424) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 7305649321597894688782) (lf 135802102669479) (lf 135802102669479)) (lf 1843423) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 10403086356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559197) (lf 135254426697816) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 3408255)) (node (node (lf 2751782921) (lf 882795697320525860) (lf 2751782921) (lf 2751782921)) (lf 40136939708425) (lf 140203773452463) (lf 139650862661696)))) (node (node (node (node (lf 872488965) (lf 9371720692151699734552) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 1130531060959739942) (lf 128104447402121) (lf 128104447402121)) (lf 128107668906183) (lf 140753663541480)) (node (node (lf 5033287691) (lf 105564659515436) (lf 5033287691) (lf 5033287691)) (node (lf 1369155863667114024) (lf 1130534362850115672) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 135804250415303) (lf 3293449)) (node (node (lf 84023517546404981246148614) (lf 1130494775330652172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 7305649325995941199894) (lf 101717107974313) (lf 101717107974313)) (lf 942183) (lf 3211601)) (node (node (lf 10551960982613777399822) (lf 1130494776001740822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 8560262117887677497380) (lf 12819292335) (lf 12819292335)) (lf 128108608430249) (lf 94568603549726))) (node (node (node (lf 13221601413) (lf 92369446043676) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 1130533261190987832) (lf 11745452171) (lf 11745452171)) (lf 15839297676) (lf 69826975031351)) (node (node (lf 774704907278172292) (lf 7896107283534492270646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740197) (lf 90169080578056) (lf 101716973740197) (lf 101716973740197)) (lf 1549291054346862616) (lf 3391773)) (node (node (lf 7896026205551489900690) (lf 1098963530625744908) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 17181212708) (lf 1564861) (lf 1564861)) (lf 7315693605) (lf 3228003)) (node (node (lf 99517413499013) (lf 16845668388) (lf 99517413499013) (lf 99517413499013)) (lf 1613893) (lf 7584194605) (lf 139649252048936))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 1098986071620747332) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1761491) (lf 2056427)) (node (node (lf 10134659219) (lf 131955757547606) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 118756651761676) (lf 31339772698647) (lf 31339772698647)) (lf 137453853360282) (lf 3326247)) (node (node (lf 84122774184073) (lf 137998239399950) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 17181474884) (lf 4362575925) (lf 4362575925)) (lf 7449944167) (lf 3252619)) (node (node (lf 127005338427527) (lf 16846258284) (lf 127005338427527) (lf 127005338427527)) (lf 1468229559387742214) (lf 13503584177088541540398) (lf 139649654702126))) (node (node (node (lf 9740205152083657170948) (lf 7379508369780556333096) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176664260774) (lf 140750777180230) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 118761350267028) (lf 1157564758318907584)) (node (node (lf 10537345173) (lf 137997836746760) (lf 10537345173) (lf 10537345173)) (node (lf 135801968320663) (lf 9076536752677232869390) (lf 135801968320663) (lf 135801968320663)) (lf 14967038111) (lf 3506497)) (node (node (lf 253979) (lf 1130494775867523092) (lf 253979) (lf 253979)) (node (lf 864795044384964764) (lf 135255768875116) (lf 864795044384964764) (lf 864795044384964764)) (lf 16040911015) (lf 94568200896536)) (node (node (lf 57727112241161) (lf 1130531060825522212) (lf 57727112241161) (lf 57727112241161)) (lf 57730333745223) (lf 1974385) (lf 1638472))))) (node (node (node (node (node (lf 90119) (lf 1966192) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 140748495478820) (lf 57728185999397) (lf 57728185999397)) (lf 44535120437257) (lf 7584211025)) (node (node (lf 110511187370117) (lf 8855337967672552390696) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362461229) (lf 138004279394384) (lf 4362461229) (lf 4362461229)) (lf 48934106587207) (lf 3219847)) (node (node (lf 10537312389) (lf 1130537656016338952) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 135249863294996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018385) (lf 3260741)) (node (node (lf 1269899) (lf 85222083919892) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 7305658340891777351716) (lf 8523358271) (lf 8523358271)) (lf 1908841) (lf 131951596797976))) (node (node (node (lf 2483134469) (lf 9371765728147973521432) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1130537658029604902) (lf 828755251310133384) (lf 828755251310133384)) (lf 128106595131529) (lf 16577880275)) (node (node (lf 1155085) (lf 7379517380278345973806) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1130534363923857512) (lf 12148170899) (lf 12148170899)) (lf 8191327264458147414166) (lf 3162383)) (node (node (lf 118208171548823) (lf 891797947766325260) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703145) (lf 91270471270436) (lf 106115288703145) (lf 106115288703145)) (lf 1925351) (lf 3211609)) (node (node (lf 8191210140077751713934) (lf 1130512368188047382) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8560118003799113007142) (lf 17114325151) (lf 17114325151)) (lf 1080992019110461608) (lf 131951999451166))) (node (node (node (lf 1006706695) (lf 105563585773596) (lf 1006706695) (lf 1006706695)) (node (lf 3020201997) (lf 891820488761327684) (lf 3020201997) (lf 3020201997)) (lf 16040845455) (lf 140204310323415)) (node (node (lf 1215997190170861574) (lf 131953610063926) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702591025301) (lf 9127460872) (lf 134702591025301) (lf 134702591025301)) (lf 15101272265) (lf 3178789)) (node (node (lf 13745439023113) (lf 698140415144149006) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 135251071254566) (lf 1564851) (lf 1564851)) (lf 16443580645) (lf 3260777)) (node (node (lf 1026919682631049348) (lf 13154607172) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1646789) (lf 15906726061) (lf 109962706092076))) (node (node (node (lf 13355835527) (lf 109961766567966) (lf 13355835527) (lf 13355835527)) (node (lf 3154436111) (lf 138001997496390) (lf 3154436111) (lf 3154436111)) (lf 16309182611) (lf 1720444884026638398)) (node (node (lf 29139004497941) (lf 10402988040) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 6051207674188580175886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510338135) (lf 3391797)) (node (node (lf 101715094446217) (lf 1071941932995690510) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 17181491270) (lf 4094074909) (lf 4094074909)) (lf 7449927751) (lf 3219847)) (node (node (lf 1035927981531652230) (lf 16510050422) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15503909063) (lf 132507192058031) (lf 139650057355316)))) (node (node (node (node (lf 1138821) (lf 9371648634557661675544) (lf 1138821) (lf 1138821)) (node (lf 7046766601) (lf 891803996086911014) (lf 7046766601) (lf 7046766601)) (lf 57730333810761) (lf 7584161873)) (node (node (lf 900803497552822404) (lf 131952670539816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583834159) (lf 138005084799056) (lf 7583834159) (lf 7583834159)) (lf 65426915254295) (lf 3416479)) (node (node (lf 1237015) (lf 698139315498287116) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 108861718052886) (lf 31339772813337) (lf 31339772813337)) (lf 141302345490649) (lf 3211591)) (node (node (lf 86321998758028) (lf 1071941933398343700) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228243487) (lf 1153012775078117412) (lf 4228243487) (lf 4228243487)) (lf 13282160193960349040680) (lf 94568469331996))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 1130511270958104632) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1044945627757707400) (lf 7852679221)) (node (node (lf 95118293049483) (lf 109962840309806) (lf 95118293049483) (lf 95118293049483)) (node (lf 1089971177462849682) (lf 1099009161364930670) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 9076798001593970114710) (lf 3195157)) (node (node (lf 100615985488019) (lf 972862741059141644) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992488) (lf 11006509092) (lf 864792845495992488) (lf 864792845495992488)) (lf 1876069) (lf 3318163)) (node (node (lf 10773348923201055662084) (lf 1130531059885998102) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 141300197728441) (lf 1080992018976014504) (lf 95668786282536))) (node (node (node (lf 1543626759) (lf 7379454321087469649950) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 972885282054144068) (lf 130303739125925) (lf 130303739125925)) (lf 15973728398) (lf 1144050111280365750)) (node (node (lf 96217938911367) (lf 117660629778496) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759956) (lf 17180983304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 761939) (lf 3309861)) (node (node (lf 48929945346057) (lf 747682759824424974) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 135252279214136) (lf 1466539) (lf 1466539)) (lf 15906676933) (lf 3244399)) (node (node (lf 10847144907794660253702) (lf 1269840) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1876165) (lf 15906676909) (lf 98967723868206))) (node (node (node (lf 1122313) (lf 139648580960286) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1130531063107223622) (lf 96218744414351) (lf 96218744414351)) (lf 16443400389) (lf 9408965512754617893054)) (node (node (lf 99516071190675) (lf 747682759421771784) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 6125057700878335901710) (lf 105015777091751) (lf 105015777091751)) (lf 6376054815) (lf 3359035)) (node (node (lf 828746454143238280) (lf 1107970730014720014) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 127557845188696) (lf 499741) (lf 499741)) (lf 6912794663) (lf 3506557)) (node (node (lf 22542605918217) (lf 747687708499165220) (lf 22542605918217) (lf 22542605918217)) (lf 44535120453701) (lf 17114718443) (lf 139650191573046)))) (node (node (node (node (lf 1204363) (lf 7895963151853741735960) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 972868789379727398) (lf 128104447402149) (lf 128104447402149)) (lf 119310502125765) (lf 141303419347177)) (node (node (lf 900812294652502148) (lf 98967589650476) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11216124835161132335144) (lf 1130531064315183192) (lf 11216124835161132335144) (lf 11216124835161132335144)) (lf 103367511432038939215151126) (lf 3178761)) (node (node (lf 47832447000599) (lf 738675560435449868) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953443865) (lf 6125057705276382412822) (lf 35737953443865) (lf 35737953443865)) (lf 876645) (lf 3342663)) (node (node (lf 1302559) (lf 10403102742) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9076626836764408348708) (lf 12953575599) (lf 12953575599)) (lf 13282160193960214593576) (lf 131951865233436))) (node (node (node (lf 13221568645) (lf 139648178307096) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 1130522266074546232) (lf 11745468587) (lf 11745468587)) (lf 15906414733) (lf 134706416615604)) (node (node (lf 10537246853) (lf 100067638165556) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 140754334629998) (lf 64325255864341) (lf 64325255864341)) (lf 53332287234073) (lf 3326231)) (node (node (lf 118209782210711) (lf 1130533258238197772) (lf 118209782210711) (lf 118209782210711)) (node (lf 516157) (lf 130852890460196) (lf 516157) (lf 516157)) (lf 7047258149) (lf 3490145)) (node (node (lf 125905692598437) (lf 1130538756467507222) (lf 125905692598437) (lf 125905692598437)) (lf 140750441922748) (lf 16040943787) (lf 109962437656616))) (node (node (node (lf 4764917767) (lf 94568603549726) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 1130533261996294212) (lf 130303739076749) (lf 130303739076749)) (lf 184725470445649) (lf 9372058511608756486326)) (node (node (lf 783713206178758790) (lf 117661166649416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 8560262102494514708488) (lf 1499191) (lf 1499191)) (lf 1826971) (lf 3227943)) (node (node (lf 48932092846101) (lf 1130511268139532302) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 118760409858116) (lf 2056363) (lf 2056363)) (lf 15369543845) (lf 3195253)) (node (node (lf 96218610196615) (lf 15570526312) (lf 96218610196615) (lf 96218610196615)) (lf 1468220762355195910) (lf 69826438291503) (lf 117659421818926))) (node (node (node (lf 9740205152082650513412) (lf 6715398561528040243240) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458746023) (lf 1130537660177088582) (lf 131404458746023) (lf 131404458746023)) (lf 16443449493) (lf 141304291786976)) (node (node (lf 12147925139) (lf 1130511267736879112) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669463) (lf 7969732108252646506510) (lf 135802102669463) (lf 135802102669463)) (lf 17114603743) (lf 3375425)) (node (node (lf 972878684850667656) (lf 16845537300) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 17181638744) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 3441023)) (node (node (lf 7046766631) (lf 1130512369127571492) (lf 7046766631) (lf 7046766631)) (lf 48933703852103) (lf 16040911023) (lf 117661166649416)))) (node (node (node (node (lf 1409359877) (lf 6715398552731947221016) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 1130533259983028262) (lf 101716168319113) (lf 101716168319113)) (lf 119310502125705) (lf 140753663525096)) (node (node (lf 9597722763) (lf 109962706092076) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 1130537661385048152) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 3326217)) (node (node (lf 87421443301523) (lf 828747552983023628) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 8560027923010472411158) (lf 101717107974297) (lf 101717107974297)) (lf 1594336947366314084) (lf 3244369)) (node (node (lf 855771350710796430) (lf 1130504671606538262) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 8707908128071660404772) (lf 12819292319) (lf 12819292319)) (lf 132506789388489) (lf 95668115193886))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 1071957876786708536) (lf 15772016811) (lf 15772016811)) (lf 1933452) (lf 13798700558169410289718)) (node (node (lf 1171471) (lf 8855337975369133785142) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 91268592222216) (lf 134702591025331) (lf 134702591025331)) (lf 15101272279) (lf 3490077)) (node (node (lf 7896026202252887867526) (lf 1130537656284774412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 101166210285606) (lf 1548467) (lf 1548467)) (lf 7852564549) (lf 3260771)) (node (node (lf 125906229502117) (lf 11141341222) (lf 125906229502117) (lf 125906229502117)) (lf 178127595176005) (lf 7315693613) (lf 95669054717996))) (node (node (node (lf 11208302727) (lf 7379562407478526738462) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 1130537660042870852) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1990867) (lf 208914994659388)) (node (node (lf 12013723795) (lf 1130480481410842632) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 135249326424076) (lf 65424767508519) (lf 65424767508519)) (lf 794717) (lf 3178801)) (node (node (lf 101715094462613) (lf 1130522263255973902) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 13288210502) (lf 4362575917) (lf 4362575917)) (lf 7986815079) (lf 3277175)) (node (node (lf 819750800968704134) (lf 15973179502) (lf 819750800968704134) (lf 819750800968704134)) (lf 14430052551) (lf 140203907735787) (lf 100067638165556))) (node (node (node (lf 92919001325703) (lf 7379517376979811090472) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071952929991475342) (lf 140754334302278) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 134154915823764) (lf 141303352131776)) (node (node (lf 99516071190661) (lf 1130522262853320712) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1153011674090078222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2089183) (lf 3522881)) (node (node (lf 221203) (lf 1130504671472320532) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 135255903092846) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 95667712540696)) (node (node (lf 3825541157) (lf 1130533259848810532) (lf 3825541157) (lf 3825541157)) (lf 48933166964745) (lf 62129856946281) (lf 139651399532616))))) (node (node (node (node (node (lf 155655) (lf 139654083887216) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 1130504672680280102) (lf 57727112224777) (lf 57727112224777)) (lf 57730333745221) (lf 62129722695761)) (node (node (lf 110512261111941) (lf 109962437656616) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583686701) (lf 138004547862608) (lf 7583686701) (lf 7583686701)) (lf 48934106587159) (lf 3227907)) (node (node (lf 12147990677) (lf 1130538755527983112) (lf 12147990677) (lf 12147990677)) (node (lf 9076653868811560468630) (lf 17181081620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12986944728738600517712) (lf 3293509)) (node (node (lf 10478020865789331144716) (lf 1044920335634071572) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 7969741127546529169444) (lf 4228309039) (lf 4228309039)) (lf 62129454227529) (lf 1245208))) (node (node (node (lf 4630618117) (lf 105563317338136) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 1107976778201088038) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 128107668906121) (lf 16577880243)) (node (node (lf 1206980094170578948) (lf 7896026214343152943150) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16308936883) (lf 1130538761970434152) (lf 16308936883) (lf 16308936883)) (lf 9076798002144061571222) (lf 3211535)) (node (node (lf 100615582834823) (lf 1130512367516958732) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 101166076067876) (lf 106115288703129) (lf 106115288703129)) (lf 1990887) (lf 3277145)) (node (node (lf 1351717) (lf 85222218137622) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8560262118987189125158) (lf 1581121) (lf 1581121)) (lf 8855486620552901755048) (lf 1294366))) (node (node (node (lf 1543577607) (lf 109961632350236) (lf 1543577607) (lf 1543577607)) (node (lf 7315234853) (lf 1130512371275055172) (lf 7315234853) (lf 7315234853)) (lf 15973728454) (lf 140204310323383)) (node (node (lf 96217938911371) (lf 139650191573046) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322458773) (lf 118756383326216) (lf 134702322458773) (lf 134702322458773)) (lf 15101272217) (lf 3195173)) (node (node (lf 31337759301653) (lf 1130485979371716622) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 17181229094) (lf 1564843) (lf 1564843)) (lf 15638241477) (lf 3309929)) (node (node (lf 1368103) (lf 16845930564) (lf 1368103) (lf 1368103)) (lf 15369576645) (lf 16175177957) (lf 131952938975276))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (node (lf 7449468967) (lf 972886381565771846) (lf 7449468967) (lf 7449468967)) (lf 14564352197) (lf 141304358953199)) (node (node (lf 10182728842672787832836) (lf 16845438984) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 90169483231246) (lf 101717107957927) (lf 101717107957927)) (lf 8523620447) (lf 3424567)) (node (node (lf 119307280490633) (lf 1130534357884059662) (lf 119307280490633) (lf 119307280490633)) (node (lf 499765) (lf 14496235600) (lf 499765) (lf 499765)) (lf 7449927719) (lf 3375485)) (node (node (lf 1384489) (lf 16846340214) (lf 1384489) (lf 1384489)) (lf 14430036103) (lf 17114734831) (lf 109963377180726)))) (node (node (node (node (lf 1204357) (lf 7379409281792660979736) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 1130512369261789222) (lf 57728185999369) (lf 57728185999369)) (lf 48933703852041) (lf 132507192107241)) (node (node (lf 900812293645844612) (lf 9372026945722454507560) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362444841) (lf 138005219033168) (lf 4362444841) (lf 4362444841)) (lf 65426781003799) (lf 3449251)) (node (node (lf 17044108140563) (lf 1130484879725854732) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558569) (lf 118757322850326) (lf 35737953558569) (lf 35737953558569)) (lf 15101313240) (lf 3227975)) (node (node (lf 103364630364308) (lf 1130534358286712852) (lf 103364630364308) (lf 103364630364308)) (node (lf 8523341871) (lf 7305739405685070168100) (lf 8523341871) (lf 8523341871)) (lf 108807456308923179341512744) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 9371846792941266337816) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1130512370469748792) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1044953874296258696) (lf 1675403390463279156)) (node (node (lf 10537246859) (lf 117659421818926) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 1130537662861443182) (lf 1482805) (lf 1482805)) (lf 1777753) (lf 3277077)) (node (node (lf 118208171532435) (lf 1130522263121756172) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 118758262374436) (lf 864792845495992472) (lf 864792845495992472)) (lf 7315726437) (lf 3375457)) (node (node (lf 10773348927599102173188) (lf 1130533258909286422) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 106115624304824) (lf 7449976939) (lf 98967321215016))) (node (node (node (lf 2617368583) (lf 92369580261406) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 1130522266879852612) (lf 130303739125901) (lf 130303739125901)) (lf 130856783495310) (lf 1144050111280234678)) (node (node (lf 10671480967) (lf 9371909865326282195008) (lf 10671480967) (lf 10671480967)) (node (lf 9002839869819446395028) (lf 7969732104954111623176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12765570287955020955674) (lf 3326245)) (node (node (lf 48932092846103) (lf 1130494775464869902) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 17181376568) (lf 1466523) (lf 1466523)) (lf 15906676901) (lf 3285391)) (node (node (lf 10847144912192706764806) (lf 2056272) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1613957) (lf 1080994218402152620) (lf 100067235512366))) (node (node (node (lf 40134926082057) (lf 6420241649148895789096) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 1130533262130511942) (lf 131403384971431) (lf 131403384971431)) (lf 14161584277) (lf 141304358904033)) (node (node (lf 10268876947) (lf 1130494775062216712) (lf 10268876947) (lf 10268876947)) (node (lf 135802505339063) (lf 6789140487533087719438) (lf 135802505339063) (lf 135802505339063)) (lf 8523603999) (lf 3391803)) (node (node (lf 972861642219094152) (lf 1130538755930636302) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 129756868477016) (lf 12953559221) (lf 12953559221)) (lf 16040927463) (lf 3359103)) (node (node (lf 57727112241189) (lf 1130494776941264932) (lf 57727112241189) (lf 57727112241189)) (lf 48933166964805) (lf 140203773485231) (lf 131954281152576)))) (node (node (node (node (lf 80273610948740) (lf 92369177608216) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 1130522264866586662) (lf 101716168335497) (lf 101716168335497)) (lf 128106595147973) (lf 132507124990184)) (node (node (lf 1138699) (lf 100067101294636) (lf 1138699) (lf 1138699)) (node (lf 1369155862459154472) (lf 1130533263338471512) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 119311441748167) (lf 3211529)) (node (node (lf 30238650327059) (lf 1130493675819008012) (lf 30238650327059) (lf 30238650327059)) (node (lf 11511025036863824265240) (lf 6789140491931134230550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 942181) (lf 3244363)) (node (node (lf 10551960965571011592206) (lf 16845553686) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575583) (lf 7969885242734605287460) (lf 12953575583) (lf 12953575583)) (lf 132506789404873) (lf 1277980))) (node (node (node (lf 10000375941) (lf 7895918118056491204636) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 1044936279022436408) (lf 11611234443) (lf 11611234443)) (lf 1933508) (lf 2023543)) (node (node (lf 11610988677) (lf 109963242962996) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 1130538762775740532) (lf 64324987297813) (lf 64324987297813)) (lf 1549291054346977352) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 1071941932861472780) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 134151425392676) (lf 516147) (lf 516147)) (lf 7852630117) (lf 3514795)) (node (node (lf 99517145063557) (lf 11006148635) (lf 99517145063557) (lf 99517145063557)) (lf 140750441922744) (lf 1126030764565946538) (lf 131952670539816))) (node (node (node (lf 4765048839) (lf 6715398556030482104350) (lf 4765048839) (lf 4765048839)) (node (lf 846771849111306380) (lf 1071964473856475204) (lf 846771849111306380) (lf 846771849111306380)) (lf 1513271053890756680) (lf 2089211)) (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 6051207673089068548108) (lf 31339772796967) (lf 31339772796967)) (lf 2056403) (lf 3260711)) (node (node (lf 48932092846089) (lf 1130512367651176462) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 127556503011396) (lf 2056347) (lf 2056347)) (lf 9003074085041038983332) (lf 3277173)) (node (node (lf 127005338443943) (lf 16846225512) (lf 127005338443943) (lf 127005338443943)) (lf 1468229558448218118) (lf 13503521126143666995246) (lf 131953073193006))) (node (node (node (lf 79791760605869319544422404) (lf 8855220874082240544808) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384938639) (lf 1107994370387132486) (lf 131403384938639) (lf 131403384938639)) (lf 16443285653) (lf 141304291786944)) (node (node (lf 86321931657349) (lf 1130512367248523272) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 8560027918612425900046) (lf 135801968418983) (lf 135801968418983)) (lf 1827031) (lf 3408193)) (node (node (lf 972878684850651272) (lf 1130493676355878932) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 135255500439656) (lf 12685058205) (lf 12685058205)) (lf 16577847527) (lf 3506559)) (node (node (lf 31338833174537) (lf 1130522264732368932) (lf 31338833174537) (lf 31338833174537)) (lf 57729796874311) (lf 17114718383) (lf 123158724870216)))) (node (node (node (node (lf 2483101701) (lf 95667712540696) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1071947981182058534) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147913) (lf 7986913395)) (node (node (lf 11476770955) (lf 9371846803936382615596) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 1130538760896692312) (lf 3691421747) (lf 3691421747)) (lf 135804116164807) (lf 3178765)) (node (node (lf 100615582834835) (lf 1130504670935449612) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719529) (lf 8781388851895389683734) (lf 106115288719529) (lf 106115288719529)) (lf 1892581) (lf 3424599)) (node (node (lf 999886538786652302) (lf 882790749182656534) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 8781695104366632828964) (lf 17114325175) (lf 17114325175)) (lf 132506789388457) (lf 100066161770526))) (node (node (node (lf 13221666949) (lf 7896026204447548293148) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981860438154) (lf 1130534360702631992) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 15839297676) (lf 140204310421719)) (node (node (lf 25840603750411) (lf 109963377180726) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 101164197019656) (lf 103916265447589) (lf 103916265447589)) (lf 14564384969) (lf 3359007)) (node (node (lf 7896026205551489900678) (lf 1107970729880502284) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 118758396592166) (lf 1548459) (lf 1548459)) (lf 7852564517) (lf 3178857)) (node (node (lf 810742502202318980) (lf 16845684774) (lf 810742502202318980) (lf 810742502202318980)) (lf 178125716103172) (lf 13429734148749317144620) (lf 98967589650476))) (node (node (node (lf 13355786375) (lf 7896071241543333707806) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 1107993270875504708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1728659) (lf 208914457788476)) (node (node (lf 14161207443) (lf 1130481580922486792) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508503) (lf 7969732107153134878732) (lf 65424767508503) (lf 65424767508503)) (lf 6510321693) (lf 3211569)) (node (node (lf 101715094462601) (lf 1044920335231418382) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575901) (lf 118760544075846) (lf 4362575901) (lf 4362575901)) (lf 7047274567) (lf 3342711)) (node (node (lf 1035927981531660455) (lf 16846274670) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 15503794375) (lf 16175194347) (lf 109963242962996))) (node (node (node (lf 110511187370119) (lf 7896026211044618059816) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260750) (lf 118757658394704) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 134154513055892) (lf 3162371)) (node (node (lf 10268876933) (lf 1130531058946473992) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 1153012773601722382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826975) (lf 3178821)) (node (node (lf 1286299) (lf 882790749048438804) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 135256305746036) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 98966247473176)) (node (node (lf 2751766537) (lf 1071946881670430756) (lf 2751766537) (lf 2751766537)) (lf 57729259986953) (lf 7584211053) (lf 1753174))))))
set_option maxRecDepth 524288 in
private def p23739 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x73414c8c8399061b42692c56d00ae12aa691c575043634462128d109a4300ac06b83c302361bfc358c7630d61347e2898d1d85b6073a68dccfd19ea01ea680cd0100ed16fe2d785be9a33120c29341a1834232ba66ac5730836335267accf50e25343e2a38d0e9a2f15c420d8c4085f315941eb42f785ee0be41ac4d158a2631fa3afc6f30ebd344e2b984171a23151c2d44ca58006030a03dc56b194901e603c800100f5343e20b85a29a1b0bcc0f14d0b80420f0a684c15d186532362b68c7e8e0332343804d078ad60b840e74d058ada073a623c575188d325e0a582db192e01e2681c2650399340634e8cff8de61c5464f4cfd8ad212241ec4cfb874a14043424cf985b60ad462b86b299ef303438644ab89561b6a67ac72d0db11a0634086fe99e715dc3338ca90a5217e2678c59119df31ac39f4ced84ce0732675c53d078512ae379871507ad12a625484d1095533a6260845b094d339e31085510a55339617086b299c73314025874700ee1a6e396869a99c3058402d8090860b15f402f83e886070c0c1a2830499bf15142d44cdd87322fb266dc13d001e023266cc2dd03f2073c642859299af1b54354c75b0d51335624e83e899a7003c005813699a307dc0e68c9500ed1ace2b08053039d0cf606b814705b6073c08d86d70e9e1aca169c223084e024a167c2d3067a0b3a667c17b09ce0e443318bbf0331333627b83dd0945332e278850e981701ac6054c1589e6144209fc3a3182904ee09f8013027533266648ccb1662080c5a54ccb840e083c5934cc995922afc1028aba998f13142874cc58abe1642661c5550389330623784da997f027405d4cbd8c42154431a42ef8192005a175c2ef05d60d6265dc39b05f932e606d81388a4314842fc4cb789a611223a4c6f30e9132d62b080570b2232ce340873e9963041c1664caf813a0352329c4f709b5193e32b86788a4f193c293865297c706045f184da81e703cc5d84cad8afe0792655c39518311d862798446834313fc0d042e585ca1dd4373c7610dcd32a62bb86670c99068e1d081a2832305fc0c84ca788ba18a23aac7650ea931fe0258c7e994b0b740e74ca3872a0eba650c6950d031a0438583d6993f15b41eb4c9d80ae0f623abc74f0ead326e1518358993315ec2954c97839e325637e8694992713cc2244c91842e15ec02e81e0991f01d4363c6c7191b1d9434b4c8b8e861b863ad86e09913163c643c1cd190b1bf439f4c838ec61b72640cc6b0e3131fe1eb8c7d80ea31ee38587630d2931e620883f711ed31de52082b1132131d602c844898e714ac32c8c718c4a136a637c5030cf931b621085a28ed315bc2d2468d8ed21a34398850898d71d8c3854c6998d22d040f48b3098d308040fa8b2498cf016c0464c6580b2017c2244c638ade168a311c6590c45318629984030781317e35186c898bb13cc28746238c46136a62dc2b10a6a00a40d74c598a66101c2c84c57862e1b443b186e898ab08d405080d498a714041d2866a979b0e745e64c51878a10e2627c17b071204440cc46fb8e6a1cdc37d4685830206821dcc3990cd50ede0198553058608740e1409587720cec1db4093812a002c04946838d2e00243428682989b1994625c76f0e5d1ade3b086b698930e8c3364c4785e208640f14c458c06156c2c94c438a6a06b2620c49b07d130fe23684da987b028413680d4987715f431082f50ca130e615182fe986f30b43754c358ec61cfa619c0db027919b632b866c9863010400b472588b6136a003c00700021c92356c7650d5925964b3896509b530be61687408e0f1cb4383472581d21c9425c4c2d8eca1b1a393c6210ca11b3e157832e8d171a2c36740a3830a028a390c74f0e4d1afe39086be9843308435f4c2b8ba209fa614c65703ca15ec2bf866c984f15fc0f14c2581b604da611c379031d30863b8872e820b04140798016983f03bc07f8016983b14a431a4c1b81a6306611a827e982f110c5ae450b980e142a0d1c4ff0302034c0d14c158cae13f42fb866a982716040f24c1188b611fa607c7030d471d6c3514c0582fe3012357c74f0d5d1c9639286ac981b1d943804c0b8b02078a604c6bb0e61301e5e287308e431dc43b3471f8e6e1c82347c68f0e3d30161b9819098071c1c39686cc98030dc45f447258eca1c925ffc0010a660f042c88bfd8e021d943a04bfb8b62173a2d6c23504f506d611a85cd036a09622d5c5ab0a3e16b25fcc6910ed92fde05285b917d12fd62bb864c97e704241e7848097bb0da45ee4bf186e20eba5f7c32b075d2fb61938bb897d702d40c84be9846a09725eacbd507512f9e37b86bb8ed61aea5f2c37504ad2f8e06f81a08dcb1dac372425f816e06ec12f4be181c62f7e315847c97bb13842dd865e97b70a8c5ecc23506ea0d625ebc17909c206225eacbc50ded2f4e1bb80f917612f46270865c979f04040bb4bcd8302048c0d046fd8ec61b42349c6930df92f2e06d8016979306040d14bc788b611f25e2c76b0ed12f0e37a8bc18ee21afa5dfc7770d871cdc361476f8ee21dba5dec0a504b92eee1928bb986de0eba5dbc37504b12ed63b787710de91af60bf80b906f20642348c6910d79063e0bf80fb031d2ece29485250302068409281230ca12ec60bf818e975f05e426f835f03112eb60bd84e9070606625d5c08902ed) (q (ReplayFast.packedGroup 6 0x20c66d4b9197fa370238ecc851b8111fe23f805b1b66016c38e8c9708fe2cb40f3821b04462e0c5778b8f009e365c1fa8b9102c21124570c4f309952b7e6d58d9b009e09940e686d50d52030c04c8ae1081a2b7a38ec47f00b62cb46d8816119c236f46dc871d042e2bbc5c98d51171d1c760f38b2d0996140c38e8af715e62bb43068c81193d1c7638e84570e321bf46358d951732327c5c44d959a762e146ca8d6a9a77013c132856103991c7638e860d171215b466b8d3b19fd3706299858e9b7f15e41f44dbd80b636c40b08db91b77367c5964db987d215e46dbcd61099536d65988403165136c623f805b1b6236d46d94c819902115a6dacb2d19b2079c59382171b5136ce048815f164d36c602d8b2d07d233442bc8dad15ce2cc45928b351b5f013c3a74dad966210345974dab95ea103457b4d9b970e10345c44cd7809e09940e68cd7018933d667a8d049613335c0e445a7972e0554584447f80b611fc0488ce102b60f4c64b844b1a8615bc6cd85a70c262cea6cdc54708f50f4e5978b2d166210346cd8b2b1b56309c10583d29b57103459281f9110d366e598840d1b3536a65738b2b164a369e0288d969b07360c64f4da58a6216526d1cae716622cac6a8c0510abe18346a8447f88fe1fea5cec60d0c162e721e9c55f0c1a164c39f8c6b07ae0f4c0288af509122bea6cdc3e91aa633442bc8ae71a3f2cc45928b391a3e2cd223fc05b1b36058423f8da181b6336a23fc05b1b42366c0b0847e9a871344224447f992e112c2b78d4319b6037c23f4da1965a016c184822719a2367e59883f71655366e184805b165a366c64b8d9d965e0fd45954d9b844e334466c4d9984162e626cbcc9f0ada09946c146738ce6025266cccd9172e0fdc5cd4d8d993e15b413281f11b071c5436d81cc9b03082c0f88b889ac313cc2264d578af607826a8c3d70e1e1bbc22b850309951c763068b9888ff168c38e854508fd350e3098c15099534ee0ca8d2f85aa04ea690c4ff074a2f22004c6af0011347e0278ce38c021dc266dc139027a0e7427f8bc899b310341fa8b9899a316041f44c978ae60fa2643c1491a4131b60308cda8ee3158466c476b809233423b2c3ff19c51d8e0fb8c968ebb15846c1475b8a5e355a3a7c561190d1cf62b08d808e77015c6974737808a358239ac0491aa116fe2ff85be8e5b01246a1472b80a6347a394c0571a751c762a38c6c831305e40c4419b82f6066a0c5c1790315061e0bc8186833305ec0cc419782f6065a38bc4071b19036639b80d88de71cdc39a469d8de61a72389c72d0e251aae3b586aa8d131dac34444cf8ee2133a150c74f05411bc63a7875c88671d6c21946ef8eb61c72350c7650d4119fe3b1867e8a3b1cf428e46e38e761472267c729099d1aae39584ce88671c5c21943398de20ce2344c6ef06710a8637182a081b31aac06c40098d120022343c687001119fe33f800885f3014417c4ccb897a332a169c16b05a5341602b8d04994f19646534c9f80ae327a62dc20518b52fc61ca8bf08773195c1dc4c3d80c630f2070c18301c118a632c86288cd3195c334466b8cae19aa0c6c17f0319064e0bf81928b6f196c2db419f8302067a0d2c181034906760c0819c97a30db45e84c2780ce309a6acc4fd1ab1354e2be8d52988f019c6234c538cae314a609c06b18253656028805715d9364e1a6834705fd364608e801698b3101c62c4d7f842e358a61dc4a1187509862b08d7f039d096e12d833f04c114562eb85150b19363e301858c9b1b00ac1e14d8383ea360a6c4c55d1afe339261ac41d09360c12368c55f0da230d46624bdb87362f6a13ac21700ba32442bd826f04ea36226c5c05d042e343236dc6f30db535c633385269aaf082c6ab470b83f235c2368c6d10e16073c1ec82d5090604f26c4c1e305cf0b9c1ac4d87804e0f02643c1f5188a099c64346b58c3e124417086b49b0b13dc2244d6f8aee35ba6c1c2670c063222255c55f095533e62af8cb298b300ac62c8bfd07851d7e0fc8cf88d6b046c31e875f0d6936060fc807b1aff32142c84c2785f6309a6beccef0b1d35ee1798d798afe077a6bbc2af01d10f0e29983c29aeb15fc17987269ae714c42c84d718ac23472650c55f194135be333864a9adb019c17d8cac9ad7157c1eb4d69803a054c03b4d678196005a6b2c48b07b1358e1788c0a9ac315846a14d5f8a66156c301858e9a1b15fc6864d5d97fa33123a4c69d0e92163a6adc7490d3935662fb8c489aaf18242c74d4b82ca352a6aacc9500e133560348cd488d711ac26d44418882136a6a9c06909420fa219ec053067935460a882b503ee0b7462b807a8d4b1d8c352474d8eb61d322dfc2490a7216fa6a7cc83052d35262b6805704ce35226a6c1671a9700c40484d498b5e07342eb87538db61bcc3a94759812e030a337c23b04f1144636d862f0de61d6227ac66f09ea1442376c7710dda0ce2687c5731a1d351e1cc86710769351606b8149005603a26a1c1f31a053506310864a9a5f122c6974d3f8a260f5a69ec69d0de61c541ea4d2f83ee15b46978d3b85b6341269cc16700620232391c70b0ec61c8c25c4d3785aa33fe02b8cff1a0934d60ad80909a670ad43bf4d1b80ae346a67fccff0db534c62b887269a5f33d41ec4d2d87ae34ae06186a90e1d34a62b885a49a4f) (ReplayFast.packedGroup 6 0x59c1f58c9f0e221c8406f816b02be059459783eb1616122c2d38b0281bf059c1f5808107a22c5c6d4408182ce0fac5968b250102109c20e816b1aa21d3a040c1670102204c282816707d62cb445d80df190a1d3a06fc0df090d22ee5cd81f50b29204e409841f1b2a1ee2409cb830f711d3e2ca8b988e172ce46988b368cdf2c8422945a7829212e2282c41f1655133e35d8bae897714bc303858a85d30ba409e40e780a61c2a06fc16702be0594598804f02860fac59680df014a2c2c4db8b0300561c5c06b86ff0e0a19fc35787210136039a06fc3eb16162b6406f8b02890f059c20c8b2881bf00ac04c80de81cf351407384bb09720d9426f818b0a0a121c26786b881bf035c33f86ff077d02060b383eb03ce021c044808101be109c20f84250b36088c2d38b85170e1ffc244844b1a862e345c5881308f1169e2d38aef15ea2bcc3378ae5029e122c418466f95ea346c57d8d370e9d169e1328da70f0e1f645c78b970b4e053c58d80db197204f400b839d0cdd1d3e09e865101b6188424040df82ce1d3c1f581e715ee2e246d38b9904ca022406f8b1d1176159c2b58b9f17422e8c0278d7105aa1e1c3ff8113161122ee0f38cd70f0e044c3ff40df9712089c0408089083a106406f85670ad62e7c5d082f51ae22e8a06fcaf71712079c66b819501be04e23a7c167165a2b8c0f383eb0e9e2c6402685951a3e2e123a7c1e707d6106445d8aed15e2014c3a7853315f236241308afb05aa35c457e4ae382ce2b8c596471d9a76183438e4ae3844e079c1f58ae3162a2c665768af30c1a20ac2c94b158b2a2e1430680510abe338a571c08103ce0fac20e8419162a2b945768af515e215842998c5915c6342416a8bff04c12c560f388bb964a165669d860d0dfa1652431c3d70c0235f2415c73f101f31ac64f47f58c4a1942340c55f07ae14cc67843d38a022f22135c5330b21037e06d80df08f5059e573880f02ce1fd40b38093165a0f4c0b3826b101e1a0402e8cd1042e20ac595485981ea0382415cb2d1056368c593814f165d20ae415848b1b462cba426c02718c1204e3108d6e8d0301746688813012200d40178680902701746688b1b00a2079c69f480f95ce2c94409816707a609ac5858c9f0e2a1b6c2b68051101e2e5442682d510b1203e415880f0232216613281d09027204c66d8b2a909b213443181111175213608a811310b1204e57383d304d62c5466c8167109a31a4409484d962a09ac0f38da8901f2e5440748139632320440988830226213258cc8131106045443e4b1587a609ac02f8dbf163d1fd610d80928d0f1a1c061426b82ce024c59683d30fea2c540b38b1904d52c2658480c496332c2c1118b1908e211cc1678b2716062cdc699c1471a652c565968d9f0feb017c6df826b02ce36da182c5710b5109ae5968d9d00be325c6d6416795ce1fd4182816704d600bc1e98d9702d62c045958b15164e2c940f88ade962b05ac58a8b2a9b2f2cac0288b2d1662157c3068d8d87ae1c3c6c0c6ef08a535061b98bb0962f07c45934b1580a22c5c6c68b149a7f2c7468fc55f0c1a338e1eb8cef0b251fd618281670fe9336658a804f16362c740fa8d9699030e740ce4adf85b633fa182c16707a62cb402f8305192e33446df8adf02d632045728aef15f62bdc5768af900a6338a640cd1f164d2b7e1e9816715be017c6df8cd1192e2c7e58f804d16622c943a78b34963f2c7458a8daf163d2b7e56f8af495af17ac2d54167965a059c56b4b938c26168a0b3c16715cd2c0610d805d011d1f362b88d4082cf2cb458087cd02ce36723e6cc811726151c691816b08e20b3c580844b0ade168c2f58b03164e2c9459b82b504ca1f32640cb011b752e4e58083d3165a05c466c82230896350c2b78cdf08f92c061e98b2d00be0c1464b8cd11602059c6d64b01828636b40b584711b322c025c1cd81172607d45c14b01859e0c0c58b8b151602320445a426b84d610e256bcad716332cac1f68b2895af017c64b8db48d0f1aa4343468195ae2c7458d8b190abe0144013868118c12c86377870284d709ac5734adf95ca0c1457d848d11a909ae56f8d3f04d52c065808b17056a2c8269fc16702d611c469f4d9996622c0c5938b370ebe2c9269fc2cf0fbe2c9c58182b5166d165639f85938b2a144c2c9426b84d62b7c3fac3d30fea34465958b2f09162c2a3d1c54d087909ae56f83d300be0c146688dbf089a13f427f826b02d61e8a591c8d5023222fa135c3d315be017c1828cd11b7e00d4135808f164a0c8c68847a386061e8c3fa87e70ffa046431d8b229a232c2c59c82e1117d09ae01a817101de005c051823b04d5336e02f8c9695bf336c02f807d15be112c2b78d1099b72b7c64b8547089615bc2d1860f0879069628081a495bf2cb456f805f1b3d2b7e5968d9f15be0f4c596830519a2336c0b58dac99b70c0c5938b25190222040fc8b30972b13fc0cf4adf965a367c0f383e919a21564113816b15bd1e8e18187a30f3e1ea431d8b9519022e2a135c303164e2c9464087cf04d62cd2640c2db05ba2c8a23fcd3f07810f4e66d805b07a6325c23f8031006a32026cacb8503e22e3a66dc05b08fe003c66d4d519b322e3a642cb9903ea2e12640c1611a8611ea1e9c47f001e016c66d805b1902057c0b083d3164d320602d847f001e))) (q (ReplayFast.packedGroup 6 0x38860cd8c219842142270fc4f7089d333e22d84f707ba12fc66684a50c6e04346674e1d83a609f2140c5f704fb0a041a3827c9c37074c1814e178bd2385a70cc8b7061622fa07dc0fb08f5385e1d1866a9c2b018c0ee4e13872213bc3324dfb81c637ea708c39517d9383e1788067184930ae05e8c2a9c1b076465d45c38b92170c295471f870a198a127c393049d125638f84949c170c7c1d74e0983be304c2f8844a9c0f15ec0ef4e0580c609fa701c45f01c138061b684e10b72197a07cc0f9059937fe1b88dea9bfb116c2524dfb8c560b326fcc101059937de03180168a0f1db437985069beb0e443318df3977e066a6f8c0e5031137be1a682589bdb041c5d84deb872a0ed26f4c39504fd11a623484da9bcf18ec3314de58656025238fc71f0eed378e1c983191771378608686370601377e0e982789bbb0e4c19083b298f701241fe856d00ee31ec1ec4ddb8a8233da65cc15b197137662a48dd7806607026eaccdb083e04ac0484cdb883e336a6e9c5db056630da6e8c04500e1373e0a88cf10d8e01e25e5c0611795373606d8c309b971a6c03c4ae580c62b926e4c01f191e36aa6e3c5610a6a3716306858e9b8715242d24ad980c62b626dec69b0e8e36ee2b085909b73007420483c09b6f10442c941a9856206a26dac1ff0a7e0adc03886c7035d35c601e8d709b67150457c4db189f62f226d7c55500822cca163c03d0aa60b1c0e14dad8c1a164a6d5c53519ed36a603a8b998d362e626d1c55f07fe007c29a87488b6b16d411f4da1804201da6cfc5fb0b252e7e29a855b0c062e7c67b4d9d8036366e02280749ac708446b14d99893a105466847498e9201d26cbc499092e136a58bcb17035d36560ab807890c7156c4314d8d80822cd26c4c53f19ed2cd610a8b3499db159c6764d7d848a02a26b8c21f0a9235be16081c28bb70acc6b745d98a8a168a28cc5d90a32176a6b7c53f035d35962a083c09abb159400d8c7e9aaf0a8c1804c37986e0c5a58bcb1701d11abe35786d69aa3151c21085a89a8b32540e64d3f8ae6106c2d44d378aea16a2698c067166934be2c081e0837f0afc0df4d1f80ba024268ec60d07ee163a34fc67f0d3e02a2633c16118cd344602c8161011933de0128245035933c60158ce3856206ba66cc4270066088467043db89060f6a66bc0531a39322e2a981c296372c6c3a04c85852e322c2c94c818a92107c607c5730b512ff602d815f01212e8e110803300ba2cd25d0c54903812e7e61687410b1d2e663a385928ca7116c3294b97805a15041e082b117271c2434581ae9723015c2b68cec971f203c3624b8d9056163a5c4c201080e2e22128c04f04ca158469341bf84a206fa5c5c56f17252e262a08b85835a2cde60183c0966b15d42a48b3383c607840e18bdb03812cc62aa81c2965715540e04b298e9e122c3914b2180b6057c0454b1f806606fa58ec4f708992c6e61681ae9633017c20f808e962f1abc3654b15806a1094047487f86120c0c16d887e96170ddc5d84b09805a14d4581c58f15fb1d0457dcc0d07812be601683c08e3b158438e48bb85e2304c45d8c0a95ef15840fd81cc95eb01240fd8d6895e715b402b82671b052bc601583be95df172c30b4aed8a6635744264ae78abe0fdc6c64ae584ee2b8e2bd81e495b309dc6ab49b7802e04b406a48bb83a6034c09d4813972221323a7c0551ac9093e19083ae81030204573409f849e16cc04f471987260ec223fc02708fd1aae28486ab0e6111fe229871b0e323034635847e8e23014417c82691a551c2e15182c88db715fc0f0458b89661ffa2b4c23d0a55145e13f834d0476005c070845789a211320e8cbfd0b25059e0708016810307440288b2d0102059c22b85171b160fac5978b39084e108c2b48b3116520f5c2998c6b0e7e18342c546a989aa11222caccf705f1145e22b81d100a2059c1f58b27165e109c2118b311652082c340445782ce02040e883d108ae165425786db077610a402e857503c60b540f08263095e0f441f585171672309c68887fe8a2f01442b48cfd09121c343878711181a1aa437880c30c7a000c28b83c08db7115c0b38b29084a2cc22cac21b1661115e0e88051165a059c1f5855f07ae31ac39f84570102362c596816707d6157c25d83d10b2a2ccc59c8b3b0912236c308844a8b2b1834596450587a2112a22bc0510abe0f5c635873f0c1a164c1058b2683a3074436d8b2a813f027c11f41d183a2141459541d196562cb4306808102ce0fac20c81d10b2a115c37787430b26082c59485330b1615745938d8b1671165620c858100ba1c2c0f0860d16521d3c2f585948e9f14cc13183eb166a156c2c587410e7e3034352871716063684585804d0186000c1e0470b87d6079c3068195832a164a0e8c08100ba16040b38b2d0112078430681d10bd6201236dc167083a2cba282c167083e2cc2243cbfd0b1507461f58b2b08322cd4594855b0a66162c0cacd810e8503161cb83b481032b9c59285050102059c1f58487084a2ca40288c9f0e2a1b6c2b6826503a20b5438786a9018a030c001870d181a33ac58582e10e1503160ca80c48b4f14e404c8027049202a460783c08b2b20cc25988da8a0b2c940b38505090f059c1f58b2d18d2121a0cac1951a5e0742243c5951661037e2b785430c1e1692040cb250102) (q (ReplayFast.packedGroup 6 0x10d44ec4911860a38da474c4351491113e21a895281830c1473e80c1089e018c48888e9126224645068d5d143d24c61828e7d089e018c48880c111d224c44a68921003600744928937121a398429884771275253673e8043060a01d434a86fd15ee099c182856118fe29c2498ce7d008624c450c8aa3003639c2488ce7d089e018c060894d122229ac4988a1912bf006c6464911860a0304227894d1cfa010c488855f18fe0f5c00d870f12521bbc306845292230c140608e7d0086298c3068910929b392454183ff14c52446535892514c6006c2088da8921715b439649098b62199c30885f891d323a41ff83f9150523a6535841114c5113e35480c19cfa01b4182806b018208a43dc41699432287c6af8a08818301b473e806b089e08b40328069008623a4060895f08222562060c06d060a05a420888f30826269c4948a1114fe006c04c826508e603044c2869500e105a649889ab14323a2c541801b0132103c0608a930d2a05a4038898691d30194034806b00860c1447489311356257c50c8e8b1d5d23a6182804300d601a403286a709aa23a422646a792b2269c4948a110d4e006c04c82651d5923a64ec85b10a9e15e4295806500d201ac02183050c1a23a44a689451216158400d80750d2a1a6c37e874719ca163c4b685310c4225a2474c06b060a1a9c34a86fd1a7626f2353cd9d1221142e285865e889f39f4032806b060a113c74586a707c21ed2353c411142209944ac444f869239f4032835300d609e43d6430593b2079c1828e8f1d2e26e41f78e7d00d6079c1828e8f13720fbc73e8e9700c63a3c26a844f0b620c140f3834f09b23a5c474820d03fe29ac4af89f90096153c1f78e7d1262002c00d80991932070c0e082c3048218a46bd826301861a9c3508e4a91d3083451b43059caa0c140f383ef1cfa002c5d085430b9616921f7c03907dd0c1618281e711d215d45028e911211281618288e903ce07fc2ba8a051d23150c7484e0586a60d246bd8e051a19230624688c09d1f0c1447249b99372081c4ea4e7b825605c273cc15b01150fbe2a7825503810c161f789bd00ba0c147498e8e87df0c140f889c0860b079c26a84d91d62050c0b5815f1d6e0c146868e89094e39e473d8cd107de26544e489d113ca01543914e7b8306061404280169cf305ac26a815f09b234342538cdb1cf10c16758815f02d6079c26a84d91cf63a642a1841f060a336a73dce7b1d313ade0f3805900ba017c74c84d501be113a758ceb11d67002c0178e7c9d633ac47594eb580b21aa2759c1e701153ac626a8c64962f1c046b4453f8a7e0adc58b4eaf8036367404c8ead81821a52755c1f304ca052c16d8dd1192a0722754c183030a01ac00b4ea78a8200b4647cc8f03593a960bf8185017600ec21b467f83da01d2060c6a50dfa072406081170cfd3a8e277819a9c930fe47244ea18a5e07ec2c74e4191e639045244e9f951233b45084e9d89c20db432f4e9b97860ea2697c06b1a5d3a664ea81f513793a5e0f9820d14313a5626a844c9c8f09943d64dab8ac236aa6edce5f1a9f391c14b4b3787f23572533c2671a9e33b2004c00901d11cee1fe873a94a305342458c7a948b00b42a08b371bb50fbe52283ef07e2101c5334a45948a29441fd8a4c87df29ac1f78a929d2700cc7194e918c2a1692747c9b903fa2702746c9bd04ce2772745c95f04ca2862744c183030a00d400b4e879056371a742c353069206140c080d5088609ea741c3d11cc53a065048c8d83e6323238dc3ed004e114c23f871b000a39fe35080a898c7150c3078c629a2b01d434b8c0d1a2a0f0273ec439030606141e780169cf7079c26a8e7981be111a73bc5750b49300e302845291f3101460188f89ceb39d4526840514fd39d6204840f149139ce3028d80860b0c142534e7180ea32546764e6f942210145044d55809235546764c0398063592736c60f1a1d05a60c1817f007a0b040b4810a946f082451b4921803600844904e6b9cd639b43e182870fdd39b6142828d0f8d39ae3de8e6b0fad307660e85ce9cd70a443e84e3b8aca31fa62fcc5f0151245600f801b122923e60ff8dda91e723cc2058e3a91e723e420188f29b5738d46d54a999532357c5264e698272267a733c2f1045d39067208dc09b47012c6d14e6580ea012c4e44e6389aa111a730c0570eb91c4604c87109a5b01446964e5f840236aa6bac49b1ae9397601083c28273060c0c0849d0271396e2ae85909caf012c1018e569cb307dc72bc15700ed395626a856f0ae6111a729c5431ca3183c2d14e4f8a8e108469b4e4d8bfa1632038c047028a01c2725c099015119be33783c09c9310442218a6a8e970f0438080748e0f1d2c38383c09c8f30b436f4e4585e2334a721c4e91c4139066ad80749c7f09a414b4e3d8aea0782641c2670ace012414b8c83039938ee2088a4892cb25941348265143d259626a84d9129a099c4b24e39992a01d2476c383075123a647481e903fe23b2474c9ed03e623a271bc55f18fd38d661687410b1938ce0c18185002d38c608981968e4712243918cfc9b5f16040358dae8df317042e3852a8dcf1b9c37c4e2f89be37c2716c12f0266005a715c45b095938a622d84bf08f5389e11d827e826b0e7427d81350d09067e27d8125033d389627d81250d09388e2cb83e30851) (ReplayFast.packedGroup 6 0x198a497c44709b615f424f83e8925b139c28447a38f4610e21dcc671077124a633e813e924b139426f8508924324bc49684da801302640118008923b13b40898198923314246258662922b0e6c6ef49118a020e94334490d8bce314a484c27b04fe02746fb48f386ea37bc16548e989c2062a3fec06319591fde2268caf00ca111a3efc1b1045d06961d281a48f2300e412a81c48e6f14cc662802115f91c5e0248af684a7153c12981c08e1330346d946cf8ca6336a358c41700d61aa63298c968d4f016c06d815b02791a2e089811510b506be0c18185035d188624d85268ad715f462044d580ae218a130c2db04c10c1603081408533150418241698a8200b414c4019803205a4759805f1c65113e046808f02d6089a00cc01911ca3acc75a8e328237015c08d4305805a2e1214ccceb056e2e4a0b4c01911c903060168541035900664ec80c102d20fac63180191cc5061e0328e84803300640c18185030e019400b418782d20fac4ec80c10ae6150c7288e9482d305a40c389c882d300640c28183002e05a406089d9086a00647548305008601a4227829907de087c26a802100ea1a5c60683be89ab267c5048a571456159c3b1444f8ae6150c30783e10b450a6614c844f14923a7c0108e38853327fc14c8a56889f18142278ced1b021b52227c9ed14120a6600f83c282d3061c00c83051cfa05a40218a631d5201a403286a682d310e473e801913b203041a9834902d20a64754806504f21f4c7368964853339f4021818701820c144ec892518c6006c03a86990dde0a620b4c4391cfa010c0c380c1060a276420b8925003601d434a86990dfa1bbc14c856f0d52018c0308a0d134629ec0b48d0714ed0a666018a70830f030418289d907a2012c0c3801b003a0a6473e8921122a243449484731ae224b448e815700f21a5434c8c6b0dde33f449f8571180624dc0b489428533276448c81879d06061c1e889d90182150c18284d50b62183c2e784350482095414c8449089e012c7538e80889f06140c0827700c6035214cc04b1a2a27ca0c3ce7d01820f440c386a900c2018c025830500ea1a54635804b191a0f5421c89990916108450a4187818227646318e8282d3135448480d10891006600c800b1cfa276406081871cc5046e2b68d828033002c73e803b018227641a983490ae6046c0e380191a2e335420d8e5304f605a44e68405138905a61a78349038e0c1c74689e5132a0b8445240198ae600e401b803b0032002c4ec8543053205a21e1c0750d2e30346b24299807639d40248019060a01d434b8695181a1bf467683c1007227642a089ff030f150c2d8860f016e173a0b4ce7500920c144ec897f13e629340b48d691aaa36d434a8a5714b61bf42d8852b0c42297c2b5872d0886254a08dc9d90182002c73e80a5006e00e408d89bd030e0a6217dc5411b9d0a6626c800b1cfa00ec01b847a830f15cc0058543068213541a4834f1a2e106c72982990cda113416480bd030205fc3fe87910f421f7c277839106ca066c36086bb0316061c26f80e50fee131c3c1411b801639f401d811b1cde03040058e7d007200dc01d801913b2150c18284051cea26145968cd5053215044d38a3100e21b1c6784299843234fa08dc00b1cfa00dc01d897f1412046c0b4c1530532293208dc00b1cfa00e401d89f3006e25fc06083eb00320c1473a8c97090615cc68b8cd514be267c023807101ae36d434a8a5b0d62337c08d821905be28aa060c06d13b203040b4843511e6275214cc143028a39a20d7c039002d05a64ea80c113b205a40d7802111d106be0b48911018206bc14c82fb089d0a66060891102d206bc14c82fb9d5200ec5244299922205a41e183050306061414c8c31165a2a24508853505f50f0e182804300d601941e18a10889f2844024830508860f0e4ac8e390e6d0bee024875c853301b4544855b0c0628440248e40835f0c1448880c102d227640d78697181a0f0a0d7c53315fa01d40d784431abe2a220d7c04512b105a648880c1060a24c4227800b007600dc01c81690c1a0bec221893b0a662bf46af8dc113fe26342ae8dcf156228f41798cad04c61c5c38187090dc21a74345829900f206bc1d381430d9d1c5e6af8ceb0e2e2ab46ba8a98927706044f9897f0a6a295c2ad858f0e821d1c616869b18b601e40388a2b028639144cf42fb8c1a00ec01c8037060a276417d89f312fe254c29a804500ea1a5c34d8c2d0e8e06bc2c782b70aba156c52d8a5f1276295a17dc60d060a31840c08709181a1a743a0807500f237040228047028615744a2896d05f6334a49dc5b10c42152c64c41698182113c01b800b12622444182816900ea01e40248047028625e44cc813902a628520b4c0c1089e00e401d893112220c1434d87471276253434d87470d2e303418289d9141205a430685b10af233ac6e08a230aba152c51386210a552536182869b0e8e371a49dc9f313da14cc30685610b1d113e498891101820c144ec8183030a3aa421a893b00ea1a5c34a8c0d0dfa31845048737002e0194227493b83060614021801692632444060806d13b20064010801f003a3aa421a89f312fe153c1f78255038a0b041164911818227644888919804210d44e249119232244453143c3878623a248cc30512321a5c7324919981a246463089c49233)))) (q (q (ReplayFast.packedGroup 6 0x32c2761c34d12752f5e1b68bd69ce302947384ec1855224ea2dac45f08ba0ab2138c2710b693afe05e891485cb0e2c31d82e5126d30762a58c1c83b3076413c4ebd8a92070a69dcbc10ede34ec1a68c2a99d304ac27b8ce897af1aec5e28bd7056a2f4275dc37f07512fde1b684e10d762f145fb4c2b872230aa52bc38914ad2fde4748bf70cbd2cc60208b309d730e541d84eb7801e004c0454c8b8072322a75ac039006e0b22759c4ef07220662498c39112613a8e1c88ea29d63165c1ef842c99470dbc6514eaf8bd61132756c50101a617dc2264eab847602bc0514ea78a9215141674d4389ee350a294c5d1017a09f2292c5290a4a1942752c4bf08b63a861e2847a9d3f152c2e74e8f8cce3a3a74bc4f90cd937ce709839109de37ca74ac54f0b9d3a4e0eb827c9d1f09bc17f4e859d0a32fa746c45b097e3a2e1e28478826304c409680169d0b00dc01c82ce8b6b02842da40bb9c6600bc00880ba925f2a0c2808657125d359623184da82070ddc0818d649d0702f42e88b1c9a7713bc1c88bc10ede34ea6ccc4ff1b31298e1518a629d032f044dc4a37820e30a416782a7146d39d612186889ce316e421e413780c204da5a5c399169500ee01d8cbe9cdf32bc0058cbe9cdb0e9428086850a02179c5418d53088d39a627e85e7089939961cb8bc897730e5c5dc4e638afa19325e6c4ff179939861cc866a8d071a0c03b4e5b872e2fb26c1ca9906b117762ee8d829bdf135c23d4b4b8ce219aa59ecdef157e2cf40fd8b4a82b304340ac4e0f8ade383a5cacbe7075104860908b94824f049c7064e3986ea0aec71c4de186ea06ec6f04e598af617e26aac637021a355272bc2ef172939561b68bd69ca3170c2db852a9c9317ac33a4e458bee35642bf8b2a9c830a8c17e4e39849a0d6271bc68500c22f22719c02f011538c6177819c9c3f23c410588fe9c1f15c43364c5598aa32bc12e4e0987ba37da6fdc02f011937de27b84469beb15c43264df1801a0352669c4c102e12efe669805b01152c962768391126e04645df4abb9576080c0fb8b2495772af40f58aba9bdf37bc0fc81f7159137be5a0820f157916965b78b710bfa2db2291c5710ca2148c2d24ded89fe0bbc226411d89fe1a1408e8bc89bcf016c09e4de1805e095a571c05d03c5289e02e8ae28b9317245134ddf89ee0e7c3248da29bb3381c6098e151c3d350e6a184a49b9f35e460981dd00ce12a26e4c37f06220ea21e9c501074a0f4a6e3c3610cb936d6324866c9b47179c3364d9d8c9e27aa6ccc345054a0bbc5e44d9189ee25626c1c5c10b6d360608082ce823b04741774d758a9e0b426b3c23d0b6d10ae1ee842a9acb06dc16445f3874617cc13d857f150519ae2f3866a9abb13f42f387f69aab198c5dfcbbf033134ee3318de10331347627f85eb1a3934c608082a519e13476069844c9857384c6158ea297f32fe44744d158cfa27a260dc5f71835343632d823906b1341e0908d909a0701640474cf1823a380a177c0cf05dd19ae27e866a925f1134067892e998703446b34bd983060a945ec40cd89c20db46618188818f03340634cd19c2a3822661cbf917a132ee1ee844683c3019c0f04cb98a022f32078c0f10206005a515c5a1145532c61a6827a995b167430b4c718b3a29fa614c37719610f4e614806307a5318e1a6833f0595031e0638016989703b400b4be38d0a2f8c09e4c4185960b3401e81c098370e8c60d4c19854a005a601cc710a5529fe3238a7e965709ec595827e97d715f43284b9f8cae312426d857d0c4a127c3284b899d4a10f25c2c0631a192cae03181e295fb34241684af78746306257ac10105a1155e1e386330aad2bb6291851f0ca12ac61ac82390a552ab674d8c4e954701740ee4a99814208fa549c3c509921202544c2bb06b12a0e28083a50cd9064e083819294ff19042954a7b847216da53bc693075129c617a868481f7132407d4a6b817210f22f7c5ef0b6d298e1ce835894bf0f1421b4a5b86ee37b252bc11909da0662526c375020e292605c8192947b25a40e08033086128de0dc852a9463177c2f1852a945702243ef4a2786ea06f411a8258944717842f2852a943f00a46da447f87da11fa488c94d12211cde1f8873689ab0fdc26a4a1983e6355250ac0491d5528462b08ea0941b012472c4a0987fa395a502c2011b9127fe0168b8890c70fdc43149f987ee2bb2128c1f504a127ce2af8d1c93db085469848138806204a38ec4030e391a061f886808ec701243b149d99d521ac24e2c5311cb523e600f88f8937313b47184071803a01c24d5c4ef1be903e61bb80f8934f0d946f849a388262bd20d4c0290351267e1008b9e9333081c6d142e9804a359206ec0dd05d105f60278d0281b305f406c475f828e1d7a331c4ef0cc524de1c5893691d30db4474413980d204e24c6c02b19d5261e0ae8e0e930b016c65c41bf807206fa4bfc0691b31175e0fa8d3a8acb17fc2b282690b5e175a4bcc17f17d525b61b9818e8f23153c3c8496980822caa4b2c2211bb125660358cd092a7010466149118a02314c4888bcd0aee19424a2c39117821dbc4a2494d872e38924a2c4ef0cc6066431b810d094d250e5d88191013a0412331c3910cc524fe1b684e10d762f140c48dfb17a124ee0e98cba926f13ac6f3493189de2f043b7819905be) (q (ReplayFast.packedGroup 6 0x24bc234849f1a2e3144577831b1d0911b600685e709fa216422380651dbe11b47368d5d0fa235641a980190b6e16e430b446d8bce13f4223806510b200340f386570cc217ec21c8edd1cfa33042368c490cda194c668834506760b441668329043a1eb45b88b3f04ce14623a9c4b50f0d14665638b71167e012428c875319d916de2f386150b3e16dc7704859801a296c2f385a115de314465f8821805e2faa3fac4b116451f5621b8d13088d0a9615288588c83153c6eb446d88da11020e0c7cf14ae1f52006c00d1cd1059e31982ca81eb04040b6400d89fa179c0b38657001a0e8c6ac80d101ea185c0e0857f03c6190437c41c18b72006413d834d067e16cc223846b08d235d434440f58bce03446ac84fd1a2e111a006c4fd0bce003422340a18c62329a006c5e70fea03d4006867109fa01943fb80d5014207045f287688383185c2a78aef03811fd62f387f51042059a3fac0630fe9208627e85e7088e179c27e865700ca15cc0c3841b0ca62d0a3d6ced9096612d446a4167956203440b38abf1ab219c42f385fb0f5a18544108b850afe309c0f181711bbe024c768808b1c660f242c58b49165e07f455d48218746356427e85ad04f60d3419f85b3088e16e400c84fd147a20843444abf8202042404547ad8bce0e8c06580d11ab213f430b8d671c1e2afc5c281e30f5a29fc6258ea6957f0e8c27e85e70c2e383c6b380cb01a216b413d8965069a0cfc55f859d164e2bd42954abf8b52312c410c63305a1059e07a8ab101a22afc0658d59074613f42f386170b7200640b38c3d0afe309c59582a3088e13f432b8b9b08620f246608e03002d059e2f384fd088e19c455880d1157e179c30b83a30b5a09ec2d98beb1ab228f476f8d53104204040b34beb878a10c251ec54f147a3b8255fc3a309fa179c33886151c1e2afc0f18ddf0f5a325c2234abf8bce13f455f844695eb18c457a4abf89fa179c1d18e0f1ace16b455f827b067e0d346ac8beb02022f3c0b78c3b05a12fae2f383a304f613f47078b271dbe16a4199863318c52c9e2f383a304f60cfc1a685ad1ace13f4707859d0f5a14ac199863118812afe2a48ba112d214ac084863109012ac633880f51aba10f42e5876894e3357421e400d801a002c06a458b8b161e1a07ac3a509fa2f242f380f509fa111c2f383c789fa2a0c1d28d530d0903d62f380cf01a613f454183a50ce203d41e38d31010a37b21e3c08b02120f2471486851da2022c6f38109054629c416483750ed103d61d284fd0d0a033c06485e7150619c455880f5085a10bc23883c70792132425f8473157e0ccc09e82cf054a2c9a55fca71025a30c416740f595620e9407a84c908620f2408e40f587ba2ac41d284fd0d0a033c2f38a830ce22afc5f58aed066604f41538631001e03d41678b27859a0dd40e04abf8bce2a0c2be86410bce1be430b4ab189fa179c33884470b3a165c1d284fd0d0a033c06985e715060f74689841b15622fac3188481020203d409e4ab1874a060432b82a30c821da41ba8ab095772db4771855b16e1050655d8abf03fe2c9a076c17702ea03b40a04cd19dbe304a3fac4fd19a21b6c1cf866c893f11042be849f0fe9312e0188c4b01210c3e430830f109d2e6e5cd8c0a82cf05bc410416582ca057c0b34cc980be3086019808e9737377c4ac4b0f89d230840cc4a8994fe19b215fc2bf1511208604983331992205c5b68b67161e2cfc5638b4908220b6c0a58820970f25a4768843081fb03f407682ee959f2e6c56781ef040e2b42567cacf03f62e1a5cdcb9b15aa07b45d34817902e12d44434ee396da2d5456d881316cd3b86032857d0a5618fc1f44edf8bce13f46ef839f07d2191c3364cad8b8e32b276ec0650afa39f424f83e898e3061c220449f893e1102261c125098612925a1c3e9088d21c603080631c811eb62f3839f09fa19b430b8d6718e11da63d687688fa313f45cf87f68f6709a41328b428ed31f443b487b310e129ae2e58a6a861f0c3c42d4edb871a390a5f5ce0917d6111a3d9c2830f65388627483831c411ec618a83110f613b6641884b110591eb676c87bd051e1eb276cc28505121eaa3b4c2830f8514863b4856f0a410d8e14f83629daf154c31a4ed5987a0bda363c0770d8e06b26f8c0591be2023257ec953038a0c162a78436802b00541824137802a04da393c2f51c5a36643938afc9d6f057c3424de79d6e379a768c0330115005600a801301a93b0622184289aab0ca40db808304490ab631382ac98e703dc6394a49823e3b021bcc379149134ee1cd8d3a928b13dc4a24c73816a06325fdc3610cbd04861778121002d1a262be8c728c4713fc3118a3086c708cc1b1868892770e6c0e9839109de24ec6aa82fe8a3f2fec2d8851e8dcf0dcc06242e3853e0dfc75d86e705c506ce0d98ed09da713245d54cbd88f632f423e425b8b72096a768c0b704ad189629386250949119623286289d9f13844d34ecd8cb20aac1ac4c2b97821dbc6154e0b8726382a765c3dd085d269e1898b95134d29de5eb8a769d9306cc05b825a8a3f147c2fc4bef872e2fba172c11505c93b1e1cb83b586e20ed20b9c08902e51dae1fe856d0ed53b1601781729b6b0e7c6da4ec387260c7c1d84e8f8ae614aa70dc1d3122a09f41a68e8e99633b0c48a4667832e043470d893b0cce) (ReplayFast.packedGroup 6 0x31a474c824b057e239c10689d6888b139c6268508870f1274332429d86920d2c32941c186d61972076c3690315033e5ca818a8077139c27484e510d1005607680150bd6174406784af0076003428181c10cf1077e23984368383378c26e85190f4e14243978bc10ede0e1c3c48c4f0fd903b65e980cf098200342818679002a17ac30880cf095e00ec006836f064e378c28c844501da05e426f836d0f4e1424397873117821aec0ef893f038223a43e4829d071a39d228cc4e709d21ea2222c4dd01da0db432f876d0de6142449284e7100109461c1891c83bf1aec47480a506ea09741a6893e81eb24fc474834d177903b63c987990f1e2c943c54015801a140c33c80f503be03b40678015001a140c18c844b08ae185c14186210b72006432984cb07be1be415386310c51077e00685030fa603d600685030cf203b407a822d002a0dbc1d78859089503d600685030cf203b400a8ca3089634bc59e87b881db033c00a885119aa205c07a80cf002a214420d8503163a132a067c0150ad609442db8de3194603b430985e30fbe077c0678bcf159d03b612887f704a215ac2db80ed0fbe378c28c40ed8ad60dd412885b7075e0d1c1a28de3074e00ec00a85fb0c2a21442a282590ae606c42d483dd07c203b4222428389a61132128c0150bf60a0c42b88510b8e17ac2db83a706320c941938e070ea60942141c00d0a061f4c2e385eb10f200542db8319064a302c14180cf95d22cfc0678e4684a32ba45b68251167d21e600685030fa6184c00a800d0bf6140c33c83a706320c942224857885e2146309844a8c4b13dc252456b8ad618945e747f782ea00ec00a844b00d216dc58e8de301d9199603483e88c471604295456b8c4a00342fd82af0a0615ac30886130cf20dbc1d786230ea62b1c3fb8b668c4710bc42c822d0c4515ae00a86250ad6199458e87ac8ad7112c1ee858b158e2d9c5f583eb0b4215aa3fbcb6d0fe710443fd479f906a12d446c4665802a17ec22586650b6d1c9e58e83e88ccb0e9c1b783af10b221e2312c5fb055e16dc1938319064a171c30886130bd6381c31187530fe625a421b4623885e0f741f08b870b161fca2e3c5b7064e0c9418c8519874e00542fd84458896302c43c82838ea60f742c542398a5608e472840cf91862b540fa8ad0814301243b8403b89fe0054006850317920e5c33c4015801a02f400a86110c2617ac22185e30bbe111401d8375019e315428c806100c60a0c3ef88f3167a06f429582a7194e137431b85030cf2378c31284af01410a0e309861106ea315403180610a3202f4281867906320c9421b83cd0a561964153845d194e136c31b86251d3212bc26e80a0819f00ec1ba85b7072e0ebc2db8397019e03240c080150c2200ec1ba84450bc6003418c8685086e0f3431183cf146230641418727194d0e1e70986650f3a0e1c3cf403b802a184401d45198c6618c42954193899210ba01dca5b0075028642b8850802b02842818015001a19e45f880150b960054281800d0cf20e9c1ba8193014217ec62a806100c610dc21e87f7078a13dc28c84cb08e605b228ccbcf0f5a21e215ec4d3088d005600a80a1001a140c6518678802b296c0c980a1017a00342818e6f0a3216e400c8c510cf20dbc6f183af0696194c00a80f50ea60af228cc61714b6064c737861508790af626e85190f4d064e0508bb90b6d034e1bb81928143205c57780d30a0600342db83a706de0c9c1d58319064a205c15e86170b72006452d85c70b82028426584f70ca6111c32c83e50a55028662883c5097e39bc7588527165614ac1a680a0857b2bbc30b85b90032296c2fd8beb15b632fc01b843517e637bc15e865306b21eb461e887895b710e44b48753165e2d9c5b68ac716e22b6c57ac411133d2b3e2c58ecb0ea5205e2db8325064e0e9c2818615102e10dc3ea842109ee132a40bc5fb086e1f542a383c509ee16a43d6857510f11d4e3a987fa854b117c15240d3801a140c06987d3864e19e2141c1bd050519be15380a081a7140c00680d30cf20c942e58ace85070dd4064818103760aec1618e2d05de3434293866e81a713fc28185b707560c6434280d30506132c24e8446850713fc3428a5b019e12fc09e800f197e3142069c5b70632034c1928e15074e17ec57a861517d621e440b87530f920a0c3e94af58b6e0c94567c4ff0faa185a531c18114c51fce56787f2957f387c104820d14712aee0788bb0956324fc3984a3d86be062a3f9cb67158e2db420887f2935716e400c492f8b021be248cc12b1c8115162a285490595230e0f9820d174d21e65638b71167e012413381f30ace349a3f9cb6d158e2dbc59f8b2f0a5e284400f8b1a8fb71f2c3ed82850fe521661c983951825214643c8edb10a1215e273891913560e3c1c58856904b139c48c47d185ba2202337c4650a5516de00685030cf115ae689856b00422d522b5c5fb0c2a344c5b78b550a7219ba28cc4e91c8614241c883890e5e230c7408824801b13f42f3800d0899127e6b684a288db0434587403b886e00ec21e446986520404769400d801a296c2f384fd08da111c0328469093e14642b58d588a33179c27e844700ca195c3fb8cd10872119c638449f89fa179c22385a118a232b430b8d5d0b7217046ac80190d1111a62f384fd088e019432b81811506))) (q (q (ReplayFast.packedGroup 6 0x1244316ca750ebe260a19ec2dd067a22cc31e862d1321128626984d7095a0d441a582fd094229a45178a0f134a29e416d88c0914f084c10e83d900f60fac26984d700be22a42538dbf06aa0d2c13d84d309ae129c1a882fd13a6270c4f38997137e277c16e848d04ce229a4b5c9d3081a273a454c3d902fa01ec10e821303ce273c4e189e7132e26fc201860d0aba039c4e386fd08e21cfc4f085310b190f6603d83eb043a084c1a5835100b60f646a982ff115212745688dbf050522a603d817d115225464a88407081a292a4a8ca4f08062a02454c213043a01ec1f583d91aa605f40f38a890ab215e44548a17146a2a7c54d82dd0c06099c0e586d50dfa1d3439f85149153084c1ec8a890af201ec1f5821d1aa605f42068355069609ec1a882ff151e284c5198a8b114b0b7443cc26711510f6603d817d07d600cc63383d8903b20741fb8403148d207653283f114951d3e1fb8a808cab19541f883fb149d19565348407148d0f661ec84a187f6274a1ecca69081a2992135c531151907263018ab482fb08844eb407b843a084c11081e706960d4456386fd04d628e450d83d9135a05f4536807b186a107455382ff103a0e1a0bec26b04422b1c109880f143501ee135822103ce2b1c37e821d1472084c50d83d9135a196432b865512c20994027817d039201ec2ac82d509422a9a32ac22104260874135887903ce2b1c37e8a391436196c1ab84d308862a942b382670396195416e8689154d195626b855308f10f66029872905b633b453681c9114a2a92135cac718d61bf410e821303ce0d2c1a8826b0e8230341ec82fd15d215842eb896b0caa014c66b8ced12a228fc51a874f088628ba32ac65909a6195c26b899d128e26a44da89af134a129402b865519da15dc4d849af8cb60d5c269857d0d122a242a78553134226bc53089b2935326a416e8d1b15dd25ae2eb856112d626744a38ad5136a0b746828aef83962694133844313612b5661a8c9f134925ae2b08cd719ca290c61a8c9f145d0f660f38213043a09ac3a08c0d07b215642b08ad5159d0f660f38ac70dfa196432b896b15d2175c0e782d515de0f642be84a1894219521eccc6b03ce1bf467681cf05aa196432b83d90caa15dc64f8a7287b3120c1ec89ca95df079c56386fd19da08745778951147e110c4078a2e95df079c56386fd19da31ac03d896f1566110c64f8a7895d3084c4df4ad586a20d2c109821d15aa0bfc32d865909ae2a242958a0b0aa628944c6897b0d4e127423c4ad58cb60d5c269857d0d122a242a78553141628745308a2492d7079c1108213043a2b1c1358741181a1bf432d865906ae134c32b800115aa2ba42be8c350942354c3448a890caa154c16a896b141633ac512496b8bae072c1338aef12aa33ac4b54aef9d82277a574c21315d12b561098ad515d3272c02b89be95b728bc02b8a0695ab084c10e8ad5137e270c16e89e695ab0d441a58213043a0bfc0f38ac70dfa0d5456a82790f9e2b6c2eb826712ce15e45448bff12a92b6e4a78269144215e45448bff14152b5610981e7158e1bf456a81cb137d2b5610989bf03ce084c10e826706a20d2c17f8ad109ae2b5420c8ccd08861a9c54d8a5918b2263a56ac213043a0d441a582ff117d2b4620e849d02c231b2563c73f043a084c11081e704d6275a544c65b0cb215542954a618a6e0ef2452c2650886258240eca1b05ba0d541a5857904f62a9413388a507c6022420e88a7103a2a542468155135a1a9c4c44879943628e432d83550cb20d5c269834b06a2155420c86890a562a9c17f857905ba09ec5528267114909ae32d865910f209ac2aa852b0af22922135c26b140e28b42b0875b958e3702135c65b0cb21d6c29585590af209ac6228a588eb7153c2a9875b0ac2287451286091b491d6e3ad8d73155521e65248a89159e298413188790236291c6e0860d14c929865308a2f145a14cc4f98a32959f157c2b08a0e94c3196c32b8a610aee367c2fc4a6190f22b3c5308a790a6627cc5474acf85ba36ec2998cff148d21e6507887914152a2632d86590aaa14ac2ac85771512164c3068a1295132a2456785930c1a2a3c68d8a64959f164c563c60d14652a265448057158e28d45218471138a2902563cd73158e2a0454f860d0ee12b1e2388ab70ee218345464a8994d235cc2388a74949331146d68a8a941314cc2988a5c936f017410b808e90d307d402b886891e7091c0d648c3809e07d4132886890ff01740198213011d21e629983f1198921a62b08c888a170dac2dd850a8fbf0e6c54446c7848e07fc363472b8586322a375c05b006234d2374c60514cd0c5e16d83170dd21bac37e872a8dd71bac37487550dfa1f7a28dc51b0c5d216662b8d0490af0b5437e8d04902f016404647f780361fda33fc01f0cfd200602487f783e601d2383c56d193916fe01387070b7d1f7e317851b19ad04460888389161d0b9625e8bc6853f0a7c17247d3873219d23d4c2a3063a37e23ccc371049d1e4e0c086528e4f1c9c2254789871e209238ec01f14111bce0fa871c8da30c8c52445ef81de33c211ec23d0bdd11961b28e2e85570aac232434186a600642dc834104b91ad602b86d08ccb043443f45c780c226da28ac55b0a2916de02b86b48a17137428540cf86be033a2b5c1831d9915161f282bc8497) (ReplayFast.packedGroup 6 0x196c1ab84d30a5a16240e286891426292c03d834b06a22cc413582c308e20bfc51a87d1153d161e2db830500f623fc47a89690bfa162429785871202172c44645fd8b6e23d42aa81c511de2a242bc890309a6196c1ab8689120e0c1447f88fb1512156403d8b31055e103430088fd08e2241430f862f0eaa1d040fa858c8b6f11d4201840b07d6144447d40e5920623bc1aa834b04f607d4072451180f6332223ac9d7060b152436b40e584ce21d203dc47500f6039418281c48957011c0a583d887b72e6403c407b80f60f6c072447580f6272a1edc5551396071632d86590c4501ee03d88e7038a039410a89d6839f34f403b41c581ca079c32d865907fe07142aa8c990b6e29220e2c3ff0abe039410881e7038a28b4454875a838b012c0f38681038a29740e7815702a2293c23a8980839f0ffc2af804b03ce0f5c38a869d00f107160f383ff0abe012c28841638cb2195c25540e5937e079c03d85ff0ac2073c0e289550e7e1bf42eb88df0bfa0b5463587410e52241429880e511fa058c47b83db081a23ea1edcc0d07b62a241de88f487b70b541ed890706aa0d2c2bc827b12061acc13383e311590f6e32c86571cc5058e32b805707f633f43838d19120d03962ff807b039e07140f3856112aa1cfc37e85d711be17f463587410eaa18844838ce511c622bc47b805707b623dc03081630e52241430f853105aa0d0c32b8d0911c22ec445887070c7620d442580e50c5d22c663c88fa915f127422186b386aa0d2c32b827b1206099c458863b115d17f60e58d0504ce17f447b46218c420b5417a86b311c5188632c86570c422fd447b8b91120525560e7807b038a17fc2b081e70c5a163429887291209192e47d840d11f918b630688fa895715f424d864a839f17fc0e7862d07fe012425548b38e2635aa316c1cf0dfa1cfc3698c0d0bfe15840e281e70cb222cc31688d99512230413584111b5922ce39488b291ab14cc2058d0a918323042088dc4918329942bc8d8f151522ce50488b30822102c52548b38ac2163c72e860d1495073e02485ff03ce073c20883ff114b175c6768a8b14ca110c4ad41cf838a196431685ff039e2294459804903ce17fc0e7873f19da175c52c89550886203c52348b38bfe073c45288a98e82303472e48a59412079c6dd47298cb218b20e7c0490bfe15840e2821f03ce33b43948a8b0c1a073c16182c1155e263c298801d0ebf163c6ad8800839f012467685d712ce15542b081cf05aa196c1ab84d30cae1d7c559868914e6229c3fb807912721e445548a110e7e31ac38381151362018445248a78d2a31ac68c87068ebf012467685d712ce2a2432c863719ca160c4d88065114a24e43fb869b0e8e27143af48a580921e4404e8aa91862284406d8747131e1a6c00e80748e5317fc2eb8a8903ce158402481cf038a19642bb88a519421fdc45388a90e52271445988c10f223b5c49e48c18cb23b5c55548b385862aac21a893c915317fc0f381c5009233e445248a780921fdc16a896f151e2504306807500f200740a1899305821e445bd8a110e7e31ac3838483022a26d40308c32914b2a242bb85790bae19644ab8a7919ca2694452869b0e8e27143168a74914b018402487f700ea249c00e809d1b9a260a3afced7155d1ca63048a108c5b0b0c76b45ff838a087c4eb459b8bfe299a172ca890af22a94120804914ce181454242df8cb2195c325864d09060b5439441c58c5a275c0e289c30686134c1a5835109ae152436b82df0b3215c42cd856f05fe0b943af84a302fa0ec4260882d117e0c44464475f82fa195c45f88d911aa18ec55c47359c322322172c35106960bfc2a486d70e6a0b9453c473587f205f4548472999ea1c1a0e2c62d138601ec47f8549038a23bc1aa834b06a215c42b782ff120e09ec45289028daf196c32c8e8e8c5b01ec2c2822c8bfb110c48145b787fe012c67c4511996635ca250c01b003a243a1ddca890aaa196c1ab84d30d1215e41dd8ab30bfa2dea1ddca890af20eec2888aa9144214bc024873d082612842398471131e1cd455745118bfa180454344a5803601d2250ca69149e2a6c2bc8a8887b3102c6d0433d8a5e3932172c355069609ec50788a514e50b7e2a481c58cb61964295417d86860d2c32b83af0ced039e32c86571be901ee0f386590696195c1a88213043a01ec0be83d905fa071473180e706a20d2c17e84d30cae135c2528526839328d41fd8a2e81cf30d40738a8908e211cc0e48a2f141e18b44d241c9986a039c239847107ee09ac2bb835106960bf432b852705ca1304567865705be1bf439f858d0bf619d40e442df86860d44166833d05be266c4bd8d3314490cf65038a3f15b633b216fc0570e5233b44d840e786a20d2c17e80e707e226845058a2d05b6282c1aa86590696195c5fa827b10f22962073cacf06a20d2c17e8a2f141e269452380e70a661bf439f858d0cb2180c53e8ca914e507161ec817d00f6087410981e7114e128440e84d309ae12b4019834306a215542388473059a07141bc82df148628a44da89930ebe2ada16fc34306a20b34567834b05fa0b7c503899d145e25f452082e10922035c2db88b301ca20fa16fcacf067a266c507897b144a0b7c24882b511650cf616e833d136625c44d28531056a187c2888d04867b039c36b86f1067a)) (q (ReplayFast.packedGroup 6 0x974072824b01fa001c2ff855501c20714326425d8af61932125c07b0bfe09ac1e2888681fb02842ff855500f6135c1db824a81cb03942a280a081cb174415e40e194e62acc2448a9a800f02842ff8007084a275a003c0a108ea03842ff8a8900f62cc44b4804104d60d2c1a880fd000e29bc5368a2f0b9615bc2b8857514e629e417f8a0f0c0a0b7445e400789a6001c08080e4800f0abc1a184d306a2135c166847104ba15c42d584a30b961c8c51d898b000e2a5a12eca3913122a5412e8a1b0afe001c553425d83e2346c5798aa70aee2a9207ec5ff014211d403d85550082134c26b83b70b0e11f40b580e598ea0242050c5ff0aaa01ec07e80a10b0e039412e82e50bfe2a242ac826b14da260c2b78575003a29cc4578a0e84bb039403d85ff0aaa02842c38b31058603f4544855912d20904135865b0cb2097453a89830a620074106860d0ebe230450787430e8e3264370869b14e60a5c71f807104c6255c4d282f11c2909762ff8555038a26fc2ff8a890c1a01ec59880e50aaa071410684d30cb60d5c34480a1058603f4070855904d6012412e80750d361d1c46c40e580f617fc07e896904822a242aa826b11ee0c140e2857911fe23bc306890303ea1f4464240a181fa17fc544855500f6196c1ab84d306960d4405088f711e20c140e286890af223fc47782ff120e0b7407240a181fa17fc54480a10b02272a050c0fd00f617fc4b48241151202841728a6d145e283c2b7820900921ba453940a181fa03842ff8a890ab209ac03d8585157e0eec1f780a1124e28bc507801b0c1a1f34024877104ce29e42bb8a72814316142ff8a890ab201ec4b482410aaa09ac32d835709a60d2c1a886890af20bfc30680a1082a28fc4578a06882b29243a187470dc21a6c14d87b100f10eee03d85ff12d209045448a6f147628742bc83bb0092299c55440fd87a2196c2ff86590aaa1ca42ff8a8901fa1054316860511fe15bc481441581fa0384135807b0c1a18142508aa9144210541f7895f085d12862ff8a8904d601ec2b78aa114360fbc4af893283bf140c33a40fd84d617fc54480fd03be03842ac807b094215bc2bb8aa114360fbc0f980a118fd128602585ff1512156413584a114420f5c739870e894303842ff855500f625a4135865b0cb207cc5798aa9154a1acc2e5888483bf0f443aa88fe81fb09ac07e81df11de240c0fa8af283bf16141e885ff1512160c070807b04d6195c025820d03be128403a801b085e0fbc34044a18d2a215c453442f95e624e20efc0e100f6287451083ef166e246a07ec58501c217fc544807b04d615dc07e804b041a077c50e83ef014236a20efc5ff00962a242bb80e104ba012c13581df100109762c285ff0aaa09ac03d801d01420fbc5bd898b0ee2161c51d41df84d63282050c5ff0aaa09ac03d801b0942161c05040fd8bfe2a242bb807b166209ac477890703ea015c3b888f10586241441589c481c317fc54485590aaa09ac03d84d30b72077c21780e111fe181c29780fd11ee111c2bd88ef03ea2e3207ec8ff06aa0d2c0e2857911de185c481827b0b11038603d85ff12d216e41aa834304ba1fe42a285ff151201ec598804109a60d4426b84490bea016404e80d5011630c407e8d0701c122264a7894705c225ba3fcc2bd0a8b01ec2ff8419199110be2ff854515110f7e2bb82bc83bf16e41ef81de814324cc48d89410142247a1efc5ff15120f7c18285790c2d0f7e2ff8a890eaa0f7a20ac1f314410f7e2ff85550cb228c430b41df83be01b42dc85ff15120f7c172860b0eaa10bc20a459b809207cc2cd4545860a1d521efc1df00da16e42c2860707be10562ff855504d601ec26b8885087a2afc395824a87bf16140ef806d0bfe2a241ef842e8497161c23e41df83be181c03d820d0ff21eda0efc07b0bfe1fe454485450aee15ec0ef84150842092c135865714da286c553860b03e6223c444863b19fd1fe62ff85450aaa196451845458bfe077c20a82bc83bf16e42ff8a8904d6077c18285790c2e15120efc1df0579151630587f883bf17fc2dc81df151209ac2b7857b13ae26fc4ba852f003a1d7a125c06d0b7217fc544807b166225a4135834306960d4421e88b103be11c416685450ade15ec12587b48a8b17fc2a28a8891bf160415e48b1878a17fa3afc1fb0ac218343af48af84ce1f32454c4d318e9223602f841d186a0244670816b060121de0b58090897729846068741097521d602d8e788fab099c38b47d184c6099c69788ee8f9b07cc0248d4510011d6e0288d6a8eab15bc15e474f8c260af2359c6b311191ca664c82bc8e47195c55087cd16f51ace2cb852a8d032bcc554400782aa122400387228c9b26fc0fc89c28c47053c59445fd809600740a8807685e7196432b857f05e619322c3c03d1add09ae2fe83eb00f6134c1358969151215bc2d585cb0fa909ae2c3826b1396188647383f3138d17fe03d843907de10da2fec9d704d6161c2dbcc7911f60ffc53245878b0e0164269826b0891161e1f5807b18411446534874f152909ae1f5826b0a22161a2c4c1f504ce21da135c5b7060a09ac52982e5860a15540e28a1b00f625a40f982e484d716dc208841304d616240fd8a4b0aaa071450945899496155454481c50af2284c5458a890ab2363c024873f0dfa0f44452426b8b6e) (ReplayFast.packedGroup 6 0xb842e885790a6a17e42fd8249048e258c4618a1c849314d432b889f10a6384c3bb86c31d46230c4df422981ca093c0b28195006a095c2698657088e11242e880bd0452092415ec89f1be6214a127c8a90329058e10081e9143503960ca84d318ca27ac08d8165032a058c127821701ca00d4003844e81cb058c072424f806a02440b580e482c700d432c834309a6195c26b816317fa02440b5850f05e60af41418dbf094e2fd4127864e85e7134c26b8d8b094e25620b1c8b504ae0d541a581e7042e058c5428aa11436091c30582e10886185c552827b06810b865428aa10c1614ec1238a1b12c2099402782970dbe1b7461686a5194a06b20b1c217137e22d410b803504ae0d541a58351057a09e41418dbf05c2224c132895b081a25740b1849d060e222444b42e1848e276a15ec3550696110c13d8299887a08a6269834b05e506560b2811b13d6001c0ca8299057a0b845968b9d13f608a447542e185c216dc10083bb0e821cfc6168c6b1886000400f8d6b11ed0eee10083bb150e2994304855f06090eee1008dac85c32a1455088ff14da14ec0ff83f907750af612b865b0a9a173c30882bc8533095c003865b0532153421a85cf0bf618441708b2d13f623ac4fa89171402083459b42e1848a24cc46e8999124d0a66003829b05c20a644fe8aa114de18344cc429985c2001c123860b13f608a64fa804b15cd06560b2811b13d6001c114829905c206544fd824715410b8600388eb048e24020cac9eb02360594114829905361044106860d032a0a6e4008a86853308a41e8800705360b845968a8711f6080429a801f0c120a6462142e18536095c47384110f890a6e114800713f62a1455088ff0c1614ec0ff801f035a1b2437086ef05360e9c22a85030c9d092600382e1049227f2170c247048a24d214cc6c5185a1bf43a0829905c215742c6429980922292114c257000e196c32c854d086a173c2fd8611125e08a414c851f165a24ac5458a1304ce229a28fc355069609ec31081f50a3d188600388ef13de288457a891a8a3f001c2b0851f0c4223ac50089170822099c00d87cc8c4314d4122887111b9147e439886f0822099c4814299800e27ec47f8933154a286c3fc82451905095e00383550686095c21a876282cb046c4eb843713d6001c43c8b2d149608040b28a8b0ab6180c3d88007165a08040b28a8b0c06156c525881d12a2102c47d805f02d60a6472f8dfb12550a660038b2d0a8238d20b2ca4b000e2cb432d86570c22059447d840b0532090428f8e9f04c62a346d986ff181a1bf43a087170c410a66205800705322cb2310c9c505c1059621c88a906aa134c1a5835109ae00bc3108165196e09e42c08959042e362c6bf81e3111a129a0b2c02f06a2135c04e8165011922a602f88a890f310dc4e38879116b001c4dd487993d6100c30688d70c1a100c30889df0ab61ec2438c411003e1d7a310c02f0cb6134c1a586570bf215e4224805905e7023475b8cae85c32a3c1798a12823727ac32d8659023615d410c852b1d221882124c249122d046e4f5865b06aa0d2c32b811b05c215cc221861304f217e2170c2e109a6195c43886d70c43151c21b42e186aa0d2c0b1827b06a20d2c66a8307137e188417089e68c4333544cb42e193be0b8443c411b93d622443a7822303ce272c32d84d30cae111c5c5856f0a8e17e43108263023626fa448c74f0b5521c630a850f0ce90d06133889085bb0b7445a4251862609420d7c1af04b107661cd823505462f6c5ec818506823ad400b887103b122c61cc8e96915f0d3419f82c8914f08041228dda8cef195c33b41af835e39f2001cd2d000631fa447c88f159207cc5a0488f841a07d455e46fb89be24b437d8486899f133c39843a986b60c4c1d4448786be121a442c3931109222e1ca85ac910b0c646ab45bb8b762cea42bcb8303fa08040f48ba48d1b1a3432f45bf8a7216fa400c007048e2cb23b1c3550ec51fe60ff81e904022b4a190c32117e118b61b7862c8fa3091c14c47b18a6600b41008b028ee3006430489d48ec7001c12c475586d209240c54743800e0d541a182588e530dcc1d7425184a22f0c476472382262c4a340c3a30d011ba637d83a88cd7003433546c7800e2cca359c2210b511a062f4827e8c5b0c6438c4607874a389204ac3270129130e27d84c28bff2f9c0c445f586c237222ddcacd03da2d1a2d9c4e70e3d162611081c28b070e5c6d845458a7623ca297c39f1c35128656f8b4c891713cc26d4489863a2462243c3850751033631580e3019911d60528bf91d3910be29d86c685db2134201848685cf0bb417344158b6216cc13f43e380ba352a1efc045082201d2172c04705c90eee025801f191d0c1629a858e85cb007c0a5820300ed097602487f70e020972135c36b0b76137432f425d8a72361a072c0e516da2d9c1fb8b5e81fb03f4586848d16c503f62458489162103960728b6907f62d72072c40d07ea2d82070c535040227ca050c56d07f21d8a03dc041000e3aa46d74007939e17fc03d8b3106860d440508007084611c423982cd02d6024a003c5ff1512001c2be83de800f17fc544807b04d6134c26b80e1000e222c44383e30945001e2ff800701fa2a2407288df0c99092e1b68bd51d39039607e80070bfe097454440e181fa001c2ff8a890496))))) (q (q (q (ReplayFast.packedGroup 6 0x13dc1ee844887b33a6c0cc43c185463832089c11309662c3a1ddc5f719550dfe1ca8bba86ab12cc2844351979238dc4a1434b8c8a18fc2954343896624921a0c3dd0c490cf62fb8af685ff0d7c2ff848685f32f045d642df86b63b3a16ec6bb178a39545f0865c85a30e1441241658be217b42954085880a059203fc08500fe005a15ec1f319d907ee299804903f636f41ec42b780421014024874a856b027401b8bca853710246ca4283828a0a6a127c5d7192a3742125c5b10af214aa004ce55001223a2117c8e91ce23a72115c3f900f108a62028db2838b017c20c865307d10686298851b1ae5065601e8b3482fb18341ed411b80661622072cb171b71001608d817d01ca0a0c002800706860d2c1a889bf1376270c0ca89cf0822100c47389c708e230d4165824f05fe0b744f3411b82fa03941418585000a001c0e281a10456193400389cf137e26ec4e1894b0a6a013c39e89e7186a272c26a811b05bd0716002828302fa19342c28007038a08ac44341c989ba139c34641c5800a0a0c0be864d01ca1614003865906860d4402c82271a9a0b2443d824b08e218d42a5843683430014141834102fb0724117805d03920adc4f58005050603940be834b06a2071415a81e70342001c4e589bb13be273c4cb853500aa218a0d0c34b09a6017415b89eb000a0a0c072817d06ae11240d089eb0cae196c15b8e590c2210f20e2c17d0cb6134c32b81c51cb2184422482d10879071602e817d0452079c15e81c50c06164c3a088b5185a0b444cf891f18b6243c384847312450b460178d10838b001c5398a01147e14d46628741185a397c62d8939131e00bc0e242bd93be180c2c989cb0e7e31ac17c894a84531614670802f045107264f580050506072407242b793d6001414180e502fa0adc2db82b7045f0a0c2c28005000e08bc55f8886856f27ac00280e5050605f4003834306960d4402e81c9075e193c69c82c9098e0174049808d03ce074c01a802f0e6a28b45178a3313f2247a0e4c17d032b272c1fb89ce82fb06542c085850392196437c817c8393185c0be419586a2256424d834b0b020e1c1808c130bd605f2072c0e5000a001c32c834306a2065400281c8856b1b6c18081dc83930724003835106860b2c45b824f13750a6e00f804700ed03960e48283000a001c07289f7146a293c102829b0e8236b4540429b800e27dc0168c0d18c22a02072c1c90506001407288b5138e270c4e5820504af14d46628741181a2be2072c0e5116907161ab834b013a2f2c0d040e581ca0724141800513d6196c32b81c5145a0a6c12b85fb0c06396451f4257945a0ad412b8611086d095e1008256856b080432d86571cb2095a14dc20106860d2c32b8a330c1a095c2f582d084af0adc51f41c58506072400280e5038a095c14d8959056a27aa15bc55b16110ad60168205090614b432b83c10e0a30343908741096e164c28185fb0ce90a6e0038355068629742a583bb048e096444e4257800e0d0c1a8862b05660b2c45b41c985062544002828301ca0724315800706a20d0c165829b13ee0adc15a81c50a9a2a5c12b82bc856b1614288429b87f61034532840d039218ac003835106860b2c0e2854d05362cb415a825711290af6123889483930af451a81c91482101c0e2855114590af615e83fb081a101c1bf833d151a0eec0e28a64877715442a58a5486ff10341fd837f0cb6196432a8a7514e6154464c433d857a0fec003855b0776195453a89f508ee08144c1833d185e316a1ddc2bd081a0dfe0e28a8d0aa2254215eca9d12a216142a881c50a21039614182bd01ca0a0c2c28005000e0af411583418c9a221a179c76d0d22119215ec28312d60d2c002800705061614113864d06a20af437582fd10fa265c4df82db13850af6002800706860d44164887b057a092a170c30b1d750b461d78c5d0cf50af632c84d70c6a154423d42b5856e103415a42b7946a0acc54e424f849e270a14ac1570ed50a0e4eb828305290ad651982b315190a564f58005052a0a662a38543086d0a56003865b0cb21b5c2958575052a08942d542958b322242141c9d713d600141a58343075e19dc32b86790e9e332c66d424f85662782125c007049627c450182b512ed092e63b82b3056e25f20e5c5430395092602e821b1a99072e30a85ce832b11dc2a882c90c69059617487010949058e024867e823715dc4ef40e58c9610442098a808157085c43b4005823627ac32d865909a60d2c26b816504ae065401a80e50b72153421a85cf0bf618441248005042e01741f1809102d6143c23e863517da193a002c00706aa0d0c269834b06a2135c13d80051266245c48d892b1272099c206892108e211cc168893d121e0adc4514005800e093c4dd8163004a09140558a1b04ce299c14b80051cfe1b7a055c309137e397c36486e10d461b1437e855b048a00941338ced03960a54002837f049602aa127c007154a280451082010a6a36aa124c11b02ca039421a89eb0cb6095c2a685cf0c2208a645a89df13ae267c48940e582ca065401a824f045226dc0724229806a134c1a58eb701190396072811b02ca22d412b83550696195c114826304f609e42e880bd08860af414d8247154229bc50e85350c1a21a2114c11b02ca065445a8163049e039401a82570cb6195c11482990506) (q (ReplayFast.packedGroup 6 0xe0058b77160a08340508151028a2d345888003168a175c36c869b07be2daa001c2f10422358c03381dd03c62d8c131855907fe000a050c20d01420fac0be8b6a814308346e8869518d6093c5a289e513ce015c030cb630b622daa02bc65312b1002e58289e513ce002c575805716c61b3c565801d00c22d1402781f31672010413b80691622051406b8a1500e22d3434b821f0d5a35dc75e406193ce2794358405796d6002c57580510a8e2c14030856f01d2028402b8b45009e1acc59c40578a8e015a050cb0500162bac02880e900c215bc565801d07f232345a2815303522d3410481630bfa010c3c186970a2605b461680a0835308646a840a193ca02820a9cacb160a27945b9815304561e0c59c816f008217fa074c3d113ca0fac212842115962dcc00e8c8d02a62d1403986970d2a30b463583d707aa144c07e80a180ce311c30a8b4d167207f467140618016141202bc21b1a6d010e1fc8c7e80172c1402b806100b201940318b1115962d8c5a2804f1672007406b81450086002c0f98a5116e602845a6821f1aa23af42b782af16fa03a43578cec814302845b540578a8e2c144f281a9167218545a2824b16e6108402b8221043e2b2c5a6801d02c628645be8b8b1701015e0d48b390082092c5b9842113ca18544f3827716c62e841588b6b168a0aac5be824100ad0aae0f881f30555015e302805714cd0ac62b78d5085572b2c14bc8771699092e4f389e504ee092c5b14277882e1aa2125c1a91672092c56589e50c2a2d140f98b0502a6007402483fd1a01092e0208221084a340a0d4cb6b009e2d140d48b731a462b2c7278219169a058c2388b05169a0ac456581a716fe0b3c50f877f009605b466a8b6283532c140278b45035208ac565821b006a023a115c4af00da07fc20781530f6a1e0c10c8176835312bc582802907d6109420b8acb16c607fc0a9804b045638ec217869716fa2dec6168ad904ee183c10c8bab169a1df43c282870351058e0ab815116e611cc582405388ce1102027c04f16b2058c56583f516c6092c575844316fa2dac4f389e50d9e2ddc01a841900be069c0e3844f00a610345b9424b82c62b2c4f383f516c627940278b590d9e2ddc5b5860d03d209942eb88a70daa2b743708435052e057e1238b7a809f2dac0278aeb07ea2d8c060816315960fd45b181e90ace18141258a4515ba00bc5848b77083e057a125c04f15d60fd45b18163159627944f3840308022ddc5b98cdb092e1102060c44316f9013e0b18acb0d1a2b74017804f04ca0fd45b1805f03d22dac3798b770ae6107c36986d701821b1436486a50dc2030c14b80970bf6182c5bd85430bb2092c15580168daf0fd45b181631596107c2b982471ca62dea369c3f516c6058c565841f00be15cc05e87268d1b15040f482b7848a0264288416382c62d642a081e9056e2daa0b1c04907ea2d8c0f4816316ee1a3467685d716fa1b0e2218aea8d1b007c3698c2d070f397c2a281cd95ba10d45bd4163803e01240f4838702c62bac1328d9b0d2e1a5461686fd0a8a07345bd8513086a33dc56e416387ea2d8c221816316f90e1e1c38b73081e2daa1c3c3f516c6105c2b9801f03d211cc1c38b05162201c40a28697143230b45be8d0f0a8a183c5bd44a1880a2daa1fac4a107ea2b2c1fc8b6a87eb12841fa867f96b219de1f68b6a87eb19dc25083eb006a07a45b583f516e6319c169847108e62c445a68b7f160a00a429fc0d7028e14fa250c67f159612845b5467f803e323233bcb770cee2ddc1fb8b6a8cef14d40f48cb4894307a42508e8716ed14ee41589f2894307a46d38aeb00b2128456e880f0d8a1bfc6d98b59086a2c545bd82230a7615141238b4d005206ac58282b308ee2dfa250c1e915e62df45228b59084a2e3c012856f0a8a36245bd8b7f0c1e17620afc1e90cee128402d808f011a088c0ad815f169912865b181e90942088c1698b73095203f444144a1962207a4250467783d2071c02f8b19011a088c5a68677162219ee18182db0fcd19de0ad815f972e2c12029c05f034e071c4f289e70d9e10645bb808f011a14d43ae822702be014c588416382c6199664a82bc8cb7180c2ad84111c761d242c78b63008e1d1c588869b056a01e4582814302a622ec24e8b728cab054c0a68b05056a2c42327c421084e2d6456585390042012c3a5464d88ba136a325c4f90e49003e007800b027918d60198d1e86871194604834282930d7c37a86f717821aec5d6814903110b8e1ad82e284c3014c130425186b609420cac007032912ae10784aa8c431004530430d80921fda14fc30d053d18560038d8c8bff001c4f645f9800e2cd215ec049057916de018887488130e8c2044249884e09221f1c21707c516c61fb875a8b33001c5d1411b8a92046a2c4c5c514f5157671b8be28aa3120c3fa42e386160b8a130c1f904c115361d18e448a97071c332452d86ee2aea11cca3104710bee0038e388407080c17d42bf800e0afa294c45b097e0d0228fc4f71d5d146e37485088a23009462f81ac880f07a41008ba8859712c449242c98636101a066c2cb019a0b2226bc24513fd13562748c4e89a713746e344b79d4614a470944a584d2099c57f449b88ce136a117c6bb178a08ba243c365134d11561588c5b02aa30da204c5e90cd9101e0e98c3887b7) (ReplayFast.packedGroup 6 0x27940098b63083601ac5b9819504122ce40018b5915962dac14d8697181a08a2009cb4d00162b2c10483eb1596012c0018b59004234f403a400b8b6e017471e82630aea2b8c1cd89e50b322ce40188b4d00062d6458883010552005c04b800b07d6107c5b1805500262bac04e8add03fa2912009cd2b07a9002e0188b008007004c565801d16ee000c6918b448007002c001801d16ee11cc5b980131596109400f86eb01fa12a4588804f167235c45a681f10a95007e00e8b7700262b2c00dc22100a5002e0098acb13ca279c367841900162dda009c9e513ce00745bb80131622006c5b1806904ed006e001801d16ee007c59c8d71169a279401f8013162217fc5a281f7009211cc5b9815701c6278c1fe802515d60ad45e58add012e006c03c8683052a31ec34b8695090a1a8437e8d0505b20b5c06c80a701520da41198338804b007c59c801d16ee2794001803f00262c442ff8b4508e62dcc1fe8d71169a07dc0ab890b1b961b62009c003003a2ddc2398b73003e2ce46b88b4d02ae01b4086817500262d8c25480fd0e762d1410a82091029004e001801d16ee11cc00f8b391ae201b4086817516e62d340ab803f13ca279c13b89d908ee004c5a28b7f03ee0c5c15789530d7a042a00fc003007e00745bb89e7003e2d8c4ec8050803f07fc001847316e60ff402583d1003e009458880fd029a073a012c04f168a000c00e8b7708e62dcc1fe804b003e00fc06d8c4700ce2d3400b871d012e1a5c34a86990d4230b435286ef16d6009457580430186114c28982870359009615a8d7d15b900761e2800b803a002c59c401d804a2b2c020800308ee2dfc00e80290a6200fc4f289e708e6015c5b98b630826055c2af8b290eca20b4588801b01de04040338add002e02c44a940258082000c01f805d00162ce42aa821303860404048400b80e22dcc00e8029000611dc5bf8531056600943658c2d0eae1d0400581a0804b000c23b8b7f0566176c0d5802515ba10d40af407188e6000a020c00308e60102029c04f167101065b9800b003a16140018477168a15845bf80290a6227944f38d7304c21cfc58886fd01b60104565805b02b61ad45b1846f0bae110457540418612221c036822c803b00a4001847716fe14c45a6801d16720104239821d04222dcc5658b45082601246dd875d0e7e1d143a38b7d0dfa1c8434d85d7061a2bac56e8443056a195407e84b8803b2d34001804f168a11cc02982171596007c00e800313ca279c5b980711622011c0a68a05085e0732038c0db130e057403382f1027a13ec660401d80a6014410b801c80a7014c56580a10052221a029c00307c601460278b448053000c0f38029169a010459c820703de2b2c1f18b44808315542c3402983ce000c01f820f040a07e45658b39168a18d42aa8101038500760508aca801710345b5400380a22d8c0058b7716d618341fb800b16ee00a459c8041003a000c575805900a6108c070847116fe14c40288b630abe01c42c740e183ce082c14b407180522ce400e80530846000c575805900821cfc047801d00522ce4028807116c5014e1e2805280f7327c5a240718426203c5a2405380a22d8c0058b7716e60fec3fd4051803a00a459c804100062bac0058b7713ca279c2218419038a2df42c08b4504ce2dac0288b73081a110422f8cc3115901464f389e500a500760018aeb00162ddc58289e513ce2b2c00e805100e22d8c03d841300a62dca03dcacb168a01245bb820d00ea1a5437e87d5018101c65658051168a002c5bb8b05003a0ffc646405180522ce40018aeb00162ddc582805116fa2b641088b4d02a208345b5841102f901460058b77041a180c028869b0e8e36dc5b5405180162ddc0148b39160a2dac106801d082238ec038807916c62c440a88d63169900a60018aeb00162ddc582802900a203a45bd807b0e8230b472f843515b901ee5bb807b16c603845b5407b95962ddc10080a1088601ea074cacb009e2d145bb82010052069c30485450d9a30b434d874101420c14141855b16222df456c8e6715c902862088b6a80a32ddc0288c2d0e82013c5a282010a6a27944f38b6b13e62d8c2c081c480a308041c3400380162ddc0018b390a6a080402880a1159610645b18b6b0b6233bc4f940a180a20fac0018b3900162ddc0228a050142073203dcb7d0ab6180c182405180062ce40278b4500162ddc1008b0500520144131826916fa01ec5bd86090a8a30b43a080e901422b2a074cb050052002c5bb89e513ce32445138b4d05aa054c5b18d9101d230fc5888b7f028e374a0a9c5350abe1632074cb4d00162ddc582897f08aa2dca050c00b16ee000c59c8201160a00a42a286cd0d3618240278b451b3601c44cc841316222d8c4bf8b7280f7000c59c800b16ee080429a8435056e2b72030c60d16d50146100805115ba10d45bd86090a8a091c6a74051840214d415b400380162ddc58280030002008c00e8add159601842aa804113ca084c02e807b07de1b1c5b18b7b0af62df42b2887f0ea20fac45940038aaa01040058b7713ca000c56580a10426017403d86c716c615ec0288b7d10fe0fac6b587110e1e2b743a683ef0aca2dea050c0031596002c5bb8061968a09942eb86d50db21bf43a687130e7e01840058b77168a07d44f289e7038a15e45be86030a29))) (q (ReplayFast.packedGroup 6 0x2c5bb800316b21d04606884d16d500e60018b59003e2b2c005873716ed00de00f8acb00162ddc0018b59007200dc39b8b6280732dac0058b770d361d1c6d6403796d62d340018b59003e2b2c010800b16ee14cc1ef84ab15d62c442218b7d0ab618042c882ed0e822b74606803716e636e415a8b04806f007c565800b16ee000c5ac849d12b22d1415a81fb00530544582401f803e00a4443401f8052002c5bb801f16c6004c5a2800316b2084c12b8b388053002c5bb80290057080459c402980262d1402e800b16ee000c019820b01c22d341db83e30901007e00f8013168a25644f289e71b2d007e0018b59003e079c0098b4504262ce40058b770e121d04012c0610b25007e5b9801d00262d144ac805d181633a4048401d80162ddc0018b59005e00cc56e84d71671004e0058b7703ea004c5b18b6b0037002c5bb800316b214cc29d40138036004c575401b80062d640058b770de62daa009c00b16ee15840018b590a66110c5be875d0c060004581400b80162d14029801d0036004c565800316b215240198c8116c6007c5b98427004a2c14014816b076e02442d48b7f00b215bc4c68aeb0b2a2df2014c0131596007c5b98cd91622109c00e800b168a19ec5a6402580262b2c00f8b7319b22c44213801d0036002c5a28d71169a0c0c16d81f110f9007e0098acb003632042578025160a35c400f85b7095100960098acb003632045b1801d00162d140018b59193e1c346068af0803f2d340058b4500262b2c00d8c8116c615b44b2811b06ea00744f3862316221a9c4c28d9314c5007600d800316b200745b9840116d5006e0098acb0016006c5a2401d87d6007459c8549003e303c5b1401f800619fa00ec01f169a0fac0018b59003a000c5ac802d00162d140f580131596017c2b98cd51a9a337c5888b050a7e2dfa00fc00b168a014c0098acb0446000c5ac85491a7e007633b8b628027000c5ac84a100162d140f98013169a000c5ac800b168a007c0148b0500562ce410f801d0092039429c8024805701242a081ed01c900a60098b4d00162d146b88052804b037c5bd401d80162d140f98b7d003e004c5a6800b168a012400e8b391ae22c143328d68803f002c5a28053003e2c440098b4d00162d14024800316b200846b8821f160a05140f980770d2e1a5460686fd131a0af45bf8b7d0e56037c56e825d16f5007e0098b4d16e6002c5a28cd516c6007c00e8b390a92087c0f982bd16fa15bc06f85a90c9e2dea00fcb7319aa2d8c0058d251689004e0058b450092000c5ac802103ee004c01286d90d361c4c506807716e6052c5888cd5003d00960058b4500062d64010802915d6009450a8b10804b002c5a2804903ee000c5ac8021005200945b180750d2a1a94575801d167233540348b7300562c1407285130e5900ae0058b45007a036c00b809704ca030a014c02516c6002c5a28443057a2df2012c00b168a07dc024800316b2008463e800b00f5007e64f8b62803b002c0284013800612845ac400b80062d64005821b159612840018b590016085459c801f00262c140018b590016086c565802104322d3410a8b3903ce366c1728aeb16220ad45228adc8027000c5ac800b04362b2c10c8b4d042a2ce45b584050405002e01280131596000c5ac800b160a00ac5b5840500522d34104803715b22df400e8e3b16c61de420d8176806f2dac0098029169a2b2c104800b160a000c5ac840504062ce42a4802513ca2bac02287b50ef205dc0b6841b0bfe2d8c73b80390bf611fc56e402980262b2c6238b11008e000c5ac8405004a002c582802b00e61a5c6068003077e2d62012c0131596002c5828151028a2d346238b108027000c5ac800b160a00ac4f285991672004c0128aeb15ba2dac0018b59013215041228e4b0a221a8c0fe8703169a0ba4169840116e500960098add13ca166459c857515c62b645be8b6b048a000c5ac86050e362d8c66d841f19d2024a009c00316b227942cc8b390a82017471e857515c60e6c16a800b160a00bc0098ad904da242458c8b0101162d8c1f58427023e2dcc58880550051004e575802f00ba38f42ba8ae30736002c5b5802500262d8c20f8ad70a2d004e588804d00062d644f28599167215042ba8ae305aa01740058b0507a20fb40148b73084e02ac0098090805303f4643401393ca166459c800b160a15d45a681710026109c66f8b7e804b00bc0018b5913ca166459c857515c601740058b05188e2d346ea8b6307da000c5ac81fd172d004e0018b5907da07f40b4400b8016120c0098acb0492336c5b985b701f9004e5b5800316b2008420280251622011c0148b391ae20b1c5a68b7f029614f40098072805307fc5b580251622011c0018b590a821014010874a804b2dac2ba800316b2279406d8c4700ce07845a6819504c6082459c802516c633545b9815700522bac15a88f915b900a60018b59080a0084022808500ee2b7434a80370d4a1d6400b402593ca019c0ca8b39188e2d34104800316b22dac202802100960f0a00fc7090d2d002e0018b59001635c459c8c471622007c56583e307d6107c5b1805507aa1c24386401f96d6000c5ac800b1ae22ce42a0802d188e2c44023840503fe1d2a009cafb0d2d002e009800b15962d341048b6b003b000c5ac84050f69004e0058acb169a) (q (ReplayFast.packedGroup 6 0x4f403183711c15018e002819d027a0dc4281806300b2054c1d78399072e071462a4153827a0cac3c98df080c7067409e83710a06054c03187fd15ca22c40e28ec9039e31520a9c19d02a60674002813d04820cac22d84f70ca6060400c88e5137a061c09b859b095a33cc4ee419d87b604f41b88e0b033a304c6c2419d83a2001409e8371033a0eba0e8c005027a0dc43298353003226f44a485b904ca09643eb821f0ee1073e1cb8192836b0cac11641b39116162411a84f702fa19d46da854c82fb08d40da81b303ae05f466141cd99560eec72441c58b9619d20e1c45b197a33320dfc7d3075d06b627b8371129a32ec3088c5483570e5c4a6813506620eba0cec3490ca5054e27b819d02a6018c0ca844682a706740a984470af606520d4c035006211ea02dc05b00be37f20d0c4f700d90676609819c82a707940a9419d82a615cc1164153845a054c1124195845a08942a48b8a832713dc342812f05dd063e5b681f5167d062e763813c823b047452f417d8ad614aa0bace09000905ae1ba825e82d306f42ce855682c7024c00a410b8c66042a0afc67913d10576281892880d713e4035415b879e02dc21d41538a92168a09ec13d00d312fc22d8069068104f60a98503000a19e409e415382ae05440a985cb14e1054e6ef85e709ee08d420483a30c7e191459582390b86054a0abc0050f25054e2cf861681eb1cc439c869301e900ae1ee84f7005638b4064844882a331bc0a6403f898213dc002803e829b27ac09e414b800a04f64f486528257060c6b24129865228aa08fcad9023d04863c381110f4d047e1518306823b17342e2852a82370e141d4410b879a11e2059c35b05c102b605680b2820b381c6bc88b081fb38941a281250bde395a07dca230c3102ce059801681cb08d407240f586c22f5c47640ef86ca062a074c37117dd012632b85010c9a012201dc4e30076039e3388e1681cb17dc2a6888a81c30e8c33540df8d7603d206dc3970e5103662bb81810a02195c2f68c03019b0f3421b40c78a6e18bc3ab851c818706c45db40c18c7a1bc428e40b5846a0e840c086570a0210242f485f306b216b431382f70ca1011605a8044815f30144bc80f3015e04c402540b18a1202ae117873081530c4455640a781723002050c1d30a5e02f4333409d86ea06c415180cc813300b43d640978d760db42708e550316035c011869e81230a8c18d893a8117138435c87670eaa3a72042c6c10ee6198c7598637021a221203fc39f0c92014a02bc18100ad01ee1b688e900f339c432f40779c263a0c75140758b3a1872039c45b128901c61af811909da0f62036c4c1007d01ae324840880930f341e7816500921132029c4fd00a501561cb84fb00aa160a005c45b0c4a04a409584c309ee128c0ad800b0856064c0c280e7198101a622d83db1d420ad46284067815e02d400b406187ce189202bc6570c95015615a868480a719a433685e70cf901460c78c7306760472027c3970239012e1d080c70339012626d845f05dd011e26e8508808b04140c6404386e60e5c1a840419a42110c1e3401389e2004a01fc65308b606140c1803f02520f9c6fe403f983e005c1e7847a807b123433140378cc20b5401b403981d6048201bc5270c760002016ca5f0b7211d4628402b87ba18946fb8d4308c2118c3098ec114620f2c17740298cbe16e452f402789fa368a012c2a51c6100861e284c901f6297c21c845f08ba1be4057807f0b2e10c200fc065192d006e016801a803b172c600401b9b6615045c9400d801a2432009c45b097a129a005cc1f1849000e02680990d0d00060058b7700062d64000840316d5000601280011596000c5ac802100361d1c34d8d9b15d61d046068013168a007c0058b770a662dac216884d088601d403c8add16fa011c32d8b11169a0ad4014401b80162ddc030802500162ddc0018b591abe2df40008acb004214cc2c7855f16c6006c03a8697181a235200dc0450d8500065b5800116f600745a2804f167200cc0058b770ac200940018b590c1a204c00d86f315ba2d8c575809d0f22095402f852d197d00060058b77003a2d142b0802500062d6429986090b1e230c3a0873f15d630344078b6316d63184000875d01810076012801f00162ddc0018b5913ca017401385590abe2d8c20e8b6b16e6183400e802b16f61f4459c82130d8e154c5bf81d10c4100ae0058b7716d61834012800316b2164c3a08c0d109a2b740158db3167100ae10983ee804f002c5bb8061004e00940018b5900162ddc2998b02804f00940018b5900162ddc299802715ba00b459c821307de2dec304858f0e8230341de4025806e2b2c0058b77005600945bd803d168a017401c8b7d03ce002c5bb89e513ce0fbc2a780330c822b740e186c704a609341058581169a2d8c17d82e70e222a8c1398aea807b002c0fa8b768073079c0058b7713ca279c10681f50402082c5658b4516722d34019825304e900960f3800b16ee000c5ac820d03ea08041058acb168a2ce45a6802515ba169c2df8aeb15b22df2012c3b716fe002c5bb800316b227944f381bf04ea2df42ad84bb16d5007e00f8acb004a00de005820d16ed00960058b77004a00e45b1803700062d6400f8acb0042002c5bb85330e8e1a6c01e8add16d60f7c575844316fa1d7c32d8b44807b) (ReplayFast.packedGroup 6 0x8e02680d70311000e2748bc112622eb40cd80cf05fe045c0118002821305fc07640dd878a3a3471186310df210da02bc491000100363ec800d0fc5005642b8b1f1679003e6908501074a2a641388bb3150500360078015074a2fb402b8015001e003408081090c0e0372084c375063a047a06ec5030cfa314c1d280530a020604576808702c9015e00a800f074a2fb4735800d801a0052007c015023a003c69080c919f6015c0c581090b8d015e28083a50016195c2ae400f802a04743c38a5b09ba14046908cfb0192378c1d28e3706de1e5c02b87ff001e03740ce8d991561070e3c6826b0f29059e0dc8166837b12bc74587ac823b00540de800b001a14040c085030cfa314c09885f1010e04720dec00d1cd506d6228850a818f12cc413402b919a12c44644015802a00ac72d87f0806f00dc3f5407b805a232200ac07b0056005452d8844802b005452d880a802b06f406381b5072e2eec6f184ff002a379c34240c794b6031a0dfc63b0fd5031e0de80c7037e06d43ff41bf822a18b442041bd8a0619d43738796832303b43ff40c794b6212a02acd4100aa064203dc1bf018e137c0df81bd0ffe249439886bb178a01ea0dec1bd0ffd031e1c784e709be1ffc04c84450f1214242e985d50c721cc45e2836d0392031c32e41bf830203b63298069000901e649287310d762f1403c80ec837b12cc258802d105d06d60c084ff0253194c0ba80cd8bc6021c51886f90199047e08f870a80571f643f1802b006229ac0c9402b836a00c4146828906ea01dc3cb88050f720ca4094802b0ff606ee39882ca836b0e04018807700160dd4272858b008e016c398830900561e5a098c5030f5a132c5ba40dd8cae060406e813106b106ce37c843c8363130473d41ad8d7e295a0d5c63b104506a618f8672834b0db416e4071861601c206bc0d7001104c6098823e829313745fd41158966139c1c5863b022a13344124115926e04540a4419d89ca0d520c9c28d1009062e1b8811f06321c2a0c3c72f1782295c45c413184e204c2050c39901423ae20b4cca3064a0392098c5251505047e0d8865706ea298c11b839f0546060468681bd037629fc0988a83023e06920abc08d0fb1055611d813282a701b4427414f869a0cfc166414b854214720a4c63b0929051e1c88112828324dc42d408d871a044a044c35f09be13a41c180890a12146c0468b0e827b301c13541378bca3a4a099c39b1935023e2f2808e825f075413e408986be04bc04488ed0d72053c17c412f975e0d7c044815511d90486199830f169d039e27c80e6820b0c6465140df86de351a05bc38f06c5028e43284b51021023e2cb861a811b051c2674071871201c201cc0f70071022626f8148809306040244037890600da043c6590c9901de00587fe80db0e6c164406387060f6202ec37503b1016e26e83610a3500fe26f835f0a3500ce3b986c100ed00c614287c8804b0c24015401d97920d1c051400b827a002c6ff813d0016140c0128371046a172c12c801d016e17ac0e68cc31116185c06881830bf10096281813d00160e541b88675067a17dc0d9400b827a002c14e83b4801713dc09e80250982018c01f800b064e005402d8033011e06b41ed400b804a00c426083dd0016070a01fc13d004a1e6401284c108b604f4031803f006202242d081b4807f13dc60981530c4900c601f80258062009409e80631cc2202402e81210ea50176031813d004a3984018880909ba146422d83710a121cbc3b7806d0f4e1f641c88e4301be02f41c98ec3094a04141d8403183160096012808708b604f403184f7002a00c425f852907ba333402d84470c22184c2f185df02d210a42958ce70c86309423e40319be2024c0d88325006202341f3805d10a2089a062c73100572f140624025810e04f40318015004a12fc0154025872e024c0d8832500620094099808c8057116c00a81a90055021e031813d010e19c440484dd0242018c09e87530ce2021c404812f0726146422d83710a121cbc3b7806d0ba21e9c1c88e430fb20ebc3d9831f020904be043813d00c619c426e80df0ea62024090cccf0f4d037e09087ea810f04f41b881ab027a13ec732839702ae12fc0c98087079210aa019c033006101b62228e13071e1e72018c031115e3782031c13d01be0dc409b8ddd00c613046e7806d025e05040a5413783be01b627b80df0cae01b206fc063027a0dc406f845b026e37640828718826f116c06f8063027a0dc424187b9168e052c1f583dd097e14a46668b6516ea1c1c3868715181a1a740c3819d076604dc1cb8393177d067617a8331037606f41608b211a522c1c56689a316f1061e1f58b3b0b76101c6d9842516b505065a380631c1214840fa8b78820b376427b8d2f1af60bc425640df80c6140c06f86751a5e04f427c81051b6a19242bd81e11c55037e28180df0ce904de59e81410ae2370a06fc063025e037c25f85ab0126223a06fc12f027a0e641b883af08b613dc03180df0ea614a466682f519e63822097c0630f71037e59f818f03d2383c6e18b2e818b380406f406380c604f46f2819d027a0dc40318ec3018a14a409740c5818a04da0a9cc13093d04be0a58063827a0dc4705813d0a06018c1b881be80c704f40ce806307560cac09781370a5104be27d8685025e0bbc05b8c5080c7)))) (q (q (ReplayFast.packedGroup 6 0x2f6c4f48c6f01c219e2042c01b00ee01ac157803f01f60384035801b00ee03ec157803f027e31bc03ac01b00ee01ac157803f1946041419280e501f501ae157803f00d6038400d82af007e01ac32b850300ea2f6c0828d1480eb0abc01f806b0a0624a400d806b055e05a401f406b80360dd4157803f046a0544281806b0b9601dc00580c302d62fa45db874300ea19e44f481330386048203ac5c9046a0e54651810517b20afc16182bb0a4e242426c8629144501ae00d8375055e00fc11a81510a0619d46ff806b00ee002c6ce81c313d204ca035c503055e00fc0a8801b0cea37fc1ba823500ee36744f48133022900ee0bd85090e5e2f041c88445104a3a8c75985af0ac618e424786e30d56026c219401b80d600ec52d80d700d612bc00d82af007e116c06e810b00ea1e7c2f484f9189218fc322834b0ad2177203ac06b095e00ec03a882706c2022203ac06b00360abc01f80850bd2039c1dc86710f5a134403a86310379021603584af007605444088819106a13741b580890f5a20c40148b25178a0214411408989ba0544408845b00662f140d2865d101618ac083847c80d700ec157806b0112296c26e8827012a202a04cc5e909f2312431f86450df208f41a58633079a3042044c01b01be01ac01d82af0112296c26e809907220314405409989ba20a4406809587060312044c06b0076025404481291061022641a84dd0111025626e831905460abc01f836f09d2142439787311a762f1440d81c1127e18ac614880c80d700ec0354089855e00fc27485090e5e1dbc5e08395185612dc137826d163901ae0a888108077296c04c80950076006c1b0850302a212d425982af007e028c2748089070602a44208849108e043c035867902620c545a740a38146219a04cca5b0076025425a807b1089025600d82af007e0264274809501120e0c26e804700b604447108113161e1cc41848315017a04345e2814909a603040878b0b1d5603c41e088c7110217a409740c18a6e0b4422285630c3e16bc060410f9082043c048883a821f2104425806b1091025601d801b055e00fc04a80e111a5025604c84e909ba1424398872f178204440bd803b072211144128eb3021e296c5e286bb055e211444d809511d2090c74e409980360abc01f80e102a221b401d84dd09ce142439c869302a20abc01f886110aa0b442fa828f0c6e054c42d403b80760264069c4b3017704243ff40999bc6137404c84e90a121cc45e2872f178200ec0bf801b055e00fc0a8850301a6041c07687ff0276044c4dc82a5066a02f4033865f0cba16e43158a5f099611f4240845d079a288c0d540999bc6006c157803f072a054404c866b10d9026601d817f02a2198408a80ed10cd00ee6f1814b096a00ec26e8099107a2104423836b09aa1afc0144099896a12bc26e809908b600b40d280bb117d052e6f1801b06de351c157803f072a00ec0a584e909ba14243988111045e210a0a5c4e909ba1424397876f17821cc4088817b0722051c6158eb31d4612dc70986630462043c05e826f012a2c7441f40958ac62f145e8861f178a0db474e8bd10dda14dc2d7814a8077378c00d836f1a8e006c157803f02a2053401d81150129053600d82af007e0dbc1bf8ca31bd604c40b140bb8d82135200dc0bb055e00fc09f801a81770abc01f8503003605342c5867d06fe02ea0a6c5030cfa006c157803f06fe05346f1818913a213f42fb8d59010e2dc45cf852515da148c3288b5f0b9e15fc2d28b6f031e352459f41899bc6006c0a682af007e140c2658d5914be149457685ce829b140c33e82af007e0dfc00d80bb8176328a098ce8d058a3a9205dc3a301da17dc6ac83531c0a09ea00dc1df029a04c41e28b5b07d6296c0a882af007e02ec0f3801b167606dc0e6839b18a2297c65f8188839b1ffc09d80fb0d162c4a05dc2af03be053409883c516b60fac52d8c5114be02ec1f78acd167607fc00d41c382761c8c07d41ab9bd209f40ed8568831709ac3e04189882a3a5207dc4830a4e00040d58834811f04dc1bb816704f209fc2f08c990c6628da03ac08f0df201d407d4167869a059c2b4415f863632c20a8c2af034600fa094c823164a20d205fc4dd017d00fe01f8786817f139424180d70a1100fe00c803f0fb2003405f411f8cae13f426d40bf817e378c08f8b4b022b216c08a886c823f13740ce8731023e29341178838823f13740ce8731178a21ac1358854807f00fc3c340d78132202a01fc0190fb2003405f811f070212cc2728a5b01ae00fc41c40d781ae047e43080bf89ba023204ac4dd106e026405840198ffe025408e8018812b02fc00c8cdd0a06025200cc11f017e04a400584e906de296c26e80ed00d20d3c3a9850902be1cc418c86bb178a054400c87550385057e26e84e90a121cc45e2893f038505463bd81110f81025633a8094823f1f640068129023d028e25780dd014504a600584f7025226ac5c4411f80162154143886a818b0db42748e43161e14246048022807f00fc18480c4817f02fc3ff411d89ee04a41ab81a0817f02fc28184f702520d24335815e81af0a1442a40bf82a2236c3ec8151051a233204bc4df071a13a45878e430a12013405f8731178a2f7404b40c586ea031402340cf89ba09ac2288506804b0dd41c184e909ba142401f80250e61) (q (ReplayFast.packedGroup 6 0x147c70e87ff164a1f7200ac48d0ffd000e0298797000e000c00a87bf0f8e39ac14982811ab21eac0e3863703a60b8c3e040158f2e014c00180151cd60a3c14882811ab21edc0e3863703a60b8c3f44015800e0182001c00700e61f2c3df87c7051a000c3de87c1052600543d54073800e018403980211cd60a3c14887b70fd20056191801480e70a44403406185221f82029c00f0f4d01464658057119d013e42e811d045e06ec42f400989620022020c4c91d420f8460f403d801e2182017c03d1d65008614280038166000c37a401592760d3448a400f80420e9428086570302001c0288cb91d5a012408f80871696013c00785b501fe24441ac83ad002a12040bb8c1d005e10fa00ac0510042060428080871d5a24441d28657000e32e408f85b5001e0d641d683d3009202142648041088e001c0b28195086e150c00a87b880a301440c080ed00420e9428086570302001c2818ead0092047c043845f06f601d402980610cfa314c2f880d90872194404f812305d601ca030c6571cd2018421b86470df101d675684c91cda39aa030c525055a360a010c02100c225343ff406180421ffc260845b024a0184003819f0192307c09a816f02e203f4041832c8043014401087c880e738c407f83cf1d8a10e2014c0290fd5008640480210f2e01cc0bc89370ee602dc0d187d880e72f343f5405781560b2a014c80900521fc2026c4b10ff500c601887d8807724dc4204029926e2ed405940238e5e1cc43b78bc5126e062c46240218346003200cc18308be047a004c1c90b7a00ea003c009055e001c00687a6801302a426e8008802f00844024009855e001c00c800900521f6400b8483050a008a00bc2af000e006400484b10fb20e3400d810109ca050c02b80168013137400d8bd3055e001c00c84e50a121cc435d87d9071a2c3c39780290036050c026828500122112026c38d055e006c0a1883d00130db40044029855e006c4b680070032013426e84b106de1f641c6810109ca050c03987a90c5600a400bc83d06da005c5e8407392da1374258814300e600a63cb838d09ca0da43fd8017005101ce25880df00af22743158a92809b13741578007003213942848731178a1f641c6801b06de25b40a1804d0f5218ac0e080c50f1901361c680c5071a2c3c08c878e800f001c00d81a317a620e4026807306be137c00381a300ea219c02b807880eb006c03983a7014501ce00380c080af12c40168864809b001c06140178ece1db45e08691002d008e015802d1089005e0cc80099782008c0cd40078036040403a83290012001c03987ff002e013426e838309d21424258805703321b045e284d30c562a4c3fd4057895e04340b98550809b005c1c1800900e6006c0808075000e0ddc044832909d21cbc3988bc1178a066c05e813702061a04293866f011e0d1407c862b09a5005e004807300360224274801709ba03942844017801201cc3ff801b020201d4003896d030d0026044807509d2006c0048469002e2f0403987ff09ba1cbc28484b1113a022c4234017803611a41c183a7065213a40808503175a01340cd810d017a0a940b8816d026e1304041807d07d21ffc00b823b0d0219e4293805716c9002603a84e90036026c039800909ba11a401585088013137400d8089012a0e541b780730ffe002403a832909d2040404c876703820dac315865f1b020b340a785b903720a9c5118617042a09ea04cc32902022f0404c804d14ae231a04dc00900ea13a400d872f0e622f045e2809b0ffe295c02688b909ba0282026c3290099028603a808900360ca4080836f012a02640e0862b0f521fb204dc00909ba116c00d84c10e622f140808bdf038102661ca836f0ede2f0461584b703ae040a004c4e909ba002428480730ffe12c441e8091805a2272039c089023a006a004c07500360ca4274872f178200243ff80f1009b0a8c1cd81d30da2049c17e8d55002e043411d8ebf032d00260448075055e006c0808143098203ec04c87310d761cbc5e084e9009a0e240cc819b001220f2026c07311310026026811700110226048808902161f22044c01b12da1fc2003c37706520224003870a81230abc00d80750652079c0a1850301220e9c33e8d9d08d22d3c3e481a10ffe028416a82a30736074c03682fd168e354c42c8b6481230244274809a81431fac52b86c1178a04143cb409b80ea006c28180dd09ba36742348509034200aa048c01b00ea0ca427481010e5e1cc45e0809107062eb40cd810d02e202f4260815f0ffe295c050889681231cc45e2872f1782006c03a832909d2038406b80910136037408340d781c21cbc5e08731003601d419484e9020202841c48a5701ae0662050cbc504d6231204dc09b06de0282081c1670c62053a044c32906ee0a8c3688089024e040c00b410f82ee05b4257846c82170a44402410784d62342001c4df0706000a07dc39b01f502561b78327012904165ee880481f7074c24440f194ae225a073c02d0ff503964b680210055038606e889a81bf20f444b81ad17a101d603a87f101bb384400d40d78ffe043466940c383462152060c1a30036384443040a997a6006a03ac0750f71028e2818d9d0341026e28180e1125102563388eb8811306140aa408582c233ea03ac28f0f91006e00d82af007e140c03a8d9d010a) (ReplayFast.packedGroup 6 0xc004802d0ea50026007802100321ffa001c009001a000c00e837100462fdc398802e8013004400485030cf2008c01389e9004a064400784b30066031a012c0250321009e011801d0016009c01740218966202a00cc021096a0062012c009096620d200bc00f107100460088025001a00242818003003a005c26f89250e621aec07780a5006e007400b89250e5e1dbc01589370e622f5c37d88b88057005c26f801d124a1cc435d80ef014a000c00680090a0600ac01bcc01038a37fa015c017003a249439c86930012231c05988d2802f0074272800f002e1374284872f0ede00ea008c011004b008c26f800b09ce142439886bb08ca1e1a008c0110016139c015802309be142401284df09ce142439886bb08ca1e02015c00b0046007449280278fe200961c2802a8047003c3cb4017801e005a010c00f1015004600683210005003e00780210071003e0068027004a0034008800f0072008c1c284e7062600da011c009004621b2013cd1d004b05fc0768039001e0c4c3ff84e5096600941c2805a804b00244038039001e002401240238072003c12880ba801f00340078011004e008c005803909ba1fc400684b3053e067439986b710b60dcc6a080db12f203cc071830902b2012a013c0230fe2003401f87a68047002c01c84dd001a003c0a380118ffe05fc008400f8072034c3f8800b09ce003426e83670a1207242dc80a7001e009c01f80230ffd003e26e85b90072139c0bf80ed14be1ffc0a3879b001e1e82008c5eb002100fe1b980ae807300e43c3401189ee2c740688010806f12cc02d4011888e05d409583e509b6019c23081b2801b00440c08191002200dc01f84ff0086003201fc0110302064426e8011006e0034005819d0e721a4c08d87f0806f1e1c008800b00062f3401b8076804b00fc14887ca802f002442540118f4e004426e80170f2e00b427487530161005e0088016802b13a400a4017800601dc3cb80ab005d00460bf81910d7a000c027878680172024004c0090022010400383750016005c05a800c802f1e9c02080070d7a005c02080070012172c03b8797004a297c026404180221f8a004c04100120572010c0210fc501063ec8193002d00fe26e84e506b60c4c259819d06f202e402d873101c60cdc3728bc50572197c0d3825a80731af4001401980d2211a008c03902120064008836709ba1ffc0ce8731178a197c2dc8049086d006601c8109002200e400c87ff04a21e9a00cc4dd0012140c4668861011a22ac27e801912523abc0658cc301a2011201cc03f0022050c00b8313055e00e201fc0110ffe0d0c3cb40398012140c03f80ed065e2702008c0110f0d00be27284dd00710046008800900a6140c11a8019027e19f42e5868102b6330a008c053005e004400b805300161ffc27284dd0f2e1f641c0802b007300fc284402f80a6308c00b805300161ffc3d38797005e039a00bc7f10013005c0048c1b0082005e00b80390346002201cc0390083011c0044039807201040bf8051032213740ce813d0f910106020805080a7000c3c340518f0e00240018047846a0dc41cc865709fa0eec6ac85f701a2222c2c4817d0a9a1f7c76a85cd035d007603b800280130024280801d0cae00340c080430ca61ffa021c34300861e5a004c047003a050c00487e2808f011c00e800b0ffe0d0c02786bd0f15013e26e8156808f007402384dd02fe1f643d3808d0321011e00e804180721f243cb82f304d500763c387d900822d2c00e80e9100a0a2c3dc4041803a1af43ec879700721e9c00e800b0ffe025c01fc02d009900e65a58804803b2d2c001881f00062064143883280230de40758039003a0044056401d89fe03dc075803905de007201ec1bf101100ce1c2802b017d00be1c184df09620b2c07a80c480570d943988a770e7100a618e805c804f0dcc02a4021828601aa004c2af007d000e004802700060242004c00907d6001400181a11141002602b80268007009c01687fb00a6009c274800300522d2c274836909be20240048020805306d44024027800625b43cb4021823a1ffa00bc0070fc5003e06787a480071fc43e4800302fe03b402984e900061ffc00b8291001d005e1c184e906ba1cbc39c8bc10d262eb40cd88ed021a02f4184828f002d003e0078046802f001c3f187b901661fac6588030801f005c0264003805e00a426f8021000602f40078033023a00f427e85e7088e01940208e6f01aa314421e87a3030a1704344802706fa00aa020c5e709fa111c0328019027e3564661857d079e0fa421c8437099220842e081ca807b00bc0078003004200a4019811d017a08bc3608ea3005a0142019c02d009d00be01087ef0052008401784e90f8606d403d402f804200f2015c02b1c8500a642280218f92014c3cb84e9000602f41c1819b1782022a00ac7730d821cc4017850880071fc4029879709be001c0018e6900421f2c3df8015147a047405287ff18a21f1407a82ca80430e0c26f800700c20a3c1428071004200a43b487cf064600545d78a3d01c6091408781b101062bf4040401589d21ae435d8bc10ede1cc40198bad0b6600542844029800e018475785eb089609f46c8851f0ffe115c734802900820e6c71340719cd21f6c3dd85eb0a3e38743ff80710fd9018673487e5051e0a143d787d90bd6))) (q (q (ReplayFast.packedGroup 4 0x7c02380290199009e01d800508ce00f4049800d11ca0142006c00d0f0d008656480171585003600687b88023009c010801115850106020804a801f15cc00740538ade003a004c46b0319000e004800280a3122c001404f8352000a026c7610005012e60a8002809313d400140479ac2000a022cc930005010e663800280831434001403f897a000a01ec4c7000500ee2628002807313cc00140378a1e000a019cccb000500be00184f300be3a2424d402d98ba000a007c2990b450006293800f000100ae14c8b8a802b00545a9402989322b8200acac5002a2d72013cac100322d42011c02500462b0400e8ac880471fcc5ab80210045006e00d8ac4804b008c5624013802600945ab801116c1009600e801716a1004e5ae8b5300262da2011cb6916a6102c3fd4021880a1fea00ec4030ff5006e1ff87fa80330fe43fd401787ee1fea00ac3f30ff5004e1f887fa80230fb43fd400f807a1ffa006c06f0ff5002e18d809c80130e141d486f50ede0c4c27782510cc6018c086863700261ffa003c97311ca05144ca4003900600340d1800300360074003800d06ea002c004800f00222fdc3b981408023005c007c003000e006c006800f00121374005801d06ea2c9400a8bf71081002600180070036003470885031b3a00a2001c7e30022) (ReplayFast.packedGroup 3 0x43471b8181003200dc02184af000a00543c380170e3e18dc00d879700ce002200dc4e1090e1f8c005806d0061005e01c87750d1e124c22c84da80030b540198000801b0034016401380260104002846709b627244ea80171399005600a83d1003200e42248059102e00d400e401587a200841e880148023014c026400f8022003c01140018092000200cc03d00590056022804d00322da400d8c168023004400a4021809600ac0264019804200643f98b60803f017c00ecdfb0871003601e803b001a00ec01e8093004e2b0400f85ab15920074012401f807a00ec049802711ca2b0401e803f00762b14008801d1592)) (q (ReplayFast.packedGroup 2 0x2e000800e801300f400f4003807a04e2000c0010fd600e40048019001a013c0018037007e01243ff88090fe21e1c1c287970f4e0b7c48e87e31782002c04587c88007003402787f100320024024880906c21e1c3d38a5b00061f8a004c0491012003402787f100720e1409a87ff09d600341ce8685025a) (ReplayFast.packedGroup 1 0xb401d8039000a00f4000800908e6126c0178003000e1e1a004c0090015000600080110025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23739 : (runProg 6 (evenMask 217) (s23739,get4 s23739 0) p23739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h64 h72 h80 h88 h102 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u62 := (R (R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124) u126 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s23739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4893 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1002 24),Z6388,(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z1829,Z2846⟩,⟨⟨Z177,(R (R Z5360 u60 60) u124 124),Z177,Z177⟩,⟨(R Z1199 u88 88),(R Z6604 u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R u106 Z2188 106) u110 110),Z3318⟩,⟨⟨(R u106 Z501 106),Z6012,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1409,Z7174,Z1409,Z1409⟩,(R u109 Z2424 109),Z3633⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6196,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2617 113),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4992,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,Z6436,Z1031,Z1031⟩,Z1858,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5496 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u17 17),Z6656,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2235,Z3373⟩,⟨⟨Z543,Z6062,Z543,Z543⟩,⟨Z1445,Z7317,Z1445,Z1445⟩,(R u113 Z2507 113),Z3722⟩,⟨⟨(R Z773 u80 80),Z6256,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z7555,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2673,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5135 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,Z6524,Z1095,Z1095⟩,(R u103 Z2021 103),Z3038⟩,⟨⟨(R Z321 u8 8),(R (R Z5695 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1347,(R (R Z6783 u16 16) u80 80),Z1347,Z1347⟩,(R u106 Z2272 106),Z3462⟩,⟨⟨Z564,Z6096,Z564,Z564⟩,⟨(R u93 Z1487 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2532 49),Z3794⟩,⟨⟨(R Z932 u81 81),(R (R Z6306 u16 16) u80 80),(R Z932 u81 81),(R Z932 u81 81)⟩,(R (R Z1735 u33 33) u38 38),(R u102 Z2763 102),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5265 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),Z6564,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2121 109),Z3211⟩,⟨⟨Z455,Z5964,Z455,Z455⟩,⟨Z1380,Z6953,Z1380,Z1380⟩,(R u62 (R u45 Z2339 45) 62),Z3547⟩,⟨⟨Z600,Z6148,Z600,Z600⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7455 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2579 49),Z3861⟩,⟨⟨(R Z985 u81 81),(R (R Z6340 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u103 Z1798 103),Z2817,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1006 24),Z6410,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z1833,(R u24 Z2853 24)⟩,⟨⟨Z187,Z5404,Z187,Z187⟩,⟨(R u24 Z1206 24),(R Z6614 u104 104),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2197,Z3323⟩,⟨⟨(R u106 Z505 106),(R Z6026 u64 64),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1413,Z7206,Z1413,Z1413⟩,(R (R Z2458 u16 16) u64 64),Z3641⟩,⟨⟨(R Z694 u16 16),Z6212,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z7495,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2644,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5011,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),Z6444,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z1865 u104 104),Z2942⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z5529 u60 60) u124 124),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u93 Z1292 93),Z6676,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2239,Z3385⟩,⟨⟨Z547,(R Z6070 u104 104),Z547,Z547⟩,⟨Z1453,(R (R Z7401 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨(R Z904 u17 17),Z6268,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7622 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2678 u124 124),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5180 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),(R Z6538 u104 104),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),Z3044⟩,⟨⟨(R u103 Z341 103),(R (R Z5714 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1354,(R (R Z6787 u16 16) u80 80),Z1354,Z1354⟩,(R u106 Z2283 106),Z3491⟩,⟨⟨Z569,(R (R Z6110 u16 16) u80 80),Z569,Z569⟩,⟨(R u93 Z1491 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2552 113),Z3800⟩,⟨⟨(R Z957 u17 17),(R (R Z6314 u16 16) u80 80),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u106 Z1753 106),Z2773,(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5302,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1158 24),Z6576,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u106 Z2165 106),Z3260⟩,⟨⟨(R Z483 u42 42),Z5974,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1389,(R (R Z7075 u16 16) u80 80),Z1389,Z1389⟩,(R u45 Z2386 45),Z3581⟩,⟨⟨Z607,Z6158,Z607,Z607⟩,⟨(R u29 Z1508 29),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49),Z3874⟩,⟨⟨(R u24 Z990 24),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u24 Z990 24),(R u24 Z990 24)⟩,(R Z1815 u97 97),Z2822,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4934 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1017,(R Z6418 u104 104),Z1017,Z1017⟩,Z1837,Z2868⟩,⟨⟨Z191,Z5427,Z191,Z191⟩,⟨(R u24 Z1216 24),(R (R Z6628 u64 64) u104 104),(R u24 Z1216 24),(R u24 Z1216 24)⟩,Z2209,Z3337⟩,⟨⟨Z518,(R (R Z6042 u16 16) u80 80),Z518,Z518⟩,⟨Z1419,(R (R Z7305 u16 16) u80 80),Z1419,Z1419⟩,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3647⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6224,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1569 29),Z7515,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2652 u60 60),(R (R Z4758 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5044 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R Z6502 u104 104),Z1042,Z1042⟩,(R Z1870 u104 104),(R u106 Z2982 106)⟩,⟨⟨(R u102 Z283 102),(R (R Z5585 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1321,Z6694,Z1321,Z1321⟩,Z2247,Z3422⟩,⟨⟨Z555,Z6078,Z555,Z555⟩,⟨(R Z1463 u124 124),(R (R Z7405 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u49 Z2524 49),Z3759⟩,⟨⟨Z920,Z6280,Z920,Z920⟩,(R Z1654 u88 88),(R u113 Z2708 113),(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5207,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1138,Z6546,Z1138,Z1138⟩,Z2047,(R Z3049 u124 124)⟩,⟨⟨(R u103 Z345 103),Z5749,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1358,Z6811,Z1358,Z1358⟩,(R u109 Z2318 109),Z3498⟩,⟨⟨Z579,Z6128,Z579,Z579⟩,⟨(R u93 Z1495 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2556 113),Z3824⟩,⟨⟨(R Z962 u17 17),(R (R Z6322 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,Z1765,Z2787,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5316,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1190,Z6586,Z1190,Z1190⟩,(R u106 Z2176 106),Z3299⟩,⟨⟨Z491,Z5988,Z491,Z491⟩,⟨Z1394,Z7085,Z1394,Z1394⟩,(R u109 Z2409 109),Z3595⟩,⟨⟨(R Z614 u80 80),Z6172,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113),Z3881⟩,⟨⟨(R u24 Z994 24),Z6360,(R u24 Z994 24),(R u24 Z994 24)⟩,Z1821,(R u103 Z2830 103),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4963 u60 60) u124 124),Z35,Z35⟩,⟨Z1024,Z6426,Z1024,Z1024⟩,Z1848,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u1 Z195 1),Z5453,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z6638,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,Z2220,Z3353⟩,⟨⟨Z531,Z6050,Z531,Z531⟩,⟨Z1440,Z7310,Z1440,Z1440⟩,(R u49 Z2495 49),Z3689⟩,⟨⟨(R Z747 u16 16),Z6242,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z7533,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2661,(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5070 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z6512,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),Z3011⟩,⟨⟨(R u102 Z293 102),(R (R Z5660 u60 60) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1328,(R Z6712 u64 64),Z1328,Z1328⟩,(R (R Z2266 u42 42) u60 60),Z3451⟩,⟨⟨Z560,Z6088,Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7409 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2528 49),Z3764⟩,⟨⟨Z924,(R (R Z6294 u16 16) u80 80),Z924,Z924⟩,(R (R Z1658 u80 80) u88 88),Z2734,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5248,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),Z6556,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2083,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z429,(R (R Z5787 u60 60) u124 124),Z429,Z429⟩,⟨Z1365,(R (R Z6932 u16 16) u80 80),Z1365,Z1365⟩,(R u109 Z2324 109),Z3505⟩,⟨⟨(R Z588 u16 16),(R Z6138 u104 104),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2575,Z3849⟩,⟨⟨Z979,(R (R Z6330 u16 16) u80 80),Z979,Z979⟩,(R Z1789 u33 33),(R Z2811 u39 39),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5339,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1195 u88 88),Z6596,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R u106 Z2183 106) u110 110),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z497,(R Z5998 u104 104),Z497,Z497⟩,⟨Z1404,Z7091,Z1404,Z1404⟩,(R u109 Z2420 109),Z3616⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6182,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2613 113),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z998,Z6378,Z998,Z998⟩,Z1825,Z2835,(R (R Z4864 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,Z6392,Z1003,Z1003⟩,Z1830,(R u24 Z2847 24)⟩,⟨⟨Z181,Z5376,Z181,Z181⟩,⟨(R u24 Z1202 24),(R Z6606 u104 104),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2189,Z3319⟩,⟨⟨Z502,Z6016,Z502,Z502⟩,⟨Z1410,(R (R Z7188 u16 16) u80 80),Z1410,Z1410⟩,Z2435,Z3635⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6200,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z7490,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2626,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4999 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,Z6438,Z1035,Z1035⟩,Z1859,(R u113 Z2927 113)⟩,⟨⟨(R Z244 u101 101),(R (R Z5518 u60 60) u124 124),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u93 Z1281 93),Z6658,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2236,Z3375⟩,⟨⟨Z544,Z6064,Z544,Z544⟩,⟨Z1447,Z7318,Z1447,Z1447⟩,(R u113 Z2508 113),Z3725⟩,⟨⟨(R Z774 u80 80),Z6258,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1594 93),(R Z7556 u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2675 u124 124),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5137,Z88,Z88⟩,⟨Z1105,Z6528,Z1105,Z1105⟩,(R u103 Z2022 103),Z3041⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5697,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1348,(R (R Z6784 u16 16) u80 80),Z1348,Z1348⟩,Z2277,Z3465⟩,⟨⟨Z565,(R Z6098 u64 64),Z565,Z565⟩,⟨(R u93 Z1488 93),(R (R Z7419 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2549 113),Z3795⟩,⟨⟨(R Z933 u81 81),(R (R Z6308 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,(R (R Z1736 u33 33) u42 42),Z2764,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5271,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z6570 u104 104),Z1148,Z1148⟩,(R u109 Z2122 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z459,Z5968,Z459,Z459⟩,⟨Z1382,Z7039,Z1382,Z1382⟩,Z2382,Z3559⟩,⟨⟨Z601,Z6152,Z601,Z601⟩,⟨(R u29 Z1505 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2586 49),Z3866⟩,⟨⟨(R Z986 u81 81),(R (R Z6341 u16 16) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1799,(R u103 Z2819 103),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4918 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),Z6412,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z1834,(R u24 Z2856 24)⟩,⟨⟨(R Z188 u72 72),(R (R Z5405 u60 60) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1208 24),(R Z6616 u104 104),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2198,Z3328⟩,⟨⟨Z506,Z6030,Z506,Z506⟩,⟨Z1414,(R (R Z7293 u16 16) u80 80),Z1414,Z1414⟩,(R (R Z2459 u16 16) u64 64),Z3642⟩,⟨⟨(R Z695 u16 16),Z6216,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),Z7499,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2649 u60 60),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5015,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1039,Z6494,Z1039,Z1039⟩,(R Z1866 u104 104),Z2946⟩,⟨⟨(R Z272 u38 38),(R (R Z5539 u60 60) u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u93 Z1299 93),Z6680,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2240,Z3408⟩,⟨⟨Z548,(R Z6072 u104 104),Z548,Z548⟩,⟨Z1456,(R (R Z7402 u16 16) u80 80),Z1456,Z1456⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3735⟩,⟨⟨(R Z905 u17 17),Z6270,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1639,(R Z2679 u124 124),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5191 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R Z6540 u104 104),Z1127,Z1127⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z3046 u124 124)⟩,⟨⟨(R u103 Z342 103),Z5716,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1355,(R (R Z6791 u16 16) u80 80),Z1355,Z1355⟩,(R Z2293 u124 124),Z3493⟩,⟨⟨Z573,(R (R Z6112 u16 16) u80 80),Z573,Z573⟩,⟨(R u93 Z1492 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2553 113),Z3816⟩,⟨⟨(R Z958 u17 17),(R (R Z6316 u16 16) u80 80),(R Z958 u17 17),(R Z958 u17 17)⟩,Z1754,(R u102 Z2776 102),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5307 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z6578,Z1167,Z1167⟩,(R u106 Z2166 106),Z3261⟩,⟨⟨Z486,Z5976,Z486,Z486⟩,⟨Z1390,(R (R Z7080 u16 16) u80 80),Z1390,Z1390⟩,(R u45 Z2394 45),Z3582⟩,⟨⟨Z611,Z6160,Z611,Z611⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2590 49),Z3875⟩,⟨⟨Z991,(R (R (R Z6348 u16 16) u64 64) u80 80),Z991,Z991⟩,Z1818,(R u103 Z2823 103),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4942,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z6420 u104 104),Z1018,Z1018⟩,Z1838,Z2871⟩,⟨⟨(R Z192 u72 72),(R (R Z5428 u60 60) u124 124),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u24 Z1219 24),Z6630,(R u24 Z1219 24),(R u24 Z1219 24)⟩,Z2211,Z3339⟩,⟨⟨Z519,(R (R Z6044 u16 16) u80 80),Z519,Z519⟩,⟨Z1425,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1425,Z1425⟩,(R u49 Z2490 49),Z3649⟩,⟨⟨(R Z722 u110 110),Z6228,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1580 93),Z7516,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2653 u60 60),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5051 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z6504 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R Z1894 u33 33) u38 38) u39 39),(R u106 Z2992 106)⟩,⟨⟨Z290,Z5592,Z290,Z290⟩,⟨Z1322,Z6696,Z1322,Z1322⟩,Z2249,Z3427⟩,⟨⟨Z556,Z6080,Z556,Z556⟩,⟨(R Z1464 u124 124),(R (R Z7406 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u49 Z2525 49),Z3760⟩,⟨⟨Z921,Z6284,Z921,Z921⟩,(R Z1655 u80 80),(R u113 Z2714 113),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5212,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,Z6548,Z1139,Z1139⟩,(R (R (R Z2053 u8 8) u38 38) u39 39),(R Z3050 u124 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z5751 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1359,Z6812,Z1359,Z1359⟩,(R u109 Z2320 109),Z3500⟩,⟨⟨Z580,Z6130,Z580,Z580⟩,⟨(R u93 Z1496 93),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2557 113),Z3825⟩,⟨⟨Z967,(R (R Z6324 u16 16) u80 80),Z967,Z967⟩,(R (R Z1786 u33 33) u39 39),Z2802,(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5317,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1191,Z6588,Z1191,Z1191⟩,(R u106 Z2177 106),Z3310⟩,⟨⟨(R u106 Z492 106),Z5990,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1395,Z7086,Z1395,Z1395⟩,(R u109 (R u103 Z2410 103) 109),Z3613⟩,⟨⟨Z615,(R (R Z6174 u16 16) u80 80),Z615,Z615⟩,⟨(R u93 Z1529 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113),Z3882⟩,⟨⟨(R u24 Z995 24),Z6362,(R u24 Z995 24),(R u24 Z995 24)⟩,Z1822,Z2831,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4965,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,Z6428,Z1025,Z1025⟩,Z1852,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u1 Z207 1),(R (R Z5461 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z6640,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,Z2223,Z3357⟩,⟨⟨Z536,Z6052,Z536,Z536⟩,⟨Z1441,Z7311,Z1441,Z1441⟩,(R u49 Z2496 49),Z3690⟩,⟨⟨(R Z748 u16 16),Z6244,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z7546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2664,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5085 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z6516,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u102 (R Z1973 u101 101) 102) u104 104),Z3018⟩,⟨⟨(R Z294 u72 72),Z5666,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1335,(R (R Z6779 u16 16) u80 80),Z1335,Z1335⟩,(R (R Z2268 u42 42) u60 60),Z3452⟩,⟨⟨Z561,Z6090,Z561,Z561⟩,⟨(R u93 Z1484 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2529 49),Z3769⟩,⟨⟨Z926,(R (R Z6296 u16 16) u80 80),Z926,Z926⟩,Z1712,(R u62 Z2749 62),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5255 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),Z6558,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 (R u106 Z2110 106) 109),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z5857 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z6939 u16 16) u80 80),Z1368,Z1368⟩,(R (R u109 (R Z2328 u101 101) 109) u110 110),Z3506⟩,⟨⟨Z593,(R Z6140 u104 104),Z593,Z593⟩,⟨(R u29 Z1501 29),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2576 49),Z3854⟩,⟨⟨Z981,(R (R Z6332 u16 16) u80 80),Z981,Z981⟩,(R (R Z1791 u33 33) u39 39),(R Z2812 u39 39),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5342,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1196 u88 88),(R Z6598 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R u106 Z2184 106) u110 110),(R Z3314 u126 126)⟩,⟨⟨(R u106 Z498 106),(R Z6000 u104 104),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1406,Z7093,Z1406,Z1406⟩,(R u109 Z2421 109),Z3618⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6184,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1552 u126 126),(R (R Z7481 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2614 113),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z999,Z6380,Z999,Z999⟩,Z1826,Z2840,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,(R Z6398 u64 64),Z1004,Z1004⟩,Z1831,(R u24 Z2850 24)⟩,⟨⟨Z182,Z5378,Z182,Z182⟩,⟨(R u24 Z1203 24),(R Z6608 u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2191,Z3320⟩,⟨⟨(R u106 Z503 106),Z6020,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1411,(R (R Z7200 u16 16) u80 80),Z1411,Z1411⟩,Z2440,Z3637⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6202 u104 104),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z7492,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2628,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5001,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),Z6440,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1860,(R u113 Z2933 113)⟩,⟨⟨Z247,Z5522,Z247,Z247⟩,⟨(R u93 Z1286 93),Z6660,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2237,Z3382⟩,⟨⟨Z545,Z6066,Z545,Z545⟩,⟨Z1450,(R (R Z7398 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2511 113),Z3726⟩,⟨⟨Z776,Z6260,Z776,Z776⟩,⟨(R u93 Z1595 93),Z7582,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2676 u124 124),(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5145 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z6534,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u103 Z2023 103),Z3042⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z5702 u60 60) u124 124),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1349,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1349,Z1349⟩,(R u106 Z2279 106),Z3488⟩,⟨⟨Z567,Z6106,Z567,Z567⟩,⟨(R u93 Z1489 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2550 113),Z3797⟩,⟨⟨(R Z934 u81 81),(R (R Z6310 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u106 (R u102 Z1749 102) 106),(R u102 Z2770 102),(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5274 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1154 24),(R Z6572 u104 104),(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2128 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z471,(R (R Z5970 u16 16) u80 80),Z471,Z471⟩,⟨Z1383,Z7054,Z1383,Z1383⟩,(R u45 Z2383 45),Z3564⟩,⟨⟨Z605,Z6154,Z605,Z605⟩,⟨(R u29 Z1506 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2587 49),Z3868⟩,⟨⟨(R Z988 u81 81),(R (R Z6342 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u103 Z1808 103),Z2820,(R (R Z4837 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4920,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),Z6414,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z1835,(R u24 Z2859 24)⟩,⟨⟨(R Z189 u72 72),(R (R Z5412 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1210 24),(R Z6620 u104 104),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2199,Z3331⟩,⟨⟨Z512,Z6034,Z512,Z512⟩,⟨Z1416,(R (R Z7298 u16 16) u80 80),Z1416,Z1416⟩,Z2467,Z3644⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6218,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1567 29),(R Z7500 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2650 u60 60),(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5018 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),Z6496,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z1867 u104 104),(R u62 Z2953 62)⟩,⟨⟨Z281,(R (R Z5548 u60 60) u124 124),Z281,Z281⟩,⟨(R Z1304 u81 81),Z6690,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2241,Z3413⟩,⟨⟨Z550,Z6074,Z550,Z550⟩,⟨(R Z1461 u124 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2522,Z3756⟩,⟨⟨(R Z906 u17 17),Z6272,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1645,(R Z2680 u124 124),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5198,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,Z6542,Z1128,Z1128⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z3047 u124 124)⟩,⟨⟨Z343,(R (R Z5740 u60 60) u124 124),Z343,Z343⟩,⟨Z1356,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1356,Z1356⟩,(R u45 Z2298 45),Z3495⟩,⟨⟨Z574,Z6118,Z574,Z574⟩,⟨(R u93 Z1493 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2554 113),Z3821⟩,⟨⟨(R Z959 u17 17),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z959 u17 17),(R Z959 u17 17)⟩,(R u106 (R u102 Z1755 102) 106),(R u102 Z2779 102),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R Z5311 u60 60) u124 124),Z141,Z141⟩,⟨Z1186,Z6580,Z1186,Z1186⟩,(R u106 Z2170 106),Z3263⟩,⟨⟨Z488,Z5978,Z488,Z488⟩,⟨Z1391,Z7082,Z1391,Z1391⟩,(R u45 Z2395 45),Z3589⟩,⟨⟨(R Z612 u80 80),Z6162,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7468 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z992,Z6350,Z992,Z992⟩,Z1819,(R u103 Z2827 103),(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4946,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z6422,Z1019,Z1019⟩,Z1846,Z2877⟩,⟨⟨(R Z193 u72 72),(R (R Z5440 u60 60) u124 124),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1223 24),Z6632,(R u24 Z1223 24),(R u24 Z1223 24)⟩,Z2212,Z3351⟩,⟨⟨Z522,Z6046,Z522,Z522⟩,⟨Z1430,Z7307,Z1430,Z1430⟩,(R u49 Z2491 49),Z3651⟩,⟨⟨Z724,(R (R Z6234 u16 16) u80 80),Z724,Z724⟩,⟨(R u93 Z1581 93),Z7520,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2654 u60 60),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5055 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z6508,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u102 Z1969 102),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u102 Z291 102),(R (R Z5595 u60 60) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1323,(R Z6700 u64 64),Z1323,Z1323⟩,Z2260,Z3430⟩,⟨⟨Z557,Z6084,Z557,Z557⟩,⟨(R u29 Z1468 29),(R (R Z7407 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2526 49),Z3762⟩,⟨⟨Z922,Z6288,Z922,Z922⟩,(R (R Z1656 u80 80) u88 88),(R u113 Z2720 113),(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5219 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z6552,Z1140,Z1140⟩,(R (R (R Z2054 u8 8) u38 38) u39 39),Z3051⟩,⟨⟨(R Z347 u72 72),(R (R Z5776 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1360,Z6863,Z1360,Z1360⟩,(R u109 Z2321 109),Z3501⟩,⟨⟨Z581,Z6132,Z581,Z581⟩,⟨(R u93 Z1497 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2558 113),Z3843⟩,⟨⟨Z968,(R (R Z6326 u16 16) u80 80),Z968,Z968⟩,(R (R Z1787 u33 33) u39 39),Z2805,(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5328,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1192,Z6592,Z1192,Z1192⟩,(R u106 Z2178 106),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u106 Z495 106),Z5992,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1396,Z7088,Z1396,Z1396⟩,(R u109 Z2411 109),Z3614⟩,⟨⟨(R Z616 u80 80),(R (R Z6176 u16 16) u80 80),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113),Z3883⟩,⟨⟨(R u24 Z996 24),Z6368,(R u24 Z996 24),(R u24 Z996 24)⟩,Z1823,(R u103 Z2832 103),(R (R Z4862 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4967,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,Z6432,Z1029,Z1029⟩,Z1853,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u65 Z221 65),(R (R Z5470 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,Z6644,Z1254,Z1254⟩,Z2224,Z3359⟩,⟨⟨Z539,Z6058,Z539,Z539⟩,⟨Z1442,Z7314,Z1442,Z1442⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3691⟩,⟨⟨(R Z771 u80 80),Z6252,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),Z7552,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2666,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5099 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),Z6518,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R Z3023 u60 60)⟩,⟨⟨Z300,Z5668,Z300,Z300⟩,⟨Z1337,(R (R Z6780 u16 16) u80 80),Z1337,Z1337⟩,(R u106 Z2269 106),Z3456⟩,⟨⟨Z562,Z6092,Z562,Z562⟩,⟨(R u93 Z1485 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2530 49),Z3771⟩,⟨⟨Z927,(R (R Z6298 u16 16) u80 80),Z927,Z927⟩,(R (R (R Z1733 u33 33) u38 38) u42 42),(R u62 Z2752 62),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5258,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z6560,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 (R u106 Z2115 106) 109),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z446 65),Z5956,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z6944 u16 16) u80 80),Z1369,Z1369⟩,(R u62 (R u45 Z2332 45) 62),Z3545⟩,⟨⟨Z594,Z6144,Z594,Z594⟩,⟨(R u29 Z1502 29),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2577 49),Z3855⟩,⟨⟨(R Z983 u81 81),(R (R Z6334 u16 16) u80 80),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u103 Z1796 103),Z2815,(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5353,Z175,Z175⟩,⟨(R Z1197 u88 88),(R Z6600 u64 64),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R u106 Z2185 106) u110 110),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z499,Z6004,Z499,Z499⟩,⟨Z1407,(R Z7094 u64 64),Z1407,Z1407⟩,(R u109 (R u103 Z2422 103) 109),Z3619⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6192,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,(R (R Z7484 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2615 113),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨(R u24 Z1000 24),Z6384,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z1827,Z2841,(R (R Z4867 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4900 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,Z6408,Z1005,Z1005⟩,Z1832,Z2852⟩,⟨⟨Z183,(R (R Z5379 u60 60) u124 124),Z183,Z183⟩,⟨(R u24 Z1205 24),(R Z6612 u104 104),(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2193,Z3321⟩,⟨⟨(R u106 Z504 106),Z6024,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1412,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1412,Z1412⟩,(R Z2456 u64 64),Z3639⟩,⟨⟨(R Z692 u16 16),Z6210,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z7494,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2640,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5009 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),Z6442,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1864,(R u113 Z2934 113)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5526,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u93 Z1287 93),Z6668,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2238,Z3384⟩,⟨⟨Z546,Z6068,Z546,Z546⟩,⟨Z1451,(R (R Z7400 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2512 113),Z3729⟩,⟨⟨Z883,(R Z6262 u104 104),Z883,Z883⟩,⟨Z1606,Z7612,Z1606,Z1606⟩,Z2677,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5154 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z6536,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),Z3043⟩,⟨⟨Z340,(R (R Z5706 u60 60) u124 124),Z340,Z340⟩,⟨Z1353,(R (R Z6786 u16 16) u80 80),Z1353,Z1353⟩,(R u106 Z2281 106),Z3489⟩,⟨⟨Z568,Z6108,Z568,Z568⟩,⟨(R u93 Z1490 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2551 113),Z3799⟩,⟨⟨Z936,(R (R Z6312 u16 16) u80 80),Z936,Z936⟩,(R u106 Z1752 106),(R u102 Z2772 102),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5300 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),Z6574,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u106 Z2164 106),Z3242⟩,⟨⟨(R Z481 u42 42),(R (R Z5972 u16 16) u80 80),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1388,(R (R Z7068 u16 16) u80 80),Z1388,Z1388⟩,(R u45 Z2385 45),Z3575⟩,⟨⟨Z606,Z6156,Z606,Z606⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2588 49),Z3873⟩,⟨⟨Z989,(R (R Z6344 u16 16) u80 80),Z989,Z989⟩,(R u103 Z1809 103),(R u103 Z2821 103),(R (R Z4839 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1009,Z6416,Z1009,Z1009⟩,Z1836,Z2867⟩,⟨⟨(R Z190 u72 72),Z5414,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1212 24),(R Z6624 u104 104),(R u24 Z1212 24),(R u24 Z1212 24)⟩,Z2205,Z3333⟩,⟨⟨Z513,Z6036,Z513,Z513⟩,⟨Z1418,(R (R Z7300 u16 16) u80 80),Z1418,Z1418⟩,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3645⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6220,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1568 29),Z7513,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2651,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5020,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),Z6500,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z1869 u104 104),(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u102 Z282 102),(R (R Z5574 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1307,Z6692,Z1307,Z1307⟩,Z2242,Z3417⟩,⟨⟨Z551,Z6076,Z551,Z551⟩,⟨(R Z1462 u124 124),(R (R Z7404 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨(R Z907 u17 17),Z6276,(R Z907 u17 17),(R Z907 u17 17)⟩,(R (R Z1653 u80 80) u88 88),(R u49 Z2682 49),(R (R Z4786 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5205 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,Z6544,Z1131,Z1131⟩,(R u103 (R Z2029 u101 101) 103),(R Z3048 u124 124)⟩,⟨⟨(R u103 Z344 103),Z5742,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1357,Z6799,Z1357,Z1357⟩,(R (R u45 Z2312 45) u61 61),Z3496⟩,⟨⟨Z575,Z6120,Z575,Z575⟩,⟨(R u93 Z1494 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2555 113),Z3823⟩,⟨⟨(R Z960 u17 17),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z960 u17 17),(R Z960 u17 17)⟩,(R u106 (R u102 Z1756 102) 106),(R Z2782 u126 126),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨Z161,Z5313,Z161,Z161⟩,⟨Z1187,Z6584,Z1187,Z1187⟩,(R u106 Z2171 106),Z3298⟩,⟨⟨(R u106 Z489 106),Z5980,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1393,Z7084,Z1393,Z1393⟩,(R u45 Z2398 45),Z3591⟩,⟨⟨(R Z613 u80 80),Z6164,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z7469 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113),Z3880⟩,⟨⟨Z993,Z6352,Z993,Z993⟩,Z1820,Z2828,(R (R Z4855 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4949 u60 60) u124 124),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1023,Z6424,Z1023,Z1023⟩,Z1847,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z194,(R (R Z5451 u60 60) u124 124),Z194,Z194⟩,⟨(R u24 (R Z1224 u8 8) 24),Z6636,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,Z2217,Z3352⟩,⟨⟨Z524,Z6048,Z524,Z524⟩,⟨(R Z1437 u60 60),Z7309,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u49 Z2492 49),Z3665⟩,⟨⟨(R Z746 u16 16),(R (R Z6236 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1582 93),Z7532,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2660,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5067,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z6510,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z2999⟩,⟨⟨(R u102 Z292 102),(R (R Z5614 u60 60) u124 124),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1327,Z6704,Z1327,Z1327⟩,(R (R Z2263 u42 42) u60 60),Z3434⟩,⟨⟨Z559,Z6086,Z559,Z559⟩,⟨(R u29 Z1473 29),(R (R Z7408 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2527 49),Z3763⟩,⟨⟨Z923,(R (R Z6293 u16 16) u80 80),Z923,Z923⟩,(R (R Z1657 u80 80) u88 88),(R Z2731 u101 101),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5223,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z6554,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R Z2055 u8 8) u39 39),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u1 Z408 1),(R (R Z5783 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,Z6918,Z1362,Z1362⟩,(R u109 Z2323 109),Z3503⟩,⟨⟨Z585,Z6136,Z585,Z585⟩,⟨(R u93 Z1498 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2574,Z3847⟩,⟨⟨Z969,(R (R Z6328 u16 16) u80 80),Z969,Z969⟩,(R (R Z1788 u33 33) u39 39),(R Z2810 u39 39),(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,Z5336,Z165,Z165⟩,⟨Z1193,Z6594,Z1193,Z1193⟩,(R u106 Z2182 106),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z496,Z5996,Z496,Z496⟩,⟨Z1401,Z7089,Z1401,Z1401⟩,(R u109 (R u103 Z2419 103) 109),Z3615⟩,⟨⟨(R Z617 u80 80),Z6180,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2612 113),Z3885⟩,⟨⟨Z997,Z6376,Z997,Z997⟩,Z1824,(R u103 Z2833 103),(R (R Z4863 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4976 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,Z6434,Z1030,Z1030⟩,Z1854,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z226 65),Z5472,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z6648,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2229,Z3372⟩,⟨⟨Z541,Z6060,Z541,Z541⟩,⟨Z1444,Z7316,Z1444,Z1444⟩,(R u113 Z2506 113),Z3719⟩,⟨⟨(R Z772 u80 80),Z6254,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1592 93),Z7553,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2667,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5132,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),Z6520,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3037⟩,⟨⟨Z314,(R (R Z5669 u60 60) u124 124),Z314,Z314⟩,⟨Z1344,(R (R Z6782 u16 16) u80 80),Z1344,Z1344⟩,(R u106 Z2270 106),Z3460⟩,⟨⟨Z563,Z6094,Z563,Z563⟩,⟨(R u93 Z1486 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2531 49),Z3793⟩,⟨⟨(R Z930 u81 81),(R (R Z6300 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,(R (R (R Z1734 u33 33) u38 38) u42 42),(R Z2757 u38 38),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5262,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z6562,Z1146,Z1146⟩,(R u109 (R u106 Z2116 106) 109),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z447 65),Z5960,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,Z6952,Z1370,Z1370⟩,(R u45 Z2333 45),Z3546⟩,⟨⟨Z599,Z6146,Z599,Z599⟩,⟨(R u29 Z1503 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2578 49),Z3857⟩,⟨⟨(R Z984 u81 81),(R (R Z6336 u16 16) u80 80),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u103 Z1797 103),(R u103 Z2816 103),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5357,Z176,Z176⟩,⟨(R Z1198 u88 88),(R Z6602 u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R (R u106 Z2187 106) u110 110),Z3317⟩,⟨⟨(R u106 Z500 106),Z6008,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1408,(R Z7106 u64 64),Z1408,Z1408⟩,(R u109 (R u103 Z2423 103) 109),Z3632⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6194,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u24 Z1001 24),Z6386,(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z1828,(R u24 Z2844 24),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23739 ok23739)
