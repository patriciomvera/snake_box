import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309943) (lf 57349) (lf 57349)) (node (lf 3825541129) (lf 131955086458956) (lf 3825541129) (lf 3825541129)) (node (lf 48933703852101) (lf 1130538761970434152) (lf 48933703852101) (lf 48933703852101)) (node (lf 110016382146554406048989228) (lf 1153029267886997542) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033271307) (lf 98967723868206) (lf 5033271307) (lf 5033271307)) (node (lf 4362461229) (lf 1130534357749841932) (lf 4362461229) (lf 4362461229)) (node (lf 14430134419) (lf 972852292208951304) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 17180524614) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 7379517370382741323804) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 1130531059885998102) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 8707601871202370748430) (lf 8389402717) (lf 8389402717)) (lf 141304358887647)) (node (node (lf 12886196380) (lf 139649252048936) (lf 12886196380) (lf 12886196380)) (node (lf 16980123837) (lf 1071957876786708536) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 140747555340310) (lf 15906709733) (lf 15906709733)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 86871887822876) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 1130493675550572552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127556839309448) (lf 5534689829625983565832) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104127393965) (lf 8781532985775163473976) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552835723) (lf 109963377180726) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 1130504671069667342) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 5534689831825006821388) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 140753326932048) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 963870386419851410) (lf 6715398556030482104350) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543159) (lf 90170355925028) (lf 4362543159) (lf 4362543159)) (node (lf 8523620447) (lf 6125057704176870785044) (lf 8523620447) (lf 8523620447)) (lf 141303419248833)) (node (node (lf 125905424130181) (lf 112161729380396) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 1130534361507938372) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 8781397866791225835556) (lf 7449927751) (lf 7449927751)) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 100066161770526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1130533257969762312) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 738665111048454152) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114734831) (lf 9076770962947600744504) (lf 17114734831) (lf 17114734831))) (node (node (lf 1215997190170861574) (lf 138551887888456) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702322573461) (lf 828747553519894548) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401673) (lf 7969732107153134878732) (lf 5973401673) (lf 5973401673)) (node (lf 140204310192311) (lf 1153052362329145452) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 7084324435803647606824) (lf 237595) (lf 237595)) (node (lf 1007677) (lf 828753601303609382) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348696) (lf 1098959680724140052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3383707)) (node (node (lf 100617059377319) (lf 138550143057966) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559295) (lf 138004682096710) (lf 17248559295) (lf 17248559295)) (node (lf 13282128667113555558440) (lf 1153029267752779812) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293521))) (node (node (node (lf 11208351879) (lf 117659019165736) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 1130494775330652172) (lf 7449468943) (lf 7449468943)) (node (lf 130856783528078) (lf 8560117987306438590472) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584211049) (lf 1098986069003206724) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161436819) (lf 7379409283991684235292) (lf 14161436819) (lf 14161436819)) (node (lf 31339772698647) (lf 1130538756333289492) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 1062926485121794060) (lf 1810643) (lf 1810643)) (lf 14020088513050675216444)) (node (node (lf 121506572181645) (lf 7527172394363048755240) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 1098969578946330662) (lf 2056363) (lf 2056363)) (node (lf 1925349) (lf 6789149499130388987926) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 2751782949) (lf 7527172402059630149686) (lf 2751782949) (lf 2751782949)) (node (lf 1468229559387750471) (lf 17181139024) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1925227) (lf 8781623046772594769956) (lf 1925227) (lf 1925227)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 131956428636256) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 1130537662727225452) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 1044926379995037734) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11476787339) (lf 112161863598126) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 1130538755796418572) (lf 7583834159) (lf 7583834159)) (node (lf 5973254165) (lf 140746615816200) (lf 5973254165) (lf 5973254165)) (node (lf 16577880243) (lf 140753058463814) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 7527172387765978988572) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 1098963531296833558) (lf 105015642742935) (lf 105015642742935)) (node (lf 761885) (lf 1153011674090078222) (lf 761885) (lf 761885)) (lf 9445881521099733975230)) (node (node (lf 15033958558) (lf 7379508371979579588652) (lf 15033958558) (lf 15033958558)) (node (lf 12684992669) (lf 140754334187576) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 9076861016248450646038) (lf 16443613413) (lf 16443613413)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 1130504670667014152) (lf 3154485291) (lf 3154485291)) (node (lf 1486246156249423882) (lf 8781316786604770230280) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 9298240007368015970476) (lf 972878680487936056) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552966797) (lf 139650191573046) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308920467) (lf 85221681266702) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 666609715362562060) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 8707908156658962727000) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675913) (lf 100066161770526) (lf 1543675913) (lf 1543675913)) (node (lf 4362543145) (lf 1130522264732368932) (lf 4362543145) (lf 4362543145)) (node (lf 8523603999) (lf 9076536755975767752724) (lf 8523603999) (lf 8523603999)) (lf 1157564758318907584)) (node (node (lf 810742502202318980) (lf 9372026947921477763116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953575599) (lf 1130538759554515012) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 828752496087728164) (lf 6912794663) (lf 6912794663)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 1130537656016338952) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1153011673687425032) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 9003074058645175894072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 138552156323916) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 85222083837972) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 9076536751577721241612) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280234678) (lf 1153056760912593012) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1269907) (lf 7379481348182792060968) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 91269867552806) (lf 1548467) (lf 1548467)) (node (lf 15101321433) (lf 1153049057888632852) (lf 15101321433) (lf 15101321433)) (lf 3293449)) (node (node (lf 127005875314855) (lf 105565196386356) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 138005219033158) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404841) (lf 1062939679261245476) (lf 132506789404841) (lf 132506789404841)) (lf 3539285))) (node (node (node (lf 4899020807) (lf 139649252048936) (lf 4899020807) (lf 4899020807)) (node (lf 131403384971407) (lf 1130511268005314572) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 1153022668803866632) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194641) (lf 9002983993249698086980) (lf 7584194641) (lf 7584194641))) (node (node (lf 3557007381) (lf 7895963154052764991516) (lf 3557007381) (lf 3557007381)) (node (lf 65424633159703) (lf 1130493676490096662) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1153040261258608652) (lf 1827027) (lf 1827027)) (lf 141304224653533)) (node (node (lf 10551960982613777399830) (lf 9298059825442386935848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 140754334040102) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 828744800177422358) (lf 1990891) (lf 1990891)) (lf 3522845)) (node (node (lf 3825541159) (lf 9371909859828724056118) (lf 3825541159) (lf 3825541159)) (node (lf 1468229559387742214) (lf 1130533263338471512) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906726059) (lf 9076843009546522525732) (lf 15906726059) (lf 15906726059)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 698134917183275016) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874249) (lf 1130537662861443182) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823949) (lf 1153049059096592422) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 138550143057966) (lf 1155085) (lf 1155085)) (node (lf 7583834153) (lf 698140415144149006) (lf 7583834153) (lf 7583834153)) (node (lf 12544308438262711205908) (lf 9002983960264349253640) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389566579) (lf 1044953867785797712) (lf 8389566579) (lf 8389566579))) (node (node (lf 118208171532435) (lf 9298239962830412316700) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 140747891458070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 140747018469390) (lf 15101305037) (lf 15101305037)) (lf 141304359002337)) (node (node (lf 10773348927599370633253) (lf 9297969755648862617644) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1564735) (lf 138001863278660) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1153056754604359702) (lf 16443547813) (lf 16443547813)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 137997836664840) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 675614715594063880) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 140749836959800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918828892453707914) (lf 131954281152576) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 1130534357884059662) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108004270019068054) (lf 1153002877862707212) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 69826975031351) (lf 9076861052532334362712) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972877321) (lf 9298077834343338311710) (lf 5972877321) (lf 5972877321)) (node (lf 106115288703145) (lf 1130533259848810532) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 7969822183543728963604) (lf 1827031) (lf 1827031)) (lf 3195139)) (node (node (lf 1026919682631049348) (lf 7896026214343152943150) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292319) (lf 16844980294) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 8707691955289546227748) (lf 16577847527) (lf 16577847527)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 139648580960286) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 140754333794312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 747672310303211528) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 107757508804676) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 1835104) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 1130522263658627092) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564376776) (lf 7969822179145682452492) (lf 14564376776) (lf 14564376776)) (lf 1024123)) (node (node (lf 10478164998020038606868) (lf 7527082322370501181480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 972868789379727398) (lf 1564851) (lf 1564851)) (node (lf 17248821465) (lf 6789140491931134230550) (lf 17248821465) (lf 17248821465)) (lf 3293453)) (node (node (lf 127005338427527) (lf 109963242962996) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907840344261) (lf 138003205521488) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474212521) (lf 1044925280483409956) (lf 128108474212521) (lf 128108474212521)) (lf 3391835))) (node (node (node (lf 92368171745412) (lf 105564659515436) (lf 92368171745412) (lf 92368171745412)) (node (lf 131404458745999) (lf 137998105182220) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791060552) (lf 8560172030501967134728) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419363561) (lf 9076861041537218084932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626131) (lf 7527046286976412385308) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 1130504671606538262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 1153003977508569102) (lf 1728715) (lf 1728715)) (lf 9445872513900345000124)) (node (node (lf 14966579351) (lf 9298077839840896450600) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 138001057890360) (lf 4094074909) (lf 4094074909)) (node (lf 7852597349) (lf 9076626829067826954262) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 57728185999399) (lf 109964048269376) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 140754334449752) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 1153052357497307172) (lf 1941613) (lf 1941613)) (lf 3244397)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 698139315229851656) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1130538762775740532) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 882806687403638840) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797112474035109892) (lf 131953475846196) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1369155863667114024) (lf 1130493675953225742) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 65426915254295) (lf 1153052355618258952) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 1108004263508508752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 7527046288075924013086) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 828752501791981604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 7231799298206673846292) (lf 14832738461) (lf 14832738461)) (lf 141304358772929)) (node (node (lf 95119098552453) (lf 8855337969871575646252) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 1130531062973005892) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 747687703466000420) (lf 7449944167) (lf 7449944167)) (lf 3408193))) (node (node (node (lf 13221601413) (lf 92369580261406) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 1130522262853320712) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 6125057697579801018376) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 1098979471933440056) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448981879698046982) (lf 112163608428616) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740181) (lf 738675560972320788) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 6789140486433576091660) (lf 6510288983) (lf 6510288983)) (node (lf 140204310421687) (lf 1153051262549065832) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5973155861) (lf 138549069316126) (lf 5973155861) (lf 5973155861)) (node (lf 105565532897448) (lf 1107975678689460260) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826975) (lf 81369229738004) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 10847144912193109426215) (lf 7379562416274619760686) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 17114325151) (lf 138004279394374) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 882795692287361060) (lf 1908841) (lf 1908841)) (lf 3260747))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 698140415009931276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845455) (lf 7231952413996934955016) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946281) (lf 140750642266180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 2064508) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 1130533258775068692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 7969876222341210996748) (lf 761939) (lf 761939)) (lf 2056435)) (node (node (lf 12684861589) (lf 100066832859176) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 1062940781927301158) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 7969732112650693017622) (lf 942181) (lf 942181)) (lf 3277079)) (node (node (lf 1035923583082487942) (lf 131953475846196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112163609419908) (lf 138004547862608) (lf 112163609419908) (lf 112163609419908)) (node (lf 8855486620552901755048) (lf 1107975676206120996) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993))) (node (node (node (lf 109962438189190) (lf 131952938975276) (lf 109962438189190) (lf 109962438189190)) (node (lf 1071961176664260750) (lf 1130531059214909452) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755400) (lf 972852292208869384) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541480) (lf 127550328799302) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 98966516703378) (lf 9297933718055750565916) (lf 98966516703378) (lf 98966516703378)) (node (lf 105015777091751) (lf 137998776188950) (lf 105015777091751) (lf 105015777091751)) (node (lf 1663131) (lf 738668408912248846) (lf 1663131) (lf 1663131)) (lf 14093884496544902529118)) (node (node (lf 12953313437) (lf 9298122875837170237480) (lf 12953313437) (lf 12953313437)) (node (lf 8389107741) (lf 1044936279022436408) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 140747555258390) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 7046766629) (lf 117661166649416) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453641) (lf 1130534363923857512) (lf 44535120453641) (lf 44535120453641)) (node (lf 68727060930605) (lf 8560118003799113007142) (lf 68727060930605) (lf 68727060930605)) (lf 3195253))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 9372026965513663807564) (lf 7046897705) (lf 7046897705)) (node (lf 57729796874309) (lf 140754334580840) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 1044926379994955814) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 1098963530625744908) (lf 7583686701) (lf 7583686701)) (node (lf 16309182611) (lf 1044909887320621064) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 1044953867785797702) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080563219) (lf 7527136358968959959068) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 1130533258909286422) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 8781388847497343172622) (lf 6510321693) (lf 6510321693)) (lf 141304358887615)) (node (node (lf 15033680028) (lf 9372080988917983051816) (lf 15033680028) (lf 15033680028)) (node (lf 12685058221) (lf 1130534360702631992) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 9076770944255903072278) (lf 16443580645) (lf 16443580645)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 747682759421771784) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296242312) (lf 6789068426640514777096) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9298240007368016167116) (lf 9002893914660080746552) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 95118293049477) (lf 131953610063926) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 1130511268139532302) (lf 16308936883) (lf 16308936883)) (node (lf 135804653084887) (lf 6051198665889813790732) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041812513980596) (lf 140753461166160) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 7379508364282998194206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 137999715713060) (lf 3825655849) (lf 3825655849)) (node (lf 6510338079) (lf 738671707447132180) (lf 6510338079) (lf 6510338079)) (lf 1157564759124345056)) (node (node (lf 99517413499013) (lf 9371864818334892130348) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 1098986071620747332) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 9002758795676143108132) (lf 7449927719) (lf 7449927719)) (lf 3178821))) (node (node (node (lf 1105927) (lf 105563719991326) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1071941932593037320) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 7969732104954111623176) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735727) (lf 1153040264211398712) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911371) (lf 117661435084876) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447589) (lf 1130504671472320532) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 8560027917512914272268) (lf 6510288969) (lf 6510288969)) (node (lf 135805189939383) (lf 9076897092324469669996) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 253979) (lf 7379472340983537303592) (lf 253979) (lf 253979)) (node (lf 516147) (lf 1130504672680280102) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 140747421122580) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178761)) (node (node (lf 96218610196615) (lf 139649654702126) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559225) (lf 134150821412934) (lf 12953559225) (lf 12953559225)) (node (lf 13282160193960348811304) (lf 90165322760228) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 131952670539816) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 828747552983023628) (lf 61026049777679) (lf 61026049777679)) (node (lf 15973728398) (lf 8707691939896383438856) (lf 15973728398) (lf 15973728398)) (node (lf 7584211025) (lf 140750642348100) (lf 7584211025) (lf 7584211025))) (node (node (lf 7748434236364146507923) (lf 6641584557038233780252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 140747891441684) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 1098955282677628940) (lf 1810635) (lf 1810635)) (lf 14020088513050138345532)) (node (node (lf 8117414155484147122316) (lf 7896107275837910876200) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 1130537658029604902) (lf 2056347) (lf 2056347)) (node (lf 1990885) (lf 747680006213517334) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 31338833174565) (lf 109963377180726) (lf 31338833174565) (lf 31338833174565)) (node (lf 1468220762355195910) (lf 17181925456) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7449976939) (lf 9076770951952484466724) (lf 7449976939) (lf 7449976939)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 138554572243056) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259970569) (lf 1108015261108060268) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 140748629082150) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624270987) (lf 117659421818926) (lf 13624270987) (lf 13624270987)) (node (lf 4362444841) (lf 140747891376140) (lf 4362444841) (lf 4362444841)) (node (lf 7852466197) (lf 8560262102494514708488) (lf 7852466197) (lf 7852466197)) (node (lf 16309182643) (lf 1108015258624950342) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 8855355975473992138780) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 1130537656955863062) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369933) (lf 1153012773601722382) (lf 8389369933) (lf 8389369933)) (lf 9445881521099197104318)) (node (node (lf 15033958556) (lf 7527082324569524437036) (lf 15033958556) (lf 15033958556)) (node (lf 16980091053) (lf 107762541969476) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 1153051257046138902) (lf 15906676933) (lf 15906676933)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 100066027552796) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 882790748243132424) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 1153002877594271752) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 1044936275599605816) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774704907278172292) (lf 109964048269376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1089971177462849682) (lf 1130531059349127182) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108007568621101266) (lf 666609716033650700) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975260727) (lf 8781695132953935151192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3825393685) (lf 9298059819944828796958) (lf 3825393685) (lf 3825393685)) (node (lf 106115288719541) (lf 1044925283906158628) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 747678907372978196) (lf 15101321431) (lf 15101321431)) (lf 1157563658807279808)) (node (node (lf 1026919682631073957) (lf 138550008840236) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575583) (lf 140750642962500) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 828752496758816804) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 131951999451166) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 1107970729612066824) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 6789149491433807593480) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040943791) (lf 9076861034940148318264) (lf 16040943791) (lf 16040943791))) (node (node (lf 10671480967) (lf 139651667968076) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025301) (lf 137998641971220) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509769) (lf 1153012773467504652) (lf 123709622509769) (lf 123709622509769)) (lf 1112522164304265398)) (node (node (lf 1269899) (lf 95668786282536) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 137999849930790) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 9076861015148939018260) (lf 17248821471) (lf 17248821471)) (lf 3326217)) (node (node (lf 127004935774343) (lf 7527172400960118521908) (lf 127004935774343) (lf 127004935774343)) (node (lf 1613893) (lf 17181139014) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 1071946878650204196) (lf 128108608430249) (lf 128108608430249)) (lf 3359063))) (node (node (node (lf 9740205152082650513412) (lf 95669054717996) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015105872015) (lf 85221546967052) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 882780298453483528) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584161873) (lf 9076770969544670511172) (lf 7584161873) (lf 7584161873))) (node (node (lf 237589) (lf 9371702679952213475356) (lf 237589) (lf 237589)) (node (lf 93694038668630720082395158) (lf 747682760361295894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 9076861010750892507148) (lf 1827019) (lf 1827019)) (lf 141304224653501)) (node (node (lf 10551960982613777399822) (lf 9371846801737359360040) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 882806692436803640) (lf 4362575901) (lf 4362575901)) (node (lf 133056612319460) (lf 7969822184643240591382) (lf 133056612319460) (lf 133056612319460)) (lf 3359007)) (node (node (lf 2751782921) (lf 131953610063926) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 1071975468972752984) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 1153049058962374692) (lf 16040943819) (lf 16040943819)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1130480481410842632) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745161) (lf 1108016360619688046) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057823917) (lf 9076861025044543668262) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24740957888523) (lf 139649654702126) (lf 24740957888523) (lf 24740957888523)) (node (lf 1369129474180087848) (lf 738668406630473742) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1761367) (lf 1153040260990173192) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1062968266563715152) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 140754333909014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 1153040261392826382) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 10773348923201055662084) (lf 7379517379178834346028) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362592311) (lf 972885282054144068) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 85221278613512) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 675614716265152520) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 972878680488017976) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7527046286980775231620) (lf 1572928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 1130538755930636302) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568621101206) (lf 6051207673089068548108) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13798700558169410289718) (lf 1153055659521900632) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5973155863) (lf 9371909846634584522782) (lf 5973155863) (lf 5973155863)) (node (lf 864792845495992488) (lf 1071946881670430756) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587351) (lf 8781478922788425629716) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 1368103) (lf 8855256906177794457646) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 118757658394694) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 9002839860469435924516) (lf 16040911015) (lf 16040911015)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 94569274638376) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 1130481581190922252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 7969741112153366380552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 972885277557702724) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 1966192) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1044920335634071572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687688) (lf 8707691942095406694412) (lf 123159866687688) (lf 123159866687688)) (lf 1040507)) (node (node (lf 10478164998020038606860) (lf 98967321215016) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 1130522264866586662) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 7231862349700968775702) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3162383)) (node (node (lf 127005875298439) (lf 9371846808334429126708) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 127553751547984) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789159081) (lf 1062939679261327396) (lf 132506789159081) (lf 132506789159081)) (lf 3318163))) (node (node (node (lf 109960357789828) (lf 109962706092076) (lf 109960357789828) (lf 109960357789828)) (node (lf 855780147877691534) (lf 972862741059141644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271052884082760) (lf 9002893888271801679880) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419347177) (lf 1153052359644790852) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626117) (lf 7895981168451274506268) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 882790749182656534) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056403) (lf 6125057700878335901710) (lf 2056403) (lf 2056403)) (lf 9445872513899808129212)) (node (node (lf 12819095695) (lf 9371864816135868874792) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 101165472284728) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 1153022669743390742) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 57727112241161) (lf 8855401031261475225664) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 1062977065811017832) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930667) (lf 7231952430489609371686) (lf 68727060930667) (lf 68727060930667)) (lf 3244399)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 698140414741495816) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 140754334679156) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590605) (lf 7969876246530466807864) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 1474612) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 747682759824424974) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1153056753664835592) (lf 65426780905495) (lf 65426780905495)) (node (lf 138554908754148) (lf 140751984590928) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 118209782145159) (lf 8855211861385427648542) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 1130504672546062372) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 675621313334919188) (lf 16980353181) (lf 16980353181)) (lf 141304224686305)) (node (node (lf 125905692598437) (lf 109962706092076) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 1062957274601717828) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 7969741127546529169444) (lf 7986815079) (lf 7986815079)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 94568603549726) (lf 11074183301) (lf 11074183301)) (node (lf 7315234853) (lf 1044920334828765192) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 6789140484234552836104) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 140749837041720) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1215988393071165446) (lf 117661166649416) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702591025331) (lf 1130493676355878932) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401673) (lf 7231862344203410636812) (lf 5973401673) (lf 5973401673)) (node (lf 135805995245751) (lf 1153052362060709992) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5973155849) (lf 139648580960286) (lf 5973155849) (lf 5973155849)) (node (lf 105565532881064) (lf 1130538757407031332) (lf 105565532881064) (lf 105565532881064)) (node (lf 17114587295) (lf 140747421040660) (lf 17114587295) (lf 17114587295)) (lf 3416479)) (node (node (lf 10847144907794660253702) (lf 7896071250339426730030) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1581121) (lf 129752774836294) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 7969876235535350530084) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 105564391079976) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 738675560435449868) (lf 1433647) (lf 1433647)) (node (lf 15973728458) (lf 828737102924939272) (lf 15973728458) (lf 15973728458)) (node (lf 62129856946257) (lf 972885277557784644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161191059) (lf 2080894) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 1071941933398343700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 972854491232124940) (lf 778323) (lf 778323)) (lf 2056427)) (node (node (lf 14832345237) (lf 9297978760649094119464) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 1130533259983028262) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 8560027923010472411158) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 1035927981128999046) (lf 9298239976024551850036) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026932878649892996) (lf 138004682096720) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1049465172316979368) (lf 140748494864420) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490145))) (node (node (node (lf 109962438189188) (lf 1409068) (lf 109962438189188) (lf 109962438189188)) (node (lf 1071961176664227982) (lf 1062934733606715404) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1044909887320539144) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 129749620490310) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 98966046916740) (lf 6715398554930970476572) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091735) (lf 137998776270870) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956932425629850) (lf 738668409583337486) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902398014)) (node (node (lf 15100797085) (lf 131952670539816) (lf 15100797085) (lf 15100797085)) (node (lf 12953559221) (lf 1130531062167699512) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 972859988790345750) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 31338833158153) (lf 9298239987019668127816) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 1099005862830047336) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 9002839861568947552294) (lf 62129722466349) (lf 62129722466349)) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 7046766601) (lf 138552156323916) (lf 7046766601) (lf 7046766601)) (node (lf 44535120437257) (lf 1130534364192292972) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873101) (lf 140748629000230) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476770955) (lf 105564793733166) (lf 11476770955) (lf 11476770955)) (node (lf 4362461225) (lf 1130537656284774412) (lf 4362461225) (lf 4362461225)) (node (lf 133055269986450) (lf 1062924286098538504) (lf 133055269986450) (lf 133055269986450)) (node (lf 16443662515) (lf 1062968266563715142) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 7896071240443822080028) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418983) (lf 1071941933532561430) (lf 135801968418983) (lf 135801968418983)) (node (lf 761933) (lf 9002749776382260445198) (lf 761933) (lf 761933)) (lf 9445881521099734106334)) (node (node (lf 123158188507292) (lf 7379481350381815316524) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 1130537659237564472) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 1153040261929697302) (lf 15638241477) (lf 15638241477)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 94568469331996) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1130494775062216712) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127557845983368) (lf 666607517010395144) (lf 127557845983368) (lf 127557845983368)) (node (lf 9298240007368016167084) (lf 1153029269094957112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112710479093893) (lf 1490998) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 85221681184782) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 6124985642184786214924) (lf 122610110881943) (lf 122610110881943)) (node (lf 138554908639412) (lf 140753863868496) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 963870386419851398) (lf 98966650126366) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543157) (lf 90170356006948) (lf 4362543157) (lf 4362543157)) (node (lf 8523604055) (lf 738671708118220820) (lf 8523604055) (lf 8523604055)) (lf 1157564759124345024)) (node (node (lf 125906229502117) (lf 8855401020266358947884) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 1130537660042870852) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 1153012775078117412) (lf 7986798663) (lf 7986798663)) (lf 3195205))) (node (node (node (lf 1006706695) (lf 109961766567966) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 1130534357481406472) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 8560027915313891016712) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 9003056044246666379320) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480971) (lf 131955086458956) (lf 10671480971) (lf 10671480971)) (node (lf 103916265447573) (lf 882790749048438804) (lf 103916265447573) (lf 103916265447573)) (node (lf 794713) (lf 8781388846397831544844) (lf 794713) (lf 794713)) (node (lf 1144050111280365782) (lf 1153056760375722092) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286299) (lf 7527046293573482151976) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 882796796832153638) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457315920) (lf 8781623037976501747732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211529)) (node (node (lf 127005338443943) (lf 7379517383576880857140) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197728441) (lf 138005084799046) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960214593576) (lf 972867685371658276) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3391829))) (node (node (node (lf 1122313) (lf 1376296) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1130504670935449612) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 8781478916191355863048) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722695761) (lf 8560262135479863541828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 6715371533333206204444) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 140754333892628) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 140746884251660) (lf 2056413) (lf 2056413)) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 8855337967672552390696) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 1107976778201088038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 1153012774138593302) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 22542605918217) (lf 9298059833138968330294) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229558448218118) (lf 1130531064315183192) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16040960235) (lf 1153040262869221412) (lf 16040960235) (lf 16040960235)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 9372081028500401651824) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333810761) (lf 1130538762238869612) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307900154029) (lf 8560262118987189125158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 140746884603916) (lf 7583670313) (lf 7583670313)) (node (lf 7852302357) (lf 8707836055084459556872) (lf 7852302357) (lf 7852302357)) (node (lf 9224480056519836713138) (lf 140753863868486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 9298077833243826683932) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 1107970730551590934) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 1153029266276384782) (lf 6241755165) (lf 6241755165)) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 8855247897879028072492) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 138001863196740) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 1153052356557783062) (lf 15906676901) (lf 15906676901)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 1130511267736879112) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 6124994647185017716744) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007367613317292) (lf 1071957873766481976) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918820095354028164) (lf 112163071557696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 1062934733740933134) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 8559955859918876213260) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 65428660084791) (lf 1153049062452035672) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5972877333) (lf 8855355976573503766558) (lf 5972877333) (lf 5972877333)) (node (lf 101717107974313) (lf 1130531060825522212) (lf 101717107974313) (lf 101717107974313)) (node (lf 1843423) (lf 828743699994705940) (lf 1843423) (lf 1843423)) (lf 3162371)) (node (node (lf 1026915284316102788) (lf 139649520484396) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 17114341567) (lf 140754334285892) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 7969822192339821985828) (lf 16577798375) (lf 16577798375)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 1294366) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 1130538755527983112) (lf 130304812884109) (lf 130304812884109)) (node (lf 990904631520952460) (lf 7231871349203642138632) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718439) (lf 1153051259327840312) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222791) (lf 131955757547606) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 85222083919892) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866687688) (lf 7231952416195958210572) (lf 123159866687688) (lf 123159866687688)) (lf 1144050110474928310)) (node (node (lf 1286173) (lf 9371729708147047514152) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 91269867634726) (lf 1548443) (lf 1548443)) (node (lf 15101305049) (lf 1153055654958497812) (lf 15101305049) (lf 15101305049)) (lf 3195149)) (node (node (lf 100617059360903) (lf 7896107282434980642868) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167980613) (lf 17181925446) (lf 5167980613) (lf 5167980613)) (node (lf 132506789388489) (lf 140748494782500) (lf 132506789388489) (lf 132506789388489)) (lf 3490135))) (node (node (node (lf 110512261111943) (lf 98967589650476) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 137998105100300) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192777) (lf 882780299124572168) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1153040265016705092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 434197) (lf 6641602571436743295004) (lf 434197) (lf 434197)) (node (lf 93696104730989123407855638) (lf 1130494776001740822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 6051198666989325418510) (lf 2056415) (lf 2056415)) (lf 9445872513900345131228)) (node (node (lf 10671546511) (lf 8855355982071061905448) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 1130511270958104632) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 8560117995003019984918) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 7046766631) (lf 138550679928886) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453701) (lf 1130537661385048152) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 9076861023945032040484) (lf 16040943787) (lf 16040943787)) (lf 3342697)))) (node (node (node (node (lf 80273610948740) (lf 3359103) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168319113) (lf 698136016694919176) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 1130538762373087342) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 1153052357631524902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217805837) (lf 100067638165556) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155862459154472) (lf 738675560569667598) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 65426915254343) (lf 1153049057083326472) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798452) (lf 1071975465952673872) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 100615985488007) (lf 92369580261406) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 747687708499165220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 9076861011850404134926) (lf 15101304989) (lf 15101304989)) (lf 141304358904033)) (node (node (lf 10773348927599102173188) (lf 100067101294636) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4362592303) (lf 1130522266879852612) (lf 4362592303) (lf 4362592303)) (node (lf 9003074085041038983332) (lf 7231871364596804927524) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981860438154) (lf 137997836746760) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772246155) (lf 7969669054559328321544) (lf 15772246155) (lf 15772246155)) (node (lf 110621361578709332567834670) (lf 1044936275599687736) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 918828892453707908) (lf 138551351017536) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 140754333843470) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 1153003977374351372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113039213249465437307715638) (lf 1153056759033544792) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3825377289) (lf 131951999451166) (lf 3825377289) (lf 3825377289)) (node (lf 105565532897460) (lf 1130534359360454692) (lf 105565532897460) (lf 105565532897460)) (node (lf 14967038111) (lf 1153022669609173012) (lf 14967038111) (lf 14967038111)) (lf 3293443)) (node (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 138003205521478) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 1153022670682914852) (lf 16577781927) (lf 16577781927)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 95668786282536) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 698139315498287116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 8560036922513145774088) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762366017710) (lf 1044942872669372484) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1130531059751780372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034163400) (lf 1153022669072302092) (lf 15034163400) (lf 15034163400)) (lf 2072827)) (node (node (lf 85837127663780156267462668) (lf 7379517376979811090472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 1044926383417786406) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 738672806958759958) (lf 843877) (lf 843877)) (lf 3211535)) (node (node (lf 819750800968704134) (lf 8855355988668131672116) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907571875973) (lf 138004279394384) (lf 125907571875973) (lf 125907571875973)) (node (lf 1080992019110461640) (lf 1071946878650286116) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457))) (node (node (node (lf 900812293645844612) (lf 112161729380396) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 1130522263121756172) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271053890756684) (lf 1153029265873731592) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507124990184) (lf 1153055658179723332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810733704834072708) (lf 8855211860285916020764) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 1130511268676403222) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728667) (lf 6789140487533087719438) (lf 1728667) (lf 1728667)) (lf 9335178535360133824700)) (node (node (lf 105014031999119) (lf 8855401018067335692328) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094009373) (lf 138001057972280) (lf 4094009373) (lf 4094009373)) (node (lf 7047258149) (lf 1153029266813255702) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 3825541157) (lf 9298122889031309770816) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852103) (lf 1130533264412213352) (lf 48933703852103) (lf 48933703852103)) (node (lf 68726792478797) (lf 828753596270444582) (lf 68726792478797) (lf 68726792478797)) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 828755251310133384) (lf 1130485978969063432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127557845983428) (lf 140754334695542) (lf 127557845983428) (lf 127557845983428)) (node (lf 139104127590573) (lf 8560172056890246201400) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 138550545711156) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 1130494775464869902) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 5460875833932270125068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 140753058463824) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 819742003734659206) (lf 94568603549726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558581) (lf 882795697320525860) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135030266232406172) (lf 7969669061156398088212) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141304224686273)) (node (node (lf 99517145063557) (lf 7896125292435443646508) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309023) (lf 1130533261996294212) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 8560036937906308562980) (lf 7047274567) (lf 7047274567)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 95668115193886) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 1130531058946473992) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162629) (lf 7231862342004387381256) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 8560262128882793775160) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189164187654) (lf 131954818023496) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 99517816152213) (lf 747682760227078164) (lf 99517816152213) (lf 99517816152213)) (node (lf 729175) (lf 738667309400621068) (lf 729175) (lf 729175)) (node (lf 140204310323415) (lf 1153056760107286632) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261056277933637652) (lf 6420241649148895789096) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516157) (lf 140748495478820) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 972858889278717972) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 10847144912192706764806) (lf 9371810776238875213870) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441187619047702584) (lf 138004547862598) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960349040680) (lf 8560172045895129923620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 109962437656616) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 1130493675819008012) (lf 3154436111) (lf 3154436111)) (node (lf 14899822734) (lf 828737103596027912) (lf 14899822734) (lf 14899822734)) (node (lf 7584211053) (lf 1044942872669454404) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 139654889193596) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1130534358286712852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 140746884169740) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 12684861581) (lf 7896071247040891846696) (lf 12684861581) (lf 12684861581)) (node (lf 2056371) (lf 1071947981182058534) (lf 2056371) (lf 2056371)) (node (lf 1594336947366314084) (lf 8781388851895389683734) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408153)) (node (node (lf 1035927981531652230) (lf 138550545711156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125357748953220) (lf 138005084799056) (lf 125357748953220) (lf 125357748953220)) (node (lf 1080992019110232232) (lf 8560262117887677497380) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3514795))) (node (node (node (lf 1138699) (lf 138550008840236) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1130533258238197772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712787) (lf 1098953083654291464) (lf 712787) (lf 712787)) (node (lf 1990771) (lf 134148203872326) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 7527055294175667142684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 1130522263792844822) (lf 101717107859607) (lf 101717107859607)) (node (lf 794717) (lf 7969732108252646506510) (lf 794717) (lf 794717)) (lf 14093884496544365527102)) (node (node (lf 15101075615) (lf 9372026945722454507560) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 1062950677531951160) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 1062931982679932950) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 57728185999397) (lf 138551887888456) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 1130537662458789992) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792429645) (lf 1153022670817132582) (lf 68726792429645) (lf 68726792429645)) (lf 3252619))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3219847) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728185999369) (lf 9372081008709192351820) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745221) (lf 1099008061853302892) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 972868784883367974) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624254603) (lf 109962840309806) (lf 13624254603) (lf 13624254603)) (node (lf 7583686697) (lf 1107970729880502284) (lf 7583686697) (lf 7583686697)) (node (lf 7852466245) (lf 1098953083654373384) (lf 7852466245) (lf 7852466245)) (node (lf 16577880275) (lf 140751984590918) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 105563585773596) (lf 5838725143) (lf 5838725143)) (node (lf 135801968418967) (lf 1130534358420930582) (lf 135801968418967) (lf 135801968418967)) (node (lf 1024093) (lf 9076536752677232869390) (lf 1024093) (lf 1024093)) (lf 9445881521099734106302)) (node (node (lf 123158188507292) (lf 95669054717996) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091061) (lf 1130538758749208632) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 1153049058022850582) (lf 15638241445) (lf 15638241445)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 95667980976156) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962452104) (lf 828747552714588168) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296242312) (lf 7969660047360073564168) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855504637150434525356) (lf 101160439038008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 138550679928886) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 137998239318030) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 6789068428839538032652) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 140753998102608) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 8855256897381701435422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825639465) (lf 137999715794980) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 8560027921910960783380) (lf 6376054815) (lf 6376054815)) (lf 1157564759124213952)) (node (node (lf 125905692565637) (lf 9298239971626505338924) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575607) (lf 1107993270875504708) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 7231952429390097743908) (lf 7986798631) (lf 7986798631)) (lf 3227973))) (node (node (node (lf 1543577607) (lf 112160789856286) (lf 1543577607) (lf 1543577607)) (node (lf 103915460010125) (lf 1098963530357309448) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 8707601867903835865096) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 1153049060304551992) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222795) (lf 1671244) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 1130511268542185492) (lf 101716973625493) (lf 101716973625493)) (node (lf 729161) (lf 9002749775282748817420) (lf 729161) (lf 729161)) (node (lf 1144050111280365750) (lf 1153056760509939822) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302683) (lf 94569274638376) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 1130511269750145062) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 1153040261795479572) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227913)) (node (node (lf 100616656707719) (lf 100067638165556) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559289) (lf 135250333057094) (lf 17248559289) (lf 17248559289)) (node (lf 132506789404873) (lf 1044925280483328036) (lf 132506789404873) (lf 132506789404873)) (lf 3424597))) (node (node (node (lf 2751537159) (lf 138549740404776) (lf 2751537159) (lf 2751537159)) (node (lf 131403384971431) (lf 882790748511567884) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 9002839845076273135624) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194665) (lf 8707836088069808390212) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946329107) (lf 7527028272577902870556) (lf 1946329107) (lf 1946329107)) (node (lf 30239992635415) (lf 738675561106538518) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810587) (lf 8707836057283482812428) (lf 1810587) (lf 1810587)) (lf 141304224719085)) (node (node (lf 10551960965571011592206) (lf 109962437656616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 1130538757541249062) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 828744799506333718) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 57727112241189) (lf 8855401025763917086774) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858438) (lf 1062968269717995608) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906726091) (lf 8707908128071660404772) (lf 15906726091) (lf 15906726091)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933703852041) (lf 140754334613612) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091621) (lf 1153040263003439142) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 1425454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834157) (lf 140754333827084) (lf 7583834157) (lf 7583834157)) (node (lf 12544200349672228290580) (lf 8781623031379431981064) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2007157) (lf 140753998102598) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 1130538756467507222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 140747018387470) (lf 8389369885) (lf 8389369885)) (lf 141304359002353)) (node (node (lf 10773132750418941878276) (lf 98967589650476) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9298023808193998979228) (lf 107762542051396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 1153055655092715542) (lf 16443547845) (lf 16443547845)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 109961632350236) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 85221278531592) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 6789077433839769534472) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1107986671322316856) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 117660629778496) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 1071941932995690510) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 9076464693983683182604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975162455) (lf 8781713147352444665944) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3825393673) (lf 112160789856286) (lf 3825393673) (lf 3825393673)) (node (lf 106115288719529) (lf 1062939682415673380) (lf 106115288719529) (lf 106115288719529)) (node (lf 17114603743) (lf 828743700665794580) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 1026919682362613892) (lf 9372080991117006307372) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12819292335) (lf 10402529350) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 8560118002699601379364) (lf 15638257831) (lf 15638257831)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 138549069316126) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 140747891343368) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062962225558880396) (lf 747672309632122888) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773452463) (lf 1153056756886061112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353871) (lf 1753174) (lf 11745353871) (lf 11745353871)) (node (lf 134702859460757) (lf 137998642053140) (lf 134702859460757) (lf 134702859460757)) (node (lf 15034163414) (lf 828739302619283468) (lf 15034163414) (lf 15034163414)) (lf 9372058511608756486326)) (node (node (lf 10478164980977407000588) (lf 7379508369780556333096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 137999850012710) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 6125057705276382412822) (lf 17248821469) (lf 17248821469)) (lf 3244301)) (node (node (lf 127005875364007) (lf 8855337974269622157364) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755716) (lf 118757658394704) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789388457) (lf 972867685371740196) (lf 132506789388457) (lf 132506789388457)) (lf 3359067))) (node (node (node (lf 110512261111941) (lf 100067101294636) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384938639) (lf 85221547048972) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755400) (lf 7969876220142187741192) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 1153049061109858372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3557007381) (lf 7379472334386467536924) (lf 3557007381) (lf 3557007381)) (node (lf 93696104703966975552176150) (lf 828747553654112278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826971) (lf 6051207674188580175886) (lf 1826971) (lf 1826971)) (lf 9445872513900345131196)) (node (node (lf 12819095703) (lf 112161460944936) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 101165472202808) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 9002839852772854530070) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 31338833174537) (lf 139650191573046) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 1130538760896692312) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 9076870031144286797860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 1130481580922486792) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502109321) (lf 140754334629998) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 1153056755678101542) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997285959254020) (lf 105565196386356) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155863667130408) (lf 738668412469018638) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 48934106488855) (lf 9076861008551869251592) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 1098997064119550032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 9371702681051725103134) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 1130494776941264932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 6789077440436839301140) (lf 16980353229) (lf 16980353229)) (lf 141304358904001)) (node (node (lf 99517413531813) (lf 7527172396562072010796) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 1044942876092203076) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 747687702794911780) (lf 1892455) (lf 1892455)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 972862740790706184) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 1153003977105915912) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 1062950674377605176) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1171471) (lf 139650862661696) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 1130485979774369812) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 6125057699778824273932) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 9076861061328427384936) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972860937) (lf 9298239963929923944478) (lf 5972860937) (lf 5972860937)) (node (lf 101717040857256) (lf 1130537657895387172) (lf 101717040857256) (lf 101717040857256)) (node (lf 2089183) (lf 1153029266679037972) (lf 2089183) (lf 2089183)) (lf 3326211)) (node (node (lf 10846928735012546469894) (lf 9297978763947629002798) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325167) (lf 127553751547974) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365787996326) (lf 882795691616272420) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 1130484879725854732) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681615) (lf 1153012773199069192) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 1098986069003124804) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 139654083887216) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1062934734143586324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 882782498147827724) (lf 778333) (lf 778333)) (lf 2089211)) (node (node (lf 10537312397) (lf 7896026211044618059816) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 1130531060959739942) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 738672807629848598) (lf 876645) (lf 876645)) (lf 3244303)) (node (node (lf 1035927981531660455) (lf 9298077846437966217268) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125358017413317) (lf 129752774836304) (lf 125358017413317) (lf 125358017413317)) (node (lf 1080992019110461608) (lf 1098968476817162276) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408225))) (node (node (node (lf 900812293645844612) (lf 117659287601196) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 1044920335097200652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890756680) (lf 74772159971336) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140753663541484) (lf 118753162035270) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85771907383428) (lf 94568469331996) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669491) (lf 85222218055702) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056395) (lf 7231862345302922264590) (lf 2056395) (lf 2056395)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 117659019165736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 1130522266074546232) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 82468741365782) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 2751766537) (lf 8855355999663247949896) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874311) (lf 1071984265065775208) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930637) (lf 7969822193439333613606) (lf 68727060930637) (lf 68727060930637)) (lf 3342703)))) (node (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468516) (lf 738675560167014408) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 118760746287240) (lf 7969624018563054534664) (lf 118760746287240) (lf 118760746287240)) (node (lf 130307497500845) (lf 8707746009480191049784) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479093899) (lf 139650057355316) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 828747553117241358) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 6051171644292049518604) (lf 135804250415315) (lf 135804250415315)) (node (lf 138554908754100) (lf 1108015258624950352) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 963857191810515078) (lf 9297933719155262193694) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 1130511269615927332) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 1153003977911222292) (lf 6510338135) (lf 6510338135)) (lf 141304224555201)) (node (node (lf 125906229469349) (lf 8855355984270085161004) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341879) (lf 1071964473856475204) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 8707610890496253411364) (lf 7047274535) (lf 7047274535)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 98966650126366) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 1062934733338279944) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 738665110377365512) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 8781623057767711047736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997190170861578) (lf 1638472) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 134702322573477) (lf 1130494775867523092) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 738667310071709708) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323383) (lf 9076870070726705397868) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1261056277933637640) (lf 6641602578033813061672) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 499763) (lf 140754334023716) (lf 499763) (lf 499763)) (node (lf 12986944728738600517712) (lf 1062930883168305172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 10847144912193109417990) (lf 8855337970971087274030) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575609) (lf 130852286480454) (lf 12953575609) (lf 12953575609)) (node (lf 108807456308923179341512744) (lf 9076680879959936892964) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244369))) (node (node (node (lf 10134610055) (lf 112161460944936) (lf 10134610055) (lf 10134610055)) (node (lf 7449468967) (lf 747682759690207244) (lf 7449468967) (lf 7449468967)) (node (lf 15973564558) (lf 7969822176946659196936) (lf 15973564558) (lf 15973564558)) (node (lf 62129856913489) (lf 1062957271447371844) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 6198817663272125448220) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 1130537656821645332) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 972854491232206860) (lf 1827037) (lf 1827037)) (lf 14020088513050675347548)) (node (node (lf 14832345229) (lf 105564391079976) (lf 14832345229) (lf 14832345229)) (node (lf 1400987) (lf 1130534359494672422) (lf 1400987) (lf 1400987)) (node (lf 1892581) (lf 1153011674626949142) (lf 1892581) (lf 1892581)) (lf 3424537)) (node (node (lf 1384489) (lf 105565330604086) (lf 1384489) (lf 1384489)) (node (lf 125358017388676) (lf 138005219033168) (lf 125358017388676) (lf 125358017388676)) (node (lf 1080992018976014504) (lf 8707836070477622345764) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539297))) (node (node (node (lf 1006739467) (lf 139649520484396) (lf 1006739467) (lf 1006739467)) (node (lf 3154485289) (lf 1071941932861472780) (lf 3154485289) (lf 3154485289)) (node (lf 16309215443) (lf 140746615734280) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 135247849717830) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966516703364) (lf 98966515908636) (lf 98966516703364) (lf 98966516703364)) (node (lf 135802102669479) (lf 1044920335768289302) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 8560027918612425900046) (lf 6510321741) (lf 6510321741)) (lf 141304358953199)) (node (node (lf 15101075613) (lf 138549740404776) (lf 15101075613) (lf 15101075613)) (node (lf 12953559197) (lf 1130533261190987832) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 1107967979624726550) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 57727112224777) (lf 139651399532616) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1108013062084804712) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 882796791798988838) (lf 68726792233005) (lf 68726792233005)) (lf 3277175))))))
set_option maxRecDepth 524288 in
private def p36385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41dc6e190751b32012c83d904aa0fb1ed482981baa0f71d2c83cc7950f6e3f0283acdcf0b5e41d47ad90778262355a83acdcf20e704ec6d5507182ae00d47bf506f8b4a12541f3506d80123b62835c551099d41a60049067802203da832d051099d418e6ed90618aa2135282fc1371a49417678587aea0b7108426a5059825e355a82bc00900220b2c07d50558012004481e50538fa61e0a7f4cfe90f4541462a88ddaa09f16c437f8fd7209b15a432a504ba07e01aa252c56f0b81128625284a109f5412682185c0a08f1704822c3e520873e543f2504180c636646e185a900be33ec001800104ba404c0dd81650f0a1e543db83e70926125409083011bb140fe00d8d2501ae409400b903d82ae03da81dc25f037540e637390378c4a40d62b4869aa0671d2c818c7950f6e0f92817c13b1b9d192637f8dda89671b1c324856a896312c427484b2a05b1a042c7856aa057163c7cd5029806a055c7e6502785d24022812c01d003232fa811c5a509360f9a810c7d30e910c5e02d8076862b0c541a88316a03f00b47ef501d8b06176a80dc04d00fe001a80cc69b054618b280bc123001a01ca80ac2e303e206f47d385c2a02709740dd80b920231e04807c7fd0ead403600680090239402e004811ea013167c02981bc8eb31fd43ac500784360b7620d807885b30b741a482d8a00b14c425547058a6e19043824f17876e3c5a092c36d06ce0da44c84121824a00440905003806e06a2800c32913911a96215845c8d3f035c07a462d8d4a158c34f46298c5a15843144fff88c6116c04580d09ffb16742e04ffb861a0c0410f4ff9810602aa7fbc6810d393fd62c7869c9fe7043c06e82db06693fc61d7830e9fdf035c08f4fed8abe158432a47ed8f2a1fb27f5c58b1df53fa640287ad07c93f9e011823f03253f963408fd69fc7035c07d4fe1810603427efc083015d1b3636b86d50e4d1b2636485670d993f762da81dc9fb70ea478e4fd98a220f7a40dc2ed1007206c3c8c8030f213f5e2d886ff0d8d3f562b183de9fa7164c1ef4fd184a2096411680ac9f9f1b1c362830d09593f3604180ac9f97052c0a280ac9f9308b400a4fc78dfe19527e2c04b1f453f0e17181bc9f8316a41f24fbf80ae0f9a3fdc7f50ff53ef614f83649f7700f407b4fb98b6615aa7dbc79f0e853ed6296845c9f67083c7d8c5b300ba07627d7c0591f011dd60358775100e1d127d6c7e90f171ff43c54fab8b7e3ea60dd8fa78f3e1f923e0c7d30f811e1e40287869f4b3e543dd4fa387ca01ac3d688050e853e8620883f714613e7e11582729f3b2e141578ade8f8f200c3e34f9b882e3e6601983dc9f2f10542ea480b8b56175a39dc80b0e761f5c2a04f95900a1eb27c9c4e709f211327c8c2e312a93e3e02d80728dbf1b4436f4f898db23e227c6c2bb06c93e2e2b98403079d1c0638084fb0d061a6a7c4c68309f53e1e15785751f0b009c0ca4f838ae6101c2e04f81845602240684f7f81ae03da05ac53b07721c2a058c0b1001602d27bec6d70a661b043844f7b82860e7408281689ef30ddc2ff86e29eef1f6c3ee879c8de71b5c1d6852f0e321c242d883810a261bcc7bac5e51ed93dce29786d70e323dc61d6870a9edf145c3794f6d8daa1bc437986810b1215aa07cc0f9001a03fa03dc0310b220b2410a81ae80f301ec00480789ed7016c03c4f69807a0f62399c0070e661cc27b3c4a909f53d962a186fd1ec720543ea4f618fb21d7e401875e9ebf0edc3864f5d8b0a0f5a2ecc587041a17627adc2fd0422076a7acc6610b32170a7abc57503253d56044826501a13d4e0c4851503013d4615383649e9f0a7c1884f4b82da3d2c0684f4d807a03ea7a5c013023d3d2640287e49e6305147984f4781ae048a386c6d70e193d1601f80149e87162c22383de9e833cf42e04f3f8456093a557cab1155e13ea79ecf370fcd3cee2c9803f07b51ea63e987a89e7305b408e801301a13cde40387749e6b03641b24f3381ae1dee01d82d101f51ce639c877a811f052c0474f3189f60d3c0b14f2f8a223c6a790c19900291dae790876a9e5b18bc13c47418ed61d043ea85429e571b5c0ee85b30b6a1c32794c5b503b53c9e06e811c9e4b035c08e4f23819e09e2790c8170fa93c7e0678f1d845609e278dc42b08993c6678285429e2f1b5c29b86530e153c563d3874f8ffa1d3a3f8c7fd0fe13c4e340869a9e2314442264f0f8a260e1c786c6d50de53c2e40387a49e131fc43fe87a68f97205c3e54f078ec61f5a782ced10fad1f363ee87cc9e071ea43e987789e030df477647078dae1c1a77fc7a5100e1f9a77ec289110d3bee2f286249df308ac13a4ef78b5a175277ac22b0c3e066c12845df8abe1b1a2eec5dd0abe177a779c54710213bc604885f11dd93bbe2d886c69ddb08ac12a4eeb8daa0e2c31086f49db71b4476d4edd9dba0ef2774c7990ec720343b14ee7832e0e0c1274ee588fa1272771c29f1dc308ac1c183649dbf050428781509dbb3b443cc4edb8a1e1b8276cc58f07b91f863b9879f900a1df239fc73f0f3d1cbe39787e10ab93b5e1db83a90e493b5606b80149da706741114ed1901a202a3cbc7971d9f205c3b54ecd903a1dc63ee8770902b205c40a47678706094239ec55d0fca20143f045478e7a1d9a2a2c87b012a231a26bc54709ae1512765c43108b5) (ReplayFast.packedGroup 6 0x15ac2f0863720fd440615c80091b860a4c1f58dd107e642446dc47ef900e1fba87fd0fb037d118e21584fa88bf117c2758462a1fb00cc03b50f7900a1d4a3f9c7fd0fe51e1e3c382948573370c15c90f6a1f71e143ca87b707d143e61f58072a1ef0a4c1f58dcf07de36e41fe84b3188143d6017807680fb01f405e50f3846209ca878c16d023d43ae24983e8a10b37643d2c49b07d112ce019807285730a4c1f5906285270a4c6e88dc309660ae402e8d9900b233ec12e804300b6355c2d4821b0f4a373c24b83e70f6a1f4c3c181bf05be0ba419b8dd90b5a431c6dc812d1a4a0b2c2438dd68f4b01746cc805919f6097402185a90436106c3d281bf20830b7c19c83c71bb51d267cd8db8857337441498dc3057236642d48c4109661d2402f8cfb008607ac82b877d100a1d0c03590852082373a841cdd50bc6374a82bc1eb20ed1d266208d570262373c84282b91b86366402181eb00d616a43a587490f2a1f4c3db8783205f0f9c084908c8eaf14b42a946b58d021b1215ccc4100c6355c841806119f6018c6ab84b3042216bc6e18043001200440948d2520ae0ae46eb8b2705be0bfc6ec867f0d6a1bdc07b80fb02b605641958ddb0aa21ca439386730de90ae65938b25066e0ce40eb82b9058a0ea412d836504ce37547ad87b10ffa1d5c05e80f700fe055c65f44b3a05e12ca81fc1df00f140be6d5805b1aae40fc20d88be896736ac6e18c41096640ba82cc49721d512ce6d58043001241640318d99026a34942d481ef210a01ac25987491bb21f4c2538783211a3dfc26782df02f60482877c5810bca19b431350ed8aaa0f92875c1ef0b52437c874c2e12119439e0178072a1cb404405e50e38256349286ac07f21a942f602b90bca0f3015c83c8fc2a07f04cc6e74293852631046e8903f0436406c20d84191b9e36e4038802f0912349239ac7350f61406e10d80788e6b1ff43ab80b88e6316a402b807f04ba406c39b87350e621e543e988070f6e1e0c3aa83e7037e042c05c503f9b8636ac81f80790836373c09c8d2521c300bc03850d5a1b641ba81fcdab03be084c6cc80570b5222fc20d806f1b9e04cc09c8d571a4a035c00a90e1197e435467d816d1f823c9481f87b4a1c301f46cc81570106021467d825d2026223c0b282730752060286fd05307cd1e962d480570f4a1e1286ec3e521b702f486cd00f0f61435e27884eb095543562d4805704ba01fc0dd90130efe1e140b288070f2a1cc43db83e709263fbc08f8d2501a6008400350d39fe20ebc1ac8272a1a3175c2b582330c7609e2867c02d00e143360dd82970f0f1e1c3be50cb8b52015c81850c9805a01ca83fd07f1ba9431e20c909ea18b0b840de50c388920f7a84cc039213143061988180a17f129c1808120a17b41bc85dd0531f8542e62158460a16f178c30050b5859603e2859c157015942c634486c6a15f124c36450ad82ae0602855c2e920464234829d0530f6942a62d283e4a13311241ed509382da048281fc7d305be40fa83cd0790f09416682c8daa9eb716841f2463582ae00d405642939ba20a4c31a8f5b213140c681887849eb718d40ef856d0b5e175c2ed82011b563d6c6ab90a91b7215dc8498dd2a153105484144b380920b8c0de877d100a1d0c259806aa14f012c1f250a5809641ba185c68506c90c16182830b06c9428e2aa8fc4a117154439546359b86422c6e7804b214618d403550a38aaa40ca845c55521154276035813b026204dc00b90251b56355c692815705961a7a3d2c7950f6e0f9c24984d08527374414987a5213a16bc84c4801900e1f8c2ae46b58b4a408c24d87b50d6a1f4c400509d8b02077c84e509f8b0a176a3d2cdc31ba6077c1008dab0f4a42660f58d98a0eb0b2c35047a5809616bc7ad81db03b2355c17f82f91bb2408c3d788070f4a41d4841c1311b9d41d684281291a4a41d46dc907b8b0a420a83acb27164a0f3c21b8443197e00d40ab80ff01ee3b8c00980b29f87169c7e147f985fe076a149cdd105261fe46cc503f8f0642323fccdc3214242146e78635826240fc6ab44b3a10a40ba251c49305be048a149cdd10b5e18d42c08293213e36aa149d02f1ba216bc31a8dc300961604842806b0e8a1d2c3a488070f2a1f4c3d287f90f6e1e3425982df03ba424c7cb8db9079e10dc83d825b05be2c9c2518dd7052641d46ed5097846e189a149c5690cfa189c31182370dba0a4c18e86948967370c842907b0b5e1604593909703ba278c20a8db90946375c2468d25025e42646ab44a38d02425436586c70966128c1db870aa14316a47e2509f8422427684985d6a13740d43115099894e3d1a84bc30d20b1425634086e70d35424e3398ddaa12316141ee508f8ec61db2825c5a705d206f231acdd31ba2370c82586351ba1420e01e9082a11b16a40de50878b5e3d6a31ad0850c6a41ee6ec85a51f8918d683d8d9900964214035874b0f2a1fdc3db90871aae18d417f812f1b55422e8428fc48c6b16bc0ee825b1bb618d42d08dd50dfe1b24844c49307c518d61f384930d921bdc37f8dd50bc6197431a50878b5e0c3425381dd0d92096c37b8ddb0dfe37542f1865d0b4218d283dc04b210a41ec0355085802e007c6dc8585210710541ee508182da33ea83fc6711bb541de12e81baa0eb1b2c7eb84931baa16841f3504b9b9e)) (q (ReplayFast.packedGroup 6 0xf161498dc30f5a373c1fd83c50b3a2c9c59281ed1f5237548178d25091204e46dc8dab1bb220143f285c10b8612942508ddb0ada195c6e98dd70dce0f1c2f286230e4a111c22287009bb31eb46e783c5052607b46ec8d571b860fec2ce9080a05f02e41e2829303da37646ab805b1b8616743d68dcf07f63ea46ea802f01ae128c40287e50b82170c2528f830942376c2b686571ba636e46eb86e70bca189407d905f222537661498dc30f5a373c1fd83c5025a04cc81790ab1a4a36ac2b885731bb2375c3c68db8a133162c84c47ad878a0a4c0f680b91b86445c1f88db900660fac3a4859d09a2124c1ee858b1ba6199c2de87e5100a1eb41f451178e920f141498dc30b3a07b4823502f8b3a3ff43f2877d900a1df43d6902e9dc70ebc77143c58526370c05c8d9900ba0f141f5903987e212cc6dc43c58172366402e83c51a4a00bc81c820f00e1440e107805d1f6616cc133826d222d40e605c8d2500ba370c6d591031b9e04cc6ab80d7223e1ed43e987eb01ae02e401782930b3a080c7c184a11ffa170c2528db91bae15b432b8dd31bb640e48388f4d22270e0c7e4824ea2071d246d582932226370a845c0d72239414615680fa878b02e46cc805d0526370c2ce9051041e440c3da87d30fd60f146e784891b721bae0198070878b366414987490b76376c32b80b9041e01741498b27164a199c3308dd31baa3ecc2d9826704da076c17a8365078a1bac8455103817244846ec820f00ba0a4c6e1859d07ce408c2498d5705fa440a828cdab0272373c3a48293040641441498dc30b3a3ff43f288050f5a0f9c24984cea2430174107816e8f0b1e543c246498406192283fc1f120fd128e3be87ad037a128c1f3511f8172017414983fb0b3a0f9c83784931bb244761868122a237154433d5119805e3e3a88bc1db222b0bd41b251138b3a080c823474981720a4c2b685730e913ea60f68f5904be3ea2888c42b08a1443e29886a4a21b016403950658b624192885c25f0cc23eaa884c033082e0c5a883c5e51d9540c62ce9030a1031df43d681bd03760f9c16f825d09264202882c3c70671440e05c8123001a01c27d3cfa70b813ca61868f28a20341142df50ffa08616fa871c4f10969431e17f90bb8b6a075a162c53902b310ac22d40ff858a056407f5081a102048284ec7d70f8b20343e250959f1213ec842c0df0909061e29c8186a0ff167c862505f8072417a83ac38706c941ce2ce9032a0cb1bfc362506380c60c347ee505f852616747fe84a50ada430c6e94f478b124252620c59d07c902e662080b91e8e124c6e18293082608142ce804b07ce1ed43d687d3100a1fac3a184a1213a375a820c15701e93d7e06380149e8f0a4c62080b9096e16e42128f5f1e8e08841498205082612f44b14f47a0be04c46ab806305fa3d1a812c49707cd3d7e6209073017132fe2cf90568ea7021c27d415d8ae6166433085be8173373c6208dc300960a4c1ff859d017208140ae8d990ea636ac832849307ce1ed43e98783208242323fcc59d20891e36340858f20e91d4e0ae8d991882370c025829307fe1674102812f1aae419425384931bb242ec1f3415d9b863104025829307fe167405c820502ba36ac832849307ce1ed43e9878d0ea6355c03182fd03b60ce40ea85b30776096c6ea8661052d1d4e1498dc30b3a31041ff804b20ca124c1f387ad100a1d0c3da87d30fd605746d582050b7204a46929063084200f4035902502ae03fc1658dd7094315c47fe416f8b6a1fe20aecdc31882012c14983ff0b3a08140ae849307ce1eb4402812f026a1d0c6ab8d2520e24094035415d9b860a4c62083ff017208142dc8967084204bc6ab8063026a349401e8f7f1fde05ec26740b9852616e41138f5f1aae08840318c41040a2c9c5928dc30b3a0ffc0259063084202e424983e70f5a20143a1907f1a4a035c01e8f7f002a01ac8128161010e128205cc04b05260ffc17e8063164e2c9409181210026003406b80dd02ca349483f874b0e8605bc0b68795100a33ec3db87531eb637542d981dd04b6099c05c836500fe0f0c65f833502ba3b840555083848a0d9283fc04b05260ffc1028f65803601aa7afcc410252349402382930b72089c6e1859d07fe418c21090650926132c1f387ad100a1d0c01e8293040a01ac812815701fe0cc40c54dd19dfe3ff23fbc6e70c451fb63a587ed0b7d1f8e3f6874a8cfb194c7af46498cce16fa2aec5211ec90ae611e887a85270ae40218dc31ba24404620805b00ba01646ab8d9919f616a414985ab0b5a37546ec826309360ba487f4293852637448808c410aba086c6e190c71b720fbc8038dce8abb370c15c9101188201746cc85a900b6355c0218dd11b5607a487487850f2a1edc3248dcf0aba16b484246498572016c0998d568abb0ae48808c4100b6355c6d58dd10aba36e483d90e28abb0ae48808c4100ba366402d8d571b56370c2d4804303d243a43c287950f6e421415c80431b864404620805b1aae01746cc81e921d21e143ca87f70f6e016467d825d0b5237442ae85811ba619f46ea86490ac643ac362467d8bc6197431b455d8572440462080431b86016c6ab805d1b3207a487487850f2a1fdc3bf88070fc6016467d825d0b520a4c1f58dd10baa41fc33e86811bae15ec2ae8ddb0ce219cc841507f8cae) (q (ReplayFast.packedGroup 6 0xa541dd8237015e10dc8088165031214f423a514d9ee6447e2cf85a91b8d43a66cb83f71b39406e2a486a49f2f330c1fb8cbc9ee709747cb4f4b843e01e26acc2931e96356467e83f519f13d2e7b9803300ba01dc1098f4a9ab30a4c6ac901b1e953e1e2d685da9ab30a4c01090e91ab2013488f8f8707ea366c8a5c5a90f4240443c187b521a7041c1f44f8782663712443cda91aaa365c170825d1142434c4434d5180a235447c38d4ea29315b41ed51479ab645162ce866b22870f9482185c49f33353c0278d551ab607b47cc514185c240da89fc2a101c544f633885d4a277084c89cc05d00e91ad62d686b4a26f16cc0ed8015226b0a940714f7d9efa36bc0f68d92a26715541e74fe9804a3fcc2ce8fe8a26332cc6ad8d551aa6167402880251fd23fca897c7930f4d44b63f285c58b8a15542e1512b9966125c66051299ede11ca7d3c5711f4d449e2c59110a24b0aa407150e9a23e43a41fa81e91b35448e29d8176a23f36a41fa8dac9ab335641fa8d54a23b10bc047511796422c8c27d51059ab60fdc6aa4021804201e2855c0512156429467d85af03b2096c0608755201e3c2c3d883e50aaa16946df8cc921db10fc1e750a580a232dc6ca90a500fe02ec6e0c755201e3c2c3d881b7a1da0f3a010c02104263e3c0ef805b001a048c16f811f1b8200bc0168033052606dc81b90a5117214e43524dc19f1e00cc1498f73202a0a4c6e683ed1b8143a66cb81e91b51439667c83ed19ed008601080789f533ea46d450ab80a2373c3d8900f04ba0302846cdc703da365a010cf8f005a00cc00b829303be3f9c0108cff19f2327c67b859d1fe63c2c3f390aa80430a4c02d8f8f006600b4006811f02ca048c017908d0a721a940ef805b05be3f9c81b80511172429418680210b3a0f943d88f95201e1f9405d807f197642ae3359058a14b32dc21f8d94a11b005c6e38cbd1b6e348c03f843f1fe61e9c3a780eb0131422e77f90589fcf3f9c6e384031b6d421e2198460a0fb013c12e859f037541662b985bea0af33fc1fb8cf89b7b3dbc3358de707da42646de50398b3a19ac1f28fa508ed4046027825d0376404406050379b9e405e8298dd6a02b1544269501384ba01fc2d48f969fe710fc7c54fe787ee0fb46de4d27888e33f47cc8d9a8e6f01447cc40d3a0fa373a010ccff1bd2330c69380510b4a01fc01083e50f621edc80780bb02ca047c06987369fab162c1ed4de78cd619a46f34fd38272349a7e7cdc50272348a7e0c4e909e211720dbccf91b2e348c65e825d009e008403f80bd0eaa403c3c081b705be048c06987329f53080c6e34f999b9e16a412e907c9f2f02f480881ba9e973d2c6e283f71bb93e1e6e785a904ba07a483e4f7d840607a46ce4f798b6607627b9cf731b8a0fb46dd4f7388020fd46db4f3989be3ce27b8d0e5037d3dbe3358dc69eb714b43524f5585be04827a5c40d07ea371a79cc4e308b93ca606b8ff29bb316d47e74cbf809e404a40bc05f202d20362cf9014900f167c6ec46498ade1922402c59f1f511ffe02b90588ffb00347ea47f5807e3f4a3eec05f1e711f6e02f8f4a8fa7018c84547d1808a32fa3e7c04920ad1efe02b90aa8f43015c87446d18da23de2379c6f31ee505ae2c28f9682a305040a84143828605aa372c6d10dc9054e0a0815282ab05040aa414f8282053a0b4c14302d1059e0a181668df71b4c37d46f98da61be2370c6d10dc11b8e36886e28dfb1b4c37e47698f421da23cac7dd0fb51cde3ca87368e971e543a547b58fa61ed23a8c7d30ea11cb6406872c89bb205c26e478f902e1e3a3dcc7f50ffd1e4e3fe87be8e9b201c3a64007900a001a26ec7cf09b91cb63e884dc88531ee421443458f260d12003c72d000d1cde39b80069dd71b9c2c490369db701447ad4ddb80b6433a6ebc057211937561fe90a49ba715e47f347058dae1c126e7c0571f81370e36a8f6e9b7307f47c34dab8dae3dc22ecc5af0bb136660308f5481c70524071468d8db21a32384c6d70e111c2e36b870a82c705140b145ef8db617ba378c6d50de11bbe36a86ee8ddb1b543764177828e05da37ac6d50de9355e1bc8eda99f7018c794467d8a6e19f2592c063210d1d261d98f7c816b1b5c05a44a58a2e3baa223c05100ae33ca1e2c35906a60c42149cdc3078a015c6cc8d57088e077c14982031bb636ac17e9104888f1d241f58dc3052616746e7849307c21ed43e987eb0a620f1402b8d9900a233ec59290490b8612947ac856d0ae215cc32b8dd31baa375c6dc8ddb0dce16cc22b85e50c4615ac2238f889b9f370c1e2805119f602e46ab805b1b9e05b488e80709b9f370c1e280571b32014467d80b91aae016c0b68f4b038204823a4d1170926370c05c8d5700b60a4c7cc8dcf0e9240e4824c59d20920f827ccc4930172370c149859d07f60f843da87d30fd63ff47c1856d1f3236e288bc0b91aae445c7b5511d801a047a88bcd571b860f1402b8d990172016c80b81c10172355c6e183c500a233ec02d8f4aa22705940604fa78b3e3e9c0de510b85820d9212cc2ad029a03e2129c25306960962840c4e308c1355e1e28d5700aa370a82fc6590b7509361268364a05f01fc05e4f498c8a19e26ecc1ed221534961078078964f179431147ad82ca0622380c0330839128e0ef8070894316742518f491ff9) (ReplayFast.packedGroup 6 0x12243d8906f1a5115660288cbb21aa36fa2abc1bf0176008420c8db7042601748678cbd052610fc1f5845f1a46456c6e4407d80a20f8c3d88fc1201e01f489b40c19b76125c6a940bb837e017401083eb018201446ad820f2242433c05d8de91986169403f83e50f62403c05e825b1f66117a05dc2930182014401083eb0b3a0f943d88793201e356c0df805d041e354405d866b196d03fe01780fe81770a4c1f5805d041e433c33580510b3a0f947ca87e50f661ee43d887f3201e4484107805d0b76155c2ac8637017616cc7d981db04b60b7c05e807f199244ac35940bb80a20f943d987b90f62403c6f78cc51bc2357424a807f0d66041405d4085848a17a40424f15886e188a6edc3a70791372e012843f1b5137162a0872d0fad36a623987bd0f763c2c7ca81b69ab7356c149802107d6030420b8da920d637aa6d4c0510b3a0f947ca87e50cd616ec2e285730406369a6d0c58b218536560288edb04c2436a6adcd95018206fc6ee8daf0266356c6d78ddd1b4237a46d1c495119d36866ee87d31fa53656010841d037e0a4c060805100420fac2ce83e51f2a1f94019805d00e2077c6aac66b0b891eb614f82d28eab16d40ec40c1837e017401083eb0526030425b8d550eaa1eb410790cf197a3e6421f87a70f2644a2690c15705b11eb601080c1096e1d541f582931ede3ea42e28d210fd103060df80c1041e0174010870100e1030601083eb0526371c20e8da91ede3ea401985c50fca1fa487b878b0f2611cc23b8dc5052614f46e687ad04c2372c060866f1b92110465e8fcf02ae36540c1853908b9367e6a98cbb009a40ba3d6c297017e0eec3d64d95885610cc85940c1897e233205fc0c1000a02fa6a8c2fd03aa048412d91129a9f3f9c1f24d0989de13e422e463784c218da681c59d0ae6411a680c5650c4533ce29c81768fef17b4042c08504691d566e3841b1b89111e3358d2720b106fe0df8cf30526008482b8cf90b52111c1f5875519fa106c20b8cff19ee07b433590590fce1f94785879f1f2a3e640de83e7193e376c0848cee8eab06fc67982930042415c67c83eb0eaa340c67f841919ee373c3d887931a1211cc21f843d193e34046ed86730fee2332681c3eb0eaa07b488f47f7892e33ba3aac66b0cd2198c67f8d0122b6340a0dfc02107d60a4c3aa8051037e1fdc6cd841b1b3a167433583e50f6234863c98cb788ee14f426747f780421d5414981bf20ae1fdc6a78497119d1fde1f5805b1bb632dc03f8d2108321fdc6ce4d21996e365401290a502ca3fbc2448d208fef01442ce866b07ca1ec47ca900f0f261f9405e8473220a16ec13084371b3e15b42b88da11b4a17946d1866f0fed06fe3aa805100420fac6e787b70f0a16a412e81bf05be1ec48078f150182415c0828d5106720f1c6af4f558a7a062278acf5501811d563aa8d969a4715dc03f8025047a026c78a83ce8eab0a4c01090571ee610646db841b1b8a0fac3aa8d2319791d5612e804f0ea93dce1f5908c8eab01fc012843f017a1d5487b8f0b0e9a1eec1e7809b08e615541468f72a2bb14f40c24f5582ca3d540df515b8b56160433685d6a1ff16042eb508da11a43fc6e35159887a3e2a8a1d12f08e535568a18dc49a4700b46ed8d55219e00440968d22a2af10ac225515587660d928a9c0c1020a06fa8a8c53d0305453e02d8070a29b144c3764d23a07a348a8a5cf390ead45262b885baa20b15bc33285baa1e7162c1ef505780420fac0ef806f00da441420d821b20ae366c25e88cea0af43cc67a8cfd19f2415c0998ceea0af415c67e812301ae451e09c8ceca1e7097439b888f1b5237147e781331aaa035c7f78123002a0ec48795105804244141f581df19fe367439b8dc6a287105c6db51058042441414951318ae619ac2df87e50f3e41f2882c1df07d644146798cf9225b19ac88fcd270b89441687f8d970cd601442ce9142a1ff41f4335879f225943a60ab80f8a0cb0f9432f90fe9fd31a048324d278fca34167ca8dce910f1a1c24244758a22112a010c293004211d4443805d1a4e33bc67c90e900ee00cc016802f19ee327c6768fe919fe16bc80e848d1a093fa602a8fe8a1d3017467c805503be084c67f859d0cd617143f387e50fd23c2c7ca879307ce125c67e90c9193e3e6467b8033099a0f6429e843708f1349e443901b1a4d40566aa8d531966014403f843f1b83370405e4fe79f4a11ca693c293004211d44438fe71a4d3fce2b885c09f3300947f94d2780ba349c03b8033005a44c2693cd5500a2077c8a34887910e3e6467c8cf3004233bc23a807903be086c87448879f3211d4010807903be086c4438d510e6e364c0998d27202a3692443c21b110d3e667cc802108ea441286fd0df037944167f38ceea1d3450467a4f9988ea00847f38f98a1cb11cc2df84372291415e16f90369fcf22ec0848107114221146acc539076205da23ac079004211d467782931ab2415c872907b19da086c0958cf488eb11d47f3901b842601e27f3cd5905263f9c01984cd20360f6223ac47500f13dc62d4825d1ee13e5e01983db8b0a0f6a6dec64508bd11d66ac90151b4a11d410d8d59202a36d40ef8d59202a00846af804d2296373223ac079052643a4010910503be013412e911f03761e043c9878b1fce00cc039800f229a01fc7cb8dbd219a)))) (q (q (ReplayFast.packedGroup 6 0x33f602990c4997732ec7454cf9809a15cc2b88cc79ce240ac7614cbb99760fdc74f4cbb809a331c738902b1d8615c420b8a971c26015c2cf81e90b821f943cf8cba998f2a5c70980570b3e07a42b983f1208d2a5e026805d152e3adc1018cc707d6105c7458e9f1ce21674335863719d600b46818cc980a2345454c8071041637b2663ccc7041637b466482af1a9633b602e90e699932a5c75b8203199201740394cc7998e017487a8d4b19da0acc1578ec31bda00c42c881ae99db017454b8eb7040601dc664c033006239c46768dec952f331c02e804d181a302c20d8213152e16bc87a8ded203a352c0fa8ec3056a254a663c04d1992331c75b841b042616bc80e4cc7809a33248158e71055a01741018ced198e37b2676c57319ee3a2a664c2ad00ba0c6c7618cc91bda0b640fa857d21c2084c75b8ced21cd33de01583f1032a3cf47fe4ced809a0fac20b8e8b1ce23ff40158cb399661f9a664c05d198f00c41058070997f0a547d685c499470e0c7764a97843200c402e8730908b161c0d641039e6e1f9c2df404d9d622a5c026805b21f23ac40268e8b108a328c75b8ded00b6040c2bf8cc68207328c75b8103199232fc676410399463adc6f682ad020533d602b85a92075040e081805b00e201cc10984191c2639c4015819519df34143b94ced80b633b4663ccc71ce133b624480fb1a95332602d8cc7883201ca651cded020616741fd8575152e328c72585c10fce1f9479b8f951b72352c06b9051032a00041f24a97806600bc54b8e709947453c1078ca31c2533163358cc39a4e16fa65fce7101ae2a5a422ce8b009a3ac44228eb70062453c651820b1c25328e1fd8103225a3a7a422c031009a08648a7410383be040c6f682478062453a081c1f903c207d475b8e13164a392a026c04d1d1501f612381a8809b36244228d15009a040c675802d1d62125c258807d1946384c02e913b00ea3adc0ef820b0b3a0fec6f683e70aea3312651c04d0b52328c3db8785207e41da651c8c31d3d01f66c484971a2a01341f5807d1d6e16741f387b70f0a328c70981ed20ed328e74f807d1d6e362424b866b119a19d43228fb3194501f61f58d89092e345402683e30f621edc22f900f0f0a16ac65f8e130426017422f81d921c2096c03e4cbf809a09742d49152908b040c675802d00b201c46c48eb103be21146f68cbf07d6330c70982131d6e15d47458055092e16741f38cc5a0863ff2661c3eb1d1621146f681df0b52328c682821b0fca3adc2ba87350b7d32fe0818ceb00b24322461c49707ea0f9a424c5ab2279211610a8ca28207362475881031a2a211402c8cc4908b3a2c7588d890206345442283eb00aa125c258886111863adc2ce884920860f9a461c091083239c474f844f087e230a424c059040607b40fc8e4b1c2637b40df807b1d7e3b0c3309148908b3ac40ef83eb1b12330c70981331c96085410d8ded1d6e008c11c8f570ee6341474547358cd63a7a081cd891d6201fc42283eb02060594424873521c2077c65f8e131987083c6514cbf997e22be2d48e8a8e6b013402e8e8b1c26125c2d4825d0e6a0f9a424ccc31b111cc62d7858703b607640d78ee30359040e42283eb1b123ac474584b1092e04cc4248e4b025a040c6a588af0e62384c02e820f21c122be0178023004a37b47388215058e21de2c981ae908b02dc0488eb110ee12c46c488450982233a422c8bb020e211243bceb1096222fc679834706a60ed41d58255098221dc457828111153316039802f198704b46a54cbd8b2606b265dc4b320fe016c6c44cb7a0f639c2659cf370329328e0998e4a993f00c403846eb80b21baa54cc02b0aea16fc3f38f0b1e6e0f3c0c98437046e407a54bc4891a952a4e015905103291fce2cf913088ab167c0f981ba889f113c27184548f7316a402b825f01a51ace30c86748c6f15cc6e88f988ab316741fb83e50f623e543c987e521c9155e13784398b6607720dfc26f1ef103fe8458f988183120c34480e2817701548124021817606fc21c8cef004233f4060845f15322a54881812d01fe33b2060c0bb087233bc0108cfd026633d2010c0bb0042105c67b841b19fe0a4c0df8cf90872155c1f580c08aaf33bc02a83eb03be084c8a28cfe887302ec0df805d00420a4c21c855719fa15645928cf521c2451a2acc0bb037e10e467d8d0719f20a4c010855719fa125402e845f19fe16cc0ed82fd19ea080c4bb455787d6106c20b8cff018233da21cc0bb19f22a4c54b81bf00420fac14981df0426083c67f866b0b8a1f943f48f950f26155c67e841719ee19ac2ce83e108ee11cc28f84ff087211f46e2455799f2155c6d18d068aaf33d43e99146818301748678c9f017f10fc7cc87a70f2619ac23940bb837e02ec109805d219e16bc0ec825b0042106420d83eb0526155c02880bf08be03042ac8cc100fe10fc0128dc08ab3017410985af03b2096c86780c10ab232cc52d8a5d025a328c2438cc7026632e4165910307860cea2acc05100fe009405e9015201e125c3d883e2818301440608d9f21b20f8a05fc55700a20a4c0df80bb0426017486785af03b2096c010841908360fac5928cfb017e33046f1807f0b4a437205fc0510ab218dc7f78165017e42ac80780250f6241bc66446378c6e32e409c8ca28c6f014403f80bd201e) (ReplayFast.packedGroup 6 0x158475b8d15008a37a43a28f37027604d47588d4b20f639c4838857f198e33aa549c57f1525341e0268c970ac23adc6068c0b041a42ac683803b1ab942ae0269051192d42962c18211101541fe34282aa9f0b018c17e81da9a9f00ec2c882d1035d15862b08e8a8e6b00e41ec4561809a325c1028d150ac239c439a8d4e8ac316740268c9707fe08147c2407d809a325c68a80450cae01f40ef856120fe3a2c6a7c04d192e01148358ded0b3a0ffc3fa84371a9e3a7a846c58f07bd422e2ba8cc6a0ff077c32b804d192e39c4205801f1b7736ec03545618ac2170a03ecd150b8601f42b0ceb70ce23b1203ec5c30b6601f42b0864503b136ee81087eb0b8915860268c9700c6414203ec04d192e081432b85c30b6601146068c0b1c9615840eb81db04da099c7458011001241ac6f6807d06ca0adc1558563035d1586725804d192e081432b85c30c8a158203ec04d192e01148358ded00fa36ec675506b8b3a0ffc835456185ea0be42e185b3009a325c02281d9001e002474583ff0b3a15846f6906b803a15d43f64561981a302c2b08dbb19d601f48074dbb8b3a013464b83ff1b7515860d481ad05861584832c23506c9415e2f68234a0a304bc6c450258ad215843504fcf8aea16643308103198d3ece00c804500d53afe09a8e4a8e63035c16380fa8b873f3c7d990210fd6409475f87311d6e166440b85c29f67013464b8fb3207f012c7454fb3a04a013464b8fb319d6006481dc81700d540be2c9803f07b91fb63f6806aa04b1cc475b804d203a325a7d9c7311d6e013464b8fb3203b104474f5015886e0f3a7d9cfb31d15404e09d8e4aa01f09041b24fe782ae035c7e9c2c701e93ece0268c9700963afc3988eb70b32205c7d980391ce215cc8808fcf8e623adc3308ebe9f67117c041804d192e012c75f87311d6e16647d9801b1a9642cc21b8e9f0cbe353a7d9c04d192e3afc3988eb70b323ea640b8fc49aa716648324731809a325c74588af1d7e3a2c40b87310f72384a398cfa91ce23afc74585a1009a325c6a98817181a302c03087311bda00747e24731807e1cc27d6c03d1db13ea675f8e8b0b42013464b88171f0b007c7e24cb7809a325c2078405196e3ac2398c20d0e613de62d1903a9db7055c7fc4d539d7e345476d8d531c963dc40268c97008a205c3a18cc900d53dce2028e9e999333247454f71809a325c00b801d003637b46a58f6f842e161c79ec2c7035d354e0268c971e7a007c00d8e711a9641ec6a94f3d809a325c75f8045102e37a43a18edb9f2a3a2c6648eda9bc30ac46f04def8b0617526f4c04d192e01ac09d81351d62352c83d8e8b07e639c26f1c57f079d37862be81949ba30fcc1f24dc98afe43b26e0c43f089e217a6dfc5a11b7700647e24db7874e0602216c42d0bdd368e14f83129b3f34143a14d5d826a352a6adc039212133e60358fb70375205e40b8cf91d6e013464b81eb040207dc7098e4b1bda2c9401d80bf1b11354e09d8eb09aa304a46c44a9783be013464b8c0d1816161c0d78cff1b122a5c683c0630e6133fe0268c97025e04a472582c71a9533e60268205192d205e0268c97102e07dc6f64cc9809a325c457c3f91d3d205e0268c97115e392c40b8a9783d6384a457c04d0402325a40bc1df009a325c1028eb70b0e2c940d78d89058e02fe0948d4a80fb0b0c03e404d809a22bc05f881703be106c75b81ed1c26017486748afa07e205e74580bf005a013440b8e4b115e16742d48eb71c26106c10d9138915f013440b8e4b115e401c75b48af99f222bc02e80591c26345483e879f0fca33fa457c0bf005a01cc67c804d07d6105c74f8e710c6e22bc54b87e4817f02fc0ef88171c96083c709821b1d6e167c10a8ded19d6008c11c8f571e6e1f9c67c8cc899ff3a7c31bc66b07ee16fa05fce9f19d6013405f8cff1a0e01dc1f5841708363a2c73886371d6d341e05f8ceb006600c47388ded04a608e46834cff8086017402c8e8b1c26404c68a40bf99d6013440b8e4b017e00cc20b80770086017402c8e8b1c2634540f081ed00fe37b475b8f710b0e177416f85db067216ac1e38676817f33ac05f8d891ce2009421f8079009a0fac20d8e8b1d6e01543358da8817f33ac0268cff221239c46a883eb08363a7c05f8eb69aa333ac67f80789a0f10fc227894499ff205c72581df042a086c1078ded1d6e384c2ba859f198e3cdc3f38cc99d3e19ac2df83f71d1532ee1e78eff0b7d2a5e6828e12915f100c33580ff19d600b482c87e51f2a017466483e4902f2a5c70988af1976205a663c0230472064a65dc04d197637b42be857f198d32ee65d8eb7152e384c0f4831b009a08646838d89062a0b844ac481799763adc54b8e1303d20c6c40b8d89062a0b8467e877f1e6e33fc6f6821912b133fe65d8eb7152e384c0f4804d19fe39c4815907b1d86352c1598f8499ff2a5c70981e9005634a40ca81931a960ab411c90e919d5205e65d8eb7152e384c0f4804d1d16015c40b8d1520ee1dfc79b8cff1ce2341c6f68d290056352c0ca802f01ae4142694c029055e0652683c41b0062086418b4cff99763adc54b8e1303d20134815907b22123b0c6a5821905663e146f6481799763adc0268e8b08362a5c70981e900ae016c0398017006200b46f68ceb0472064c3b9879f1f2a375c16f90eb102d)) (q (ReplayFast.packedGroup 6 0x1b427f3c7c709213ece0e68ff09f53184c303856a9f4f0e6437d4fa386e61a4c37047cd8f9a12727b9c19705420b4a7b8c513071614bc38883b31e1a1c24385860b1d6137061c58dc09edf065c1694ed58c621bf2762c29f05ad3b0e2c583dc9d7f071c187480390061bea6e0c5131b813ade2d981d69d6316c47b64e9f902a1bf23e4c7690f91370638d8dc09d17093c738c58d035d39ae37382509c97065c16a4e138d1e0b5a6f6c061002937a62fb86de9b83185c7864d8990221e5429f4d63874a1bec6a8cecd0285352e2d886c49a5303a40a84d1586b20942675c35304a124462ff891089770f3425d8e6a86df1ac437d415586de141404a80ef02a91f363e6881c998f16440d54c97849e30c61178622835300ec0d44c2d82021a9c1894c0d838209ca54bc5870355205e40b8a9700ae01546164a97902e313c0298c30902f011c024804b1ac51f3e2bf8cc68b87161c01881ac8ac307d466341618b0605d205fc03501fa05140b084fa80fb017c76a404d952e15840268c9700fa005c00e801f1bda39c42c383dc80fb01f4745804d192e3a7c1fc87cf207501f62e1807d152e3a2c0268c971d3e0fe422b84590f9e158405f8817181a302c3a287431e163cdc7ca8dcf07ca384c2aa8061041a08446f68e4b198e00746f08193032a33ac7618237055e020c6a580351db239c41e784370166058427d80db00292a5e3e78561017e205c03e804d192e0fac54b84151d163ac468a87450e863cdc7ca8dcf07ca0f8c7098555092e018410682111b1237b47258cc7003a065467582af010600e476a8d4a9a2b0fac3e78817009a325c0358561152e1054758804d192e3dc48094d0780be33fe06b8f44999316a40dd4cb78d421a6c14f9074952f013464b8e71003e158405f85d107d61f3c40b807d0b86302c22c84571d3e3a2c0358fc50e8a15542d48f0b1e6e0f3c7098437087e08341088ceb1bda392c0418193032a37846948237055a3b0c6a586a1006a3e240b080b2915f1dd466347cf809a40fc64b4561809a325c81f85611d1517b606c82aa8ac33adc2ce804d192e0ffc2f68017003e39c400d8d4b003233ac1f2804d192e3adc1ff859d0f6a1fac2b08ded0b263adc40b8ff30f9d17b60268c971d6e0ffc2ce90330bd91f4603085568bdb205c026806b192d15860268c971d6e3a2c1ff859d003a3ea2138c01d0eea422a12cc59f0aea06fe33585be817f3a2c05f8ded0b8601f404c8e130b5233240268c97003a012440b8fa282eb16ac33885d6817f013464b80bf115e3a2a05fce8b037e01f46068c0b0ac23adc2c382591a961f4413880bf1b1217b415b82c905863b0c54b81ad1f920d940ba82fb02392a5e01f848d1ce117b62b08eb70b0e06bc01f803719d639c440b8dc11d3d02fe0268c9704b202fa138c7d1009a325c12c8d4b0ac23adc2c385c30b5601f40df8c0d181600340d782b705920b0c6a8801301be1a342b585ed06ca09c40ba80d08fa3013464b82591d7e352a093c16d024d09662b08eb70b8606fc03e80991c2600ec7b7825901ae16a40268c970092205c03e816d21e23c9424982df21bd15860df804d192e170c03e80991c26012440b85611c96096409a8d4b1a9e05b47928ec305be3e9a2b0c5c300fa026470985a9009a325c02488170ac233fc6c487d11bae06ec16f825b0fb91f462e1807d0132432c70941bf809a325c03e805f1d1636240df8eb707fe096467f856186760f1c76242598b8601f404c8e131b12205c8a08e4a837f01f402f8d890012161c67f81ae813301840df407d809a325c03e8e130ac202640f28259007637b239bc5690d41026639b804d192e345402280991ce2007c03587431f2a01f46838e128e6f0264738804d1ee6325a04cc56100fa384c0268c971a2a011401e825901323ac483d8eb70e6e37b400e901c8e6f01f47098561007a096468a859307ba3a2c1f5873684b3158403e8e13009a325c0f281ef03e637b47258f6f1d6d02662b082591d6e3a7c65b809884b3013464b84130133096404c8ceb0ac200f40268c971a2a01140358131027600746c48e4b1fce37b23e7cec305a206c41ef80a901f1096603e8e13009a325c68a87430f3e09643e88eb684b31d0c7ca856100fa384c74f8cb71a0d026654b8eb70ac200f43e78ed91d8615c403e8e13009a325c0f98d1500fe006402283dd07b2164c21b8ded01321d146f44099809a325c00c874d1e6e026412c81948f9f0fac03e8e13009a325c68a8a971d6e167c0f98fb30e861e7c3e74a97809a325c00c8561007a01f4709907b1d623a2c2d483fd1f8a079454b8dec8ac3013464b8d4b0ac23afa828c037035915866a585611d6e01f4709804d192e07cc00d8d15008a407683e8783204237a680e806a8ac3013464b801b00fa384c68a80450ac237b40f28e8b0b5241dc3c19021115e01aa683cdcf1d15158610b85870b8616ac0268c97003601f47098d15008a07ac74585a90f9e176c3c183eb204201aa03ec04d192e158475b8d071c962c946c480bf0ac23adc6838e4b009a325c6ae8ded03ee01f26aec03b1edd01f62b08eb71a0e392c1088f7100fa013464b8d15008a35743bc902100d60fac2ee4d5d8b8601f42b08eb71a0e392c8528ec30afa3dc4663819519d60ab48744d07809a325c828804d192e08046838ded003a) (q (ReplayFast.packedGroup 6 0x463e8c18a11144e463c0ef81f9143e12242438a191a9e291a8c7d1810ae605240a285c109121f9c50c8f37090e1f3c5238a1f059600ec07e51838ae605240a282032306170424487e71e6e04ec5088a190f9e121c50f8a4700760b4407e51838b3a04ec51751818b3a166c24390d0a2cb17947dc50d1978e2f2c7a38bc29817166c2e04c078292051407b45e18aa20f1c0c244538bc21cba0d5c5650c55063e20a85da82eb459c1a6835f04aa13e4273817514f6063c2298b9b035628fc018916517ae10fc43a4bab816e34225bec20522d906ae0ba834d06be09548b3818f1736005c53d8c0b165e00ec0d58bf3081608145be8fc517752df62ce8bba83572e6c6058b2f16fa06ac1f98bba96fb161c27c835f06aa077c0f5820116b22df42d781d9233215ac2f7809921a106ae5cd8c0b165e161c56b8bab0e863e542468c071776373c5ac820d035604d45be4c0b83ee1f3c3bc90211776012c1f9806a831f29ec00b803f006645945978a3f03ee063c60580171776012c03583f917ad302e0fb87451e6e064c2b684f909ce11441eb418f806628fc01f8b2f03ee005c1ea91810e8a1d0c79b8f950326063c845857d055a2fcc603841517762f9c6ea86a10d02302a8c0c3eb175701ac0258bba967b01fc04d4175869a0d7c12a916702ea2eac11e84f909ce2cf42289181146545f63388a4e967b2eac27c84e70066114c019823d167945d611e917c9a47051407588f0975713e42738a11006600c42299165167b45d44d0417582ea29ac0ba918922ce005c5d587ed14ee16ac6918b3d07f229ba59ec017009601ac3a28f0b1e6e460c52d85791679460e00b814902963d14533857722ea0f3a691ca77069a0d7c12a835503be07ac0fb820114be296c8cd81d90b0e46825d5c0170fda29dc53783f91756077c0f5809914bd2eae025806b1f8a1d142aa85a91e6e297c04c820d167b45940c98a5a8fdb012c333856f040a0ffc2ce87ec82eb05d45d58b3c957303ac564417589f2139c2288175047a459c1a6835f04aa21d4025844122ea2f4c01f8667040a41ac1494175a2ce2ae40ba4bab88822eba55ccab9167b08f41a6835f04aa13e4273845110e92ae60fb8579002e11048ba8ab907d622bc0258bae957310dc7ae4a9580962e2a0bad189047a459c1a6835f04aa13e40a484e7029605d454a8f450076085c22989a108862dac09a8ac4952b08f41a6835f04aa2a5427c84e708a20a4c334899f0ce22cf254ac441052505d654a823d00ca0d341af825502ea45cc4294175847a46248b3834d06be095427c814909ce052c7a2803b0b0e114c0ba8ab903562eac0f58b45157a12345b04baba2ea251255cc23d16822dac0f5918282eb08f41008174952b08f48c49167069a0d7c12a84f90292139c0a58d2304022ae454a8f450b0e114c0bac94502ea110c5d54a9581322a5255ccd2322ce0834100918f0e8e1e4c1498b210cd211041fc8472952b2a5403f8201047a005c8c787450e9a026c2218ab89a47348c10682111631348e8c485ab047a0d341af825506aa02640ec919f0b0e348c8d0c56921a1467e1a6835f04aa13e4273845123020a4a691c0990b5605240a58f450b0e3ee48cc8a9f16d6110c69183eb0bb546661ad84f502de46628cdc35b09ea296c53b8a630b0e16bc0b7919aa33b08f443a519b8ad646660d5868ca32f0bf48065195959204d45b74ab9963a00f455c91938292051c09a812916322b9c8c8c2fd0239444e2919112a31f005c27c84ef09ce13d48c7806b0096445a8c7c135157200f458e83f31641463601e8ab8a3171f8c035518989f213bc22d518794aa04a452c518584c20a528c1c443128946062208874a2ff16bc0ec517d888621d28b2d17d22ca29ea8bec239047a2cba8bdd17b04c209745ae517b89f213bc27384f51536097c55751799f6e01aa8bbc397077945d68ba8441087a299a8baca6f08862e3a8b9d17303c207dc5115173962a07ac50f5171a2e207e40f68b14a2e32cac0f08b54a2df0fcc7e2516d8b3a3f128b5c1f902063d5a8b4c13b14e5459e0a4814b0029459611d8a5aa2c700c400a5161820e059a0d5c2c90355457e04a81528987130c45f51538c0a18442b5479b819e36f23c8c39305d60ef43c8879aa2931b6c2f584faa28f140c69451458222045c00a472d8a421b4c0a085030e5944f626a84b0a1d30b44874513b846209e289cc60f0c0615aa89bc6970d3215aa898cf630a8144b62b3855f0d4144ae215844b2253163c7d683dd223f02940b144eb89e213ac257511382861dae3b58540a20b205476783a521aa050c31780b708c9440e29890e308c944061d583b90e5143e672e8c8307e639e2878c38d0de1124623e84bd0921407628d901ca1db406416950e98b2206c26c4c53108c909ee329827784f60d4c13b46d189fe362436850e583820c5286ec7150c87190c86e50df878a09d286ec3b70e15431628990c4a1b7120407150d987023c327f3c06103a9203e7f3880ea1ab0e9429486fca19710cc04750338b1a06b2709c0e51c2505561ba81550d261da440990328e6f162439b8626a18b1c7c786504d8ace4132859c50b0dc542ae0e181cd066d429617e80631e4917b634485ec9e5b02dc79650758a6e36aa81fc58d035540ee2d88654a06717fc28586e4a03b0e3478650138a16) (ReplayFast.packedGroup 6 0x26c074817509f20d7c0a4834d09de139c27a814b01de093c88b81b703be45cc8c08b2502de2b9c25a8b39093626748c98015231a3e4a0dbc5811b7e2cca077c093003205d404d80e909f20524273814b1e8a11340db8b8b01de077c106821716922dbc024874b80d61d143a18f0b0f3e0f3c7e1857b21a103be0a58149028a1d2c4a288e7002a00ec0d180ef15911d2e0f5820112122d220dbc019013603a40ba804b036e1edc3a5806b11fb077c27c84ef22b6116a0dbc04b09f2139c0a581491e8a11340498019013603a40ba81b7040201ac3a28f0b11fa083456048fd89f2139c226885e836f012c0a581491e8a006447e81b712a22a7c560cdcf07ca44cc5a24a9f9aba012c0a581491e8a160459289cb0cae372c8458ac492a3357447e804b029605247a287ab0e9601ac0f58a9f164a05bc4a88af320462e9a54fc149028e2af4094813715d62d4485f811f16ca124c2d28b6092a3012c47e85810b5e25424e5c5af0bad25466d486570bad06de025814b02923d1400c8b6b12a207ac5a081b70f7a272c3d3874f167a2a7c04c8b191701272e0a581491e8a2dac0a383cf0aaa2d848cc84931582047c0948aee836f3c2c0db4951829605240a2894511ce005401d81a3158203be077895091fb083410b8dcf1681024e0ba809b01d208e447e87431f2a024c56d89ca9633198c23949cb89f213bc27384f5222e2c640258bcf04222c940b78ae720462ce2049c8fd0e861e7c3a28239046e00640ba809b01d2160410089cb012636fc56d8b339666465633690ef17863e4a5e7cdcf16292f0e2d58149029600541e985d495b708dc27c814909de139c0a58f45089a039e877845a81273c2c11c823709f205240a284e702962c847a2844d171643bc1e78bbf0af63de45e18b49179e083456488e70126039a4e5c04b1642459c01d89ca91fb08e404d80e911fa012c024804716922c8457b9167164a00ec8ca49cb826a2b2247ec2390032026c074806b03d6080447e8b49164224265b78b251aba2bdc0948ac891fb0a34145827f040207ac11c809b01d205d40a4814b08e61eec7ca83e50b4223f47a28b151666469c58c48fd847208dc04d80e902ea13e4273844d21de23f4481cb331702357456d48fd86be0d340a28355025203ac47e8903121619cc33683c904ea2c9458240e989f205240a284e70296051c53b8a3b17a62edc00c83f9009646ac074823916563d1422684211212024c00a803b15a6039c3a2806b03d608040948b551b2a2de2073c0e70e6503a653b8a3b17a62edc8d583f909f205240a284e7029646a45958f45089a10844848997002a00ec0d18ad301d2272a8d4c04b07f200648d451ab80960fe400c8149029610fc5cb8f45165646a60fb8f83a14622ba6e4c4051b923e0a8d3c21122b5469621f88c6a347093c3145169a2d2298a6b1c5291ac546863398a4e9f6f01ac7db8f789b933c0c6e4519f847221aa8cdc149028a00ec7e9519784022de26cad19715fd2a6e52f8b5d1692365454d51918032007c533518fa31e4644438828311614646140828910f1463e435888d051e22128c1c5a11f8946060fb82011631425e10885d697671f840dd4b9397660ff41f98b9297672e2c2048bb29f9f007400c8a5a9f0707dc3e74be187e62eda5e7c03b21d12df61f58b7d07e62c245db4b7d87d62e5c584c5ab0ba9026e04d8b0914660fdc5174b09813610441ff8bae8d3f28ac1f88a2e8aaf102c1ff8b8a89a710dc84b409b8d3e081404d8a6f0cd62c2204dc69f040a026c2dc8149029600642ab8f451f0610843358bcf175e2f842ce804b0aa201ac3a18f9516c2124c26945578d3e2df410285b909f213bc27384f5222e09c47e78049008a011c5df8b49154a2bdc04c855705fa089a85acb8b152a2c727c1c019040a16e427c814909ce052c7a2844d08423e0c852d16d17153e0e00c90a5175e16740258f82a14b05240a2814b087e03fc4b089090b3a00540ce803b139603a456440078126001a845c12915e541ae2b4862a961305240a58a6b161216740258f4514ce007c7c1d18b20b12df600c8b7c9613296c5358a95809641aa34fcb091486198434f8a2b14222a54519480780ae201a6cac07f1b292c260ba8a4f0cde1a7c5158a1109f2139c519844d0cd610fc4624a959f3210fc8a1477783f2422a34fca1102ea0d7c0a4834d02963d141278a1f047207e47e78a430bca1a7c3378a4e8d3f162c0a4814b0c4e28cc335899907a6005204dc14902962c2404d8a1114563d1450f81f921163cdc3f3814b02923d1450f81f90aea3ff4517409b840a026c533869f0b8a19ac5c7469f803208143f59021152a01aa04dc20502ea0d7c0a4834d028a052c7a2824f0136296c2ba801d0eee1f9c79b8195055a04c409b8a5914aa00f434f4777829605247a28a5b0aea3ff4535409b8b16026c0a581491e8a08143bb90210fd6171433582928eef00640a4814700d604ec098804916322b9c8c88b14813700641028239211609c47e787771e6e0014025874f0fce026c2e284370cae189c2f28bbe96132c240ba4b6180960f9a584d18f040a2c2481087eb23023e0a584d18f2306081400f8489090e2c24035804b16dd2c260358b09009205145b090b515792c260a2814700d604c40258ac9214a03e41658b08a33305240a2803b01ed))))) (q (q (q (ReplayFast.packedGroup 6 0x3722533cbab155a024402c817494b71d0c7ca8dcf177528561fc8bba942314a40a149cfa25e0f3a4d9c56f03e616fa4cfc5bb1dfe3e624cecb0502622faa4a2c50f06f21b8a49ec10b0d622c32484c797077915162a28832919b0fdc81c4873828a051c0c047ff83d608145aa425987f236fa073c09300122eac50a80610ffe0d341af80e704aa010c51f8a11047a09648be8a11147e08f427c84e7146611443348441133d0966511835f06aa290c13a825f0cba21cc0ef878681cf09640738a430cc628ca073c7ff01ce077c8ad40e78bca1ffc2d582590cae16040498bab142a017c50d8061144628bc1af834d09ce039c8ad8217049e18942ea83eb0f7e292c4668f6c81cf017c50d8061144628bc51382e101ce40da466c6ff019a195212cc7ff01262eac50a8a2f00c2288c02f8a1b14220024277835506b613d447e88cd0472096450f8217144e0c3c170893d0cda242451b84ad092e279a49eca2306be0d54521827504be46844d948cd8ffe024c5d58a1500be286c0308a23145e010c27784f50f0e290c3368909146e12b424b88cc92131ffc07783eb12111e1e12f87871ef1242651987ff01262eac50a805f143601845118a2f1422010c3df87b91496290c2d6866d02d6372c51547ff81262eac50a8a2f00c2288c2d4805f1436284451d81ed0ffe097c5218a330cd60fdc3df80ff149628ac2d889090bca40b45238571198924260498bab142a28bc51d8a3307ee19ac0308a2303da284427c835f069a0514273814704aa28fc228823d088225144cb899f044a10942f0867a8fff28540308a3b127a089450a893d00c2288c0f68043145e16a40dd87810f161ffc51f877f1e6e1ddc50f858d001205140a38909046e43040d84909942a018451181ed008628bc2d481bb0f021e2c484493d80c2288c0f68043145e16a40dd87810f161ffc51f800904b2242614a866b146521ce422917312791ffe11e86670529137621d84dc84b308dc12c4447828a051c0c14259847240cc50f410387fa1ffa07ec149028a006c7e78fd314a903a6015857f10e61f3a049c09302ea03a48c480fd02062f4c109915a8207024c0a4814b22c603f45378103012624245c784f909ce11341af834d028a093c12c829303f2459c4a28aa9079a250a081c09301d203f41af8149069a052c107820b049e096400a829316e60d341ad802f159a0b4c157886c81fb024c074890901fa111c0ef82130416040c5cb8b2b176e10fc01282390afe064c1f688739e060f3a081c4f909de139c27a866b10e6040c7cc80ff0f56167439c8777222d040e5c58b1d0b3a1ddc2ba810290e70fdc2018b8a888f03a4223918881fb03a48c480fd088f026468440fd812603a44848a67231205d41a6814506aa0d6c0a381df0426083c1058a7714c6296c335840301fa00bc0378a5505a60abc4e781810cde0f2207ec02b0ae605240a28a6b0b3a18dc3f38f37032a36e415680fd14a909665378239052503a61af83550296051c68480e904ea0342074cd0904b20d341af899d049e03a40a5814701a221cc3228879088e19ac5db487389f213bc27384f514d608e488b4259869a0d7c4ce824f01d2024c0ba84f909ce09648c484471212113443983f707da2e5a439d171028a459c55488b9105e02544394aa980de2a7e411885f012a214a484c14902962a7a223c175069a0d7c4ce824f1211096627c84ef14be296c0f084471f26096453b841901de116a12cc1e107ee349c12c44478292052c2238a67153f00cc00a44478b520fb43dc8a7f21de111c53b499d829605248b1809281d303a45d7495180663b0a074cb4d012605240a5814701d2034412d91630b52015c53780930292052c14981e1037600543bf80331e6e1f3c5c740e9969a29bc049835f02920d341aa814b04e62aa412e80150062093c8cf829281370ac449f4093812628cc5d7804b153e29bc04d80e909f213bc22d845d12a22ae45a68099133a077c7c1829292a3026c074817501cf0fac077409382ea026c074858109f20d7c0a4834d09de052c049843701ce2a7c22d845d0cda43bc1278f4516fa26744a8843f17162b065a28ab983d642824a8ca6b14be16a44a84a9f8292052c7e78f45232125467e281eb03ee080452f8a5b14c63574592918681cf024c21b809b01d205d427c835f02920d34277814b142210fc5158f45049e039a049c175013603a42c084f9029213bc273814b012628445178951143e3d142268a2b004a0fb48c485e50cda188c22e8a4f0dce291c2bd83cf0f463e546e78a23133b083404c495189f213bc22d834d06be06341278175013603a4484c581232903be2c088ee812705d404d80e90b02024c1f583f901de2efc477c66d161103be27c84ef0c5e116a049c175013603a42c081490296024c535804b01de077c0f581f714be296c7a289cb2322299c32b8da881df012c0a4814b01de296c7a2919114ce06de03587451e16428c1e740ef809605d42c0835f069a063400e824f00d61d143a38f0b0f26378c5338b1914fe19b45e190ee8127026c074817509f20d7c1a684e7003203bc0c681f71b92093c049844d171643bc6df8b9e8127024c077834d06be063412788ef22ce00f469181b7159123be0a4814b002a0d341af818d049e051401e83d311de2ae40dbc1f70032012c7c140ef8126) (ReplayFast.packedGroup 6 0x462253bca9b22f633222f0c09300c22ae42f04a6389f213bc531865494df0f3c781819294cf13e42778b0d14c7033422e499d88923f2a477c4371339155e8c480070aae16bc004809302ea13e42778a6304de11722abc5570012024c01b8039002e128c0a28b45162a2d2402583f300d628543a282371e16299a2f0d18316b9155e00480930072155c5c98175000e160403284a314ee107c477455780920024049801702ea001c2518a6f14ee16ac531825b0aae034c5e385a719f1034e2d480d28aaf05d42518007036629bc0328a770cda16ac2c085e50012024c2ab8037069a139c7b6915b0bc2087253bc017009201ac3a1879f1f2a3de46e78bbe94df0024049803914de0fcc2028bae94df2e2c1fc8b8e94c716041a684e70bca19b42b586551682155e31180a70c4909c63398eea817303b40758828800f05d400380b907d642642ab80b9000e05d41f5909917c22e5a05cc4a3017229dc5aa8bb714c616a41384a63817229dc5aa8049000e298c5cb806502ea29bc595858d15b6092c0d88225058e0b24569848d17f52a0e01b801494ef02e40038a63172e007c2518175028a052c5db804b14ee2cac1258037016610dc0db4a778096298c5cb8a6f006a2b4c2bf804b003e128c0ba814700d604d43a2874316f23cdc7ca848d032a2fec15685890d421a045ff90231b2929be5318b970afe007c2518145029601ac50a8745046e3c2c80a80b294c705d452cc58b0072430a3c6c7e70b8902e600384a302ea462405c8001002e007c00e801b052e16743c6866b14b2112485a8ac5049643a45d18a5fa08a3fca52cc145029629623c6c175028a052c3c68a598166092c8798b1c817301942518175028a052c5318a59015a02ac537823704961eac52f80b894df10dc597878c94b3298c2518a590e8a01ac022c04300892966251817509f2051427784e709ea052c7858f3714ee29bc7c58437016608dc1258a5894ef36840ba4a6f89464292531c1750946002401c803714ee298c21b8a6f1e162cbc5c5878d163a19ac54a4a77806e002425184f909de139c27a823714de3cdc52ccf5714b2445a537c0450e8a01aa022c14b028e012c024804516922a9413780d094c705140584a5f8e723d5a52cc4a322d9267611b80b28f1b11245c7429789f2051427784e709ea052c88b8b8b0892092c0594271802e3f12003c4a301263424030800715fe09c452f8b491b7e2d72138c4a301263424030800715fe09c402f82972322006400d8a6b14b22a1c53f8a55100e04bc2b88a630f1a2a0a14bc0930086128c03587430f3e115412f80930086128c2cf806b0e861e7c0de82df1f2a0d5402f84ef177e2c144ce87bf07ce04bc609849317021b242f0870a84e3024c0218a7716aa2fdc00c8fb6800f024c684806115fe001c5db8a7716aa03f600c8ab8800f2bfc04980430012128c0038783204201ac00c801b180e2952003c4a31a1203f457f800702ea1794049805f00c2010c1a684e704e216747e283e5232200643d8858b14de2a1c3c9866b0b622c347b68f1508e509c62518d0901fa2bfc00381750126017c0308b4915ee409c5e385b1161a2f2a003c09300be0184021825b000e2edc5a48baf052e1152003c0930086001c53b8b55003216a467c40078126010c032814516120a5c22a8a5f15d609c43358019162a218c418806b044a1d0c3a3919b0f162af414a80d5000d0a5e0a281470f021e2c0c0866b07760a5a584ca6f169a00648bc8454950f29dc52c8a5f150e0ffc3df40fd8126342402f80091612006452c812f01fa298a584c0931a1201840ba866f17962ccc5848ab916a92d0659c8b0d1ed92ce6277835506b613d434686e70e112cce2ce83ff09463f12597c573079d2c362f286ff0cde195257fcaff07fe2c261fc8bd295ff2edc2088bae8fff3c6437144a382ea077c47e84a316122b6c04987ff00c22bfa584c20503ee2caa57fc4a309f213bc57f8464894723f425181df01ce28ec56d81f9143d2bfe47e81df0ffe16cc5798f85040a07dc57f8b2b0b1a2b6c0498009035e0b1c0948ad295e708148cb4adb806e2b6a577c6e7149d2b9e3a6809695b7163412581ac8947128c56bc02d0012024a251c4a309f213bc566c05908b92b2601780f6955b1f840c94a7b86be0d340a2814b015a02c401b825082eb05d45eb4a679bc610dc05845e1828a051c2f04a158afe00ac3bac775032505d650a817514f60d7c1a68a5b84a228fe27c814509ce052c05880ab0072112a50ac17514f613e40a484e7029600dc52d84f909de117402c8a3f14ce2d645dd8a1502ea29ec0f58d9f008601ac00d905515ad2aa605b845c942b2aa450a8a3e95532aa41f5817514f600dc1a6835b17760fdc1f683f517e62e6c5f382190b0e41ec83681af200e0b5a554c14902963d145cd83ed1775299e27c84ef14ce018422e4a6782ea29ec0a5803709ce13e40a48a5b9e8a112c7e5417581222eac556817514b62b220bac17514ce28fc27c84e7012211441f584051e762e6a52dca67147e07ac52d417594ce28fc5978aa917e610440ff817516b20124138417597562ab4048806102e92aa65d58aad01222aa4564cb5900c2024a554cb2f15522e6c5648a67147e079452d4ac989f2139c048845107d63d7252dca67147e012400c8a5b00d52aa65338a3f0032)) (q (ReplayFast.packedGroup 6 0x1642ab4bab811208d25d3c25117470adc1b24b9f8a760ee43864b9b8d7215aa5cbc8ef03112e4e117842c971f1cfc1de4b8b8ba619d25c0c389015209525bec38901523bb25bcc3b106c92dce0cb886105a52dbe085852702d12dae2fb90b296cb067c1134b5d8462240a5acc35904ad2d5615e825696a318e431e856a969b0e0c0d2863f8456094231dc63b0c7e15aa457c1f7115d2d261f687f88abb1b4c2ae42f187e20bc214bc5a9052d039e1fb80e69367167c4d94b4587ee354a5a0c57f19ed18de2ce863681ff100c07f47f388061fca59cc3f11a0529562c78a5496670e8c76a4a438856290a4cec51f13390d562cc83548afb15c460541758afa05d2595c04b1ba12c862939160831f16140c74b1d86e234a258ac3831c952a560ff8a94961b013c83b4a7f86ea29fa537c52914dd0dbe1cf836e961314b485c4b058a5a286a3a5c3790e952bfe288911095ef00ac6f14aef8b622c32575c05719912b5e2838fa295a7016c7f74ac583da41f2560c0552045292e29c8a4a89a716342694abd8b1e0d8a552c03f19792a6e1c090c49527146c87845c38432170a548c4191f2d193e1db864f038a3be2543c4ff08d6150a53fc50d22bd29de79d9099049d29d629488091d9e20540a18a7384c24352537c3a50df529ae1bc850f0ec63b440a88e131aad299e28380eb06f20542531c1c11fe10dbe292836e94ab0f5c28c912894970ed40678176948f14842a04a43a24e113251bc2a10f6d28ce3958f16945f1cac05a4a2b8a3e140c2a04a2394ea29cc27d4a1f8232356250dc5110aa52866293810702d126fe29186d30a8615743ea862f1d9e3f6c05b8142937315047b186fa933b12e47724903875e3032477c53b07721c22461c641016921861ac8349032e09423dbc27504f2020c6f647858706345416a474b8a1e054a3a3c1530ed2204c371474580c23f72399c03d1d851a7e3108dc28cff065c11345e18bc222ac14488bc8bc326fc77e89b88aaf0ee489144d3806e092c0d843438b124592178c59d0ae63ff43f28f95097a2d82177c2f106860bba22ac04908a9114e79b8a9286c700f41ef43558ade417a14bc0bb20a633f2138c107021224a20dbc14902962a0a0c6c589213505d615a819481cf015c6a940459e162cba003cd09000e06340738a2f008a28dc02f8a1b00c2288c2d48043094605d451983f50f72230c3df8a430f6e292c3c285b11992096c5868a4e81cf0114003818d146e039c25181471fc2096c5198271144628bc1fa80d2831b063456b9166831b06dc02284a309de13d402e806d00b2016c256835506be09cc0a38855107221840838aeb04ba2a4205fc57f0319011614b8007017e01140ba80e721321a7c5158573145e167425184f909de28cc31b87e51f2a116c22e8dcf14ee288a022c045000e28ec14bc0bf036f13e42778acd2192024a05fc0bf15ae06da138c4f909de29dc22d41b789f213bc566916681a7015c069418d805629ba05fc045000e039c0ba8a59084101160ba84f909de0114336845a808b001c543841b082a28ac51783eb02ea1604251818d144601142f285ab017e175c10b8a1f005634143b987a301de134c6f140bf8b5605d42f280070836105451580e7028a052c0db80bf049600dc05541b781ce16042eb821d04962bbc312418d800e2a1c20d8415145628bc07381750b0217840db818d017e3d1c52740bf86c613e40a4834d09de0d6c27a82d5148e123405f8a18831b05d42c081b70836001c52585a5031906de2d79096831b106c0038415145605d407385e1143e00ac2bf85af07d61604251818d149e1b9c0db87ab0e7203bc11b8270836f00ac6f18437213506365138a4b143e0d6c27a8a470d1a19fc6f0877308a615aa077c02b0afe064a022ca2f1466290c5158a2307da1ee2003c175000e01141f580ee808b13e4277845b036e05d40038747031a178459085af0aae160425185e50cda01145c584490ad61ccc3114045808a1d120c6c1b70e8e155c0ba8007094605140a58b49009223bc0c68adb04960a5c10b80b3003e2dbc21b874a91df06dc5a480490e8e155c0ba84a316421d144ce8b8a8e8b007403587451e1605140a58a1511de378a3a3c4a3036e024c5d78747008605d4003858114d6006403587430f3e34240308b491ef22efc2f2866d0b56188c481856a8e8f10dc0498043036e001c251817514d6006403587430e8e1e7c3c98a550b563424030805f16922bdc5e58a6720962f1a52acb19177d06de00381b70032006c53191911f9e295483d8d5d22d1298e0ba8557036e007400f8a63133a2c72531c1750aae05140a5824b015506de0db91888bc3083456d41b78bc205d40038581094613bc2f2866d14c6188c3128437089208dc12581b70d4a29dc0258a15158129de0a5814704de018406841b7809606dc58e4a638aae17840ba8145029602b431080aa8e6716ac33685e51206459a2f0c175000e160404985e10bca19b42d5856b0e66240e53185e5069a139c59c86ff1ed91cce0498175000e2a6c2f08d0900be01842c085e50cda012c251806b0e863e54311804b15720f8c7c98aeb092e10545a845e18096128c03587430f3e1d14049800709f213bc27384f50bc229dc0318fc50aaa168453f8aaf160a22bc03f873301aa04bc4814a9b800e2a1e0ba80ef81de) (q (ReplayFast.packedGroup 6 0xb4a5d7cbaf044544ce9239133015d49462ba8194a49f179c232524d9efe489a925c2d700760b52924c15720a1491e0078009015d49163898f16a48714a41d2816894230e9450852418b8e108291fd00d00e548f68068f8ea1870ef43cb90c2a47714ec06786532171027e118809f223948e62c3858305b1429629890a4a467033c919523781e2436a91ac62f016e09da919c64504ed48c62b485650d9548be2c48624a45b16d4365522b903e1bf2911c6ff244548a611890ca9f6707347d9805f04ed354686a83a50a523542913c2d3240a06b2912c385028a2f3c13a81c50ad5479e8f386fca447099c18852218c9619442b5521fa3d209da90ec115021e005290dc0cf1496485c0318272979f1b645e75219806a00dc16c521784f209cc2d981daa0af022482b4eb18a36407475885e501693bf628c83851df948562e98678a42743848678162a4231a042ef869a9e130ee408c8f08a41f120427d4d95870a03cc6ca476f8ede48363af813ca4173e2434d52098e2e0622903c5250d620dbc25e847d02121f32828d20520a20b4a616c529074a3b3c40a8c2ca40b0b4c2c882d6a4071a9c25a509582e24252900c53908be116c0b99064a3ff10c431551e18856118431c91e09d7f0ec475f46e5853e2de2285c50b0bee1b92662c2d50b1a33128fec21f044e01740ee51fb81b603da8fcc5170c2a1bd28fbc01301ed047602f811ca3eb016403851f3a222112c8f8c0391ff147be0c183ab079147b62159094a3d71c4c8df9074a3d316d436351e78a8e20728f2c3ad0e2e0f228eec3ad23b9419627b808b086241928f1cc4b187207f462a51e188c218f42b5915323bf163c22551dd8e2e3e0a772c09d1dca00528ccc5ab23313ba677483bca37f191c8df51db8a1205428eccfe100123f32893d0cf005a449a8ebc48109694756284836b02a303ac0a851d380b2017413951d186b20afc12851cf8706094c16881629d6323bc75880b4a39b0e0c16891ab8496058a675cceb0791420e36a83830a362a4c80e82cb0576420c0b142b787060adc8d551cb81d612428e4c383034643428e3c383034645a28e2c7130791419e870802f20cd470e2d98654a38314dc38587090c8e2e6a8dfc64d226d46f61c186990c3a1bba8ddc00f03a940563538101202946e604e808ea36f080410281eb1bf13fc631790d49dbf0de476f4c139f522bce609856a94770e942948ff121a9289e5798a3b0406289a8dac6530cfa16d451f51b387e231da766c3a51d99464e02c9192a363315c0f68c94a35f0a7c1874baf80b62eba3a3c3790a1e1d1a8d6c12d185546ae1218364a353367c67951a79452080c51e508189be42028d0c67108bd46461c19190a33f016c08e519b8b9215aa8ccc5ad0e19465e7c08fe104a94656298845aa3270e0c87090cf00e2068c1698359049d40e62989038a32306942c182d4a31b16d403081d8a313016429380708e0f175c40585ad0e0d461e2d686c68a4f002c068410b8a4e0e941b7810b1fe10af615e8364a3031e3c3b0517d9022151c533517b82da023a8bcc383034603cc16951739c8636140978c92a253028c89451718b6241343635169805a093a8b1c05f1f013b3611582731df202dc3178ecd142145860d28784a2bf016c02c8176a2670034091512f80ba076a894c38302ae027460682d2a24f003c056512380ba3f7221cc05d0871447e01782d89d9b3b3486a4ebf822a3afa878d00d229d3c8e1158f22a1d30ed47704b4d8c262d32791c3b51e454346051824ea18b14c41d986c120f9428e75b90a2a18714a47bd50c18a16110437150bf80c6440a85ac00903a942ce0548519222142967e084aca1473f9c22f50a187260c841de509b8a760ee46a9509786b20b6a370c36d0dc1422e360870ca0fb19043864f238c8a3c8a83bc5172221417e0cb8252a0a71864129504b8dea44dc822c233182540e65f984aca05b19f451f85b504e936560ce82d29aa736546a98b9ea0471b9c16c4f838c823e0a6e1c6151b852ece0298bb2971f14dc320845a903f2e3c40f4a3786a20d6451b501594de3fc67668168985b29bc61681689fa714e432280cf21713cb686a8f2d14213f3e2218e18997b194c65e4fb786a20b4a7d1c6db045e0d927cbc62f016e3e4e29890b897ef02a45fb4f838a6e1c2a7afc68f1629367e0658d9e9e33065c10f4f15819a3d7a6abc14905423b82064c50f06f2355c0a840c38192030a784c6c106253c0e1c282a101e20b5c060869a9dfb03cc88f4ee5843e01741134d579de6355a76acfe100123f7a725c06303b1384e34d82d69bdb3c243004de381e203cc00a4dd18a0e12426e5c35904e937262f282509b7f0e0c1ac82bd049d368624284fa9b3f031400a4d95a0c63cac03085569aa71f44795806302ed348e16b82d523320d92681c3b30a6e1c2267bc35906960b52061c0c300293326151868c998b0b5416b803b035932f61db8f1e982710c42f74c0d854200525ffcee117f70a8c2b54bf78a32058a5cdc6bf17352fce278845a947f09d45f3827889f3139c27c8a3f08a12fae01b884497cf01840ed4be1832e08825ebcf811fc23b9a5e9c2a101e23d1c16d4bcf85460d925e3c5630abe1b2a5accb5905b52f0e1b2822f0ad52e9e1c18ba6977f018c795490992123dea5ddc01302452ede343856a975f) (ReplayFast.packedGroup 6 0x4bd498c81470a72116c765856b0546412c393837b07564192825c387226e1bd25fdd2f5028a0e140798163014600e492084210ce617345fd904b0e4e0f1c90c4bfba63214e49008ecb17f54bd626f92f4a64314844dc5019835a40628dbd1b7264207b41018c4aa64346dc62a81e918c14c7e28b844aa44f03dc91352eb85424baa835c56320d5183e307861507bd4bae1ae82a31b4143b61c28c0d1bc60b5a629c189019e21c2579caf318a607846214af383ee07ac6cd48458a32112a044c71d0ce60e140a28179078e0f040448f8125d502261c28845203203c46f18f15011248245795019a44e406416c4821878e43b416c47419076208453f884682cf148c3a0816696df119c46340b3a4a602ca0d5c55f03551dae291876b02cd222e4418b6f11154c7692980aca637140427f88c8899312fc26489f8a633002c00480d0a62f162c33a4bc387062f0a7e7cfcf1c6d334671e8c5f1bee07cc668531586720b62989c1970c554c463b18a7ea61f39dc74883ff19014c3655e82d4a617162c1eb5309870643b2983cf8905ad4c161a8834705b51ae61d986b925354c0e291876b02d12e8e5cd870c85870b0c5d151558dae0a7c8aa51e382da038a6cecd9d260a4c0c0f381ff23c54c166ce820703e2478a981cc3b03e6364a6cecd9d2606078c0fd91e2a60737e40f28c609b3b36bc6ce81ef1889217e233885ea60313244b352ff8b1e1a6a5acc383007200f45ac5237a46e210a97ec05f00c246ba2f7c5ef0e2e4bee29e818a911322241408874a5c714043705129813a3c0c120912890e34b8c4384f03870a05144a0cc0d06c921c644288711e06250290cd253243240642c485830ce94be62b3855f0d354bde30c90b2a5eb138c22d52eb979e304a973c83d10860a1441c52e59da2404a91bc83b050220f2904c385028a15a45d58bce99a337dc71f8cd11c6638f470d85a301fd3d1e1d091129e53404c4274f0384fe216a6a9c163002a138407145ef8a7a17bc904446589e211922f7c5ef25cd2166194832110b12f4e16b86811c2517be9728f4725d617bc3208b9f0e1e05b491b8bc71e06367a2f7c537077232f46a986410e2e0ce422f8197070a0ee43208b9f0e2e14dc5e98221233219cc2f788610d0e367c07886811e52038a5e9c3850c822e7c10d867517a6367a975cf4725ca0e1436b8145077219045cf870f053e1ae4975836501964bd49748e12a5eb4b9465e8717065a22cc44792f3850a2192974c0f11f913d1e9728641173e0e1407981a30146093c1ac82db1e8e094a972d2e925c94bae320853725d54b8e971888ea46f367c15092368bdf0e146cf80f10bdd4b9697792e4a5e30da41b6887ca5df223c84bc28110f517be38786410b9e19cc2b5869b0862425c2f752ed8ba63d72975c557210e4872709d2051c254ba606792e78c82117a972c71711652eee0078bbaa5c70a04142885290e309fc43852d9828e4b640bb476f820e1dbc50c527783b20c521bfc37f24ed4b8628d8f6c9df7160477d52df9b320c1296ec32f06620aaa293c0590a4e01ca96dc5910d4506c62c681b0a5b34b441b2411da5a6047296bc581043d43460cc90d09d630e3475852d1860e4b4296ac02d1f994b4e009801101a12ede5db84faa07f0aac1b24cc7998e40fc37652d181ba4b3e34482aa84cb099418c4bf787122fda966c0631e4d4b2e0f38c82985b0ebc61652b9a5724382964d0e1005e4ae2963c03b049d4b1608c8a4aa5870db437152c180723f7a95fc47f09f54af624080e306ba13ea95dc61917014ae600880faa56f157c2c691fca56b028c0b152b3805e108280ac3af03820e942948a63202a0c42958cefb0bca4a0234fc38b0d3d4a7e0cc929ea55f0e2c1b252ad8b1e1a82955c19b043d466e2e7919aa55301847f052a7849e1794952c58d0c454a861d985372542191c38652a38ca64a5a176c31f05d94a8629b856b1736193438640f5806a03d294fc0a7049d4a76345848105553bc61d4837d1de1430e1d290c2a5370a9c188529983820ebc766529783820ebc77c522b873248aa3c8c4830d190c7614e831c89771ac425d431d863a1e4294ac6d905520d92949c013001a02b2796cecf102a3cb2948c22b019e240a947c7631a514a361b98b6aa51734a47798ad6a5130c947748b1ca50f0eac19b83c8a50b06640538252a50700b405652818abe195240dc109103549fe1528312a4fb1854376527b8ba619ea845c3b3211549e61d39277865e0f2293ac5170c2a44428f9c5170c2a10ac8f952738e1e230a911c681225a1b1a906c65304e943960e0890304ee0d6491150df875e070419790e50ee2207453790d50d4e18bc86f50e5865e0e942948a1102d202dc080920d1205372e0b3810121ca298c37f8dcaa41b0d645315057a41a1d92134c26920ad49c60e083c521ca05b4481481b873e1ac440d836ea4df0734139526d84563bb4935c25124d300dc933c587035d499638b8f16985b3b3c40a8c2d06b23cb2778c22b1de220643b68f2ca4c716bc5f34d2986e214246944ef186f2143c3b18ed11de149861d492609e5b0e947965261845649825b7c39d16dd49868da86531df13bc63a58ef10dc5497e115921b876a486a92ec1ff1c8d21de01f8876a4b7160c34e525987520f2292bc00d002201c292ac1f903ee3182929c037006a)))) (q (q (ReplayFast.packedGroup 6 0x26e41e3867f013246dc33f886496cb07840fb8c50922f435437e883d07362102422c51b0de9206e2c7920a8eab191443844598eaa014c31c863d0c8a19c433785ef0a7a26e41e08bd703060dec22b92090ad62d9422c88450a322ffc5218aa514aa348222cc4fd1daa116422b80b70a7a02648db891709aa4c0440d4917828a109421084b707961fd42c7891705b20b5429080e502b60d742a084fb0fae11ec3e2848e97af26e41bd83c1028e2f5a5ffc42107a215aa5ebc05304d22f3c3aa867117ae089c0cf8b5097af026451fd1b710c926e62f780530c7218f4337853d03161c9c28d904a92971fd421047558a7a0f1c0c48173078e014c134866f0bde14f439389b903151b9627684f708b50a6e0a386e48113469c100820516f5014e14d853d00a6186485982c50305014e029853d0306111c4a583c707821c7427e829b070602242f787551f022f3c51f91c9018e2d3434d90ec947f14f44a5829b0706014c2f7808909fa0f1c3aa84d51006465c5eb8673098a22de302885f1d22320472d840b12cd1d5629e84d5100602dc02f8061098a1d546408e5b1c6635ec7038e7707e608048a04755947e119c45f40538536252c38e83c707820eec04480cf018a032c0bc816d0706195c5ff88b70cfe1d5402991b7260122de32b867320be1d5426280538a7a135447d8e95190235ec70381eb00a6097c45b4bffa43202b25f9cbff1cca0fcc741494b8a7a062406580c50a7214f414d85ef0e4e185c1c1818b02da146c37a894b1bc647440518d9f17e6038a603c3f118f12ffe1ff840b1ca52fee1c28de3181a354a5b7cc811af604bc7194b598be2001a51fc847147e232a3aacfe70eaa368a51fc3a5222526e61c386d5028a146c1b282bb0de926de5f984b4929b08ec11c8ce090bf217c42e494b870e062c0c4851b018a22ee6f18162915b3ca441d48898986181443248039e760f5c7b4858f05b1181630282010406322a302cc5f040a38f214dc29b0a7a111c302818b03060dec38e83c10a72200c0ac816d0196031406788ad0b92173c44481dd043a06746069200915b032c0678675044a06ac0ee829f2401222614f91af0626083478982d490070a6c302853d03160dec38e81830a7202240ac8889098614f426a88fb1c66320466f8201153d181604484c3053622b429e80890bde22ec77e842b0a32200c33a82250c2a18443028ec300c21c9c78d83c102f23f846cc922491770a6c45683850a7a22ec38e851b0312033c06280cb1bc6058c7ef819d1b2a089c10e829f0b92077245dc8ad070a14f4223829b0bde1c9c1e08179117619cc0d588a1044a089c0308d99033a067c31586db1a46250414f80c703b922ee29e829b070a2224456808909aa19d497688fb1cb6337c8ba8e92915b0a6c04488bb098622b245dc3851dfa10ac28c88030cea18543088ec32032055c78d48ad8a7a0a6c04484d50bde22b438e8c52915b0e1432b853d0e4e0f04444881b0ce606ac98588a1198a0d6414f8a3f17ce23ec6688e071d2a097c0f4894a9143162481a862a911348647ef481b91f638cc7498c8119be080411e88528c1f160c2c382d4853714f42f7860f06621c9c1c3832d0636022426a8447031606240b6851b0a72033c06280cb1bc6058c22d906509e210ac14d82bb181a12b401c84c9103634f472d848d1d2d206e410881b08ce2224456481b9176206c45048fb96de22fa307c3c70c1d22de2d190cc900719cc848844a8c1f14f462942f390060bca044c0890ba614f421084250c1e0cc411387f508564654267460f8112174c21086750bde14f4393860f17f6062a410c87f11260a0445b4187807e2d62044c821180e022421086750d6643ca044c1870e3a301c41085ef0ce6171c2e680890a7a0f1c1e08183070613f429c80cf018a032c0b6845b1d9630340ec801509e210ac2b591af01c60f7c7e8841f05a212dc66486a711b614844dc854107460e7c3eb89b714d623ea044c5cd0b8e19cc0c38c07104214f485983df083e12dc267919509e213dc2988ecb09fa051405b85ef078e0f040bc808925fa2ffc08e84b50d4e44a44498f4710a1245e4a68f47122d44a629089b91ac60e8c1cf8920830f301c1c1882125ea17bc29e87270c2e1bd434c912908420f7c21590b3030e116a894c53d0bde1c9c1c1861725ea1bd434b86990d9a171c8e89129239e4c8c041915701594c8e1c1825506a60d7c5e151cf87be10ac22d84ef17860d4c609512987064bd437a91cf028a1a5c34c853d264644a28e8c38323a144a60c480cb02e644a2991c2bb031205cc5e14c07904214f4991932508424c5c603532590424c8c29e85cd180f062c1bd871d078e4064603818301ee033c1509200a647208429e93230842109433a84cf0b16465421583dea64717342e38673070a208497a85ef0a7a4c8c38e83c707824064078815722220f7c20f84cf0a623b2c78a92090ad54c8e1c292f50a7a1c9c37a932302c63f7c215845b0a720622991c385028a0b04832c189019e4802410c5ef10420e0c0d19323084200e401e824f06b20b4c29e86750c2e4192991c82103460e0c29e85ef25ea19cc2e3825304a200d41ac822f05a6412c832c3c70e4d208629e85ef17f6419421083d5007a00fc0c5837b0e3a2082832c53d0bde19cc2e385cd20ca2fec0678182a0cb) (ReplayFast.packedGroup 6 0x2d2c02a83e48373082c93881df20f21e7c0dc8a9d158a06ec0de825b15423e540ef879f1ef206f416f81bb04b62b1427b86d909da139436b84f307ce1b3c2d887dd155d0f9e24983e70fba2a9a550c2df042a30643ee8aa09833077c83c879f1f861f745594a9d8372082c83c8f9507ca2d2a0dcd2950002077c105821520f230643f38f0b0f3e2a7402b9325264e06e412f8bc10b6248a45c68b2f260210dc8ac8f99177a29b4125901e8373077c0dc82df0fb94c9e1b086d906ae1b5c12d8275037216c416f92290d9e2e342538bb50912121c5658f3317892a761059295043241e47ca836106ae2a7413a805b006201cc2d892290db21b5c20e9323894e1b1254ecb4b00a22a7499187daa52b082c10a90791f2a1e7c94a93251696014454e5325958a015c5535295a61a077c94a825b264a015c0dc82e317914c961ae835706222d2c0b681212647124c1f0529586ba0d5c94a530d96e2015c5a15301969e015c5d8529586221f7283cc7e5042a082c10c81df18322dec5ab8bb920f2086410581df042a1f9460c8b571772034c10c8c011772082c5ab81df0db21b5c12f8bf9206e0b7c77752298db61b642c9856aa44b19247f98c089833486460c92712452096c94a9224a5db15cc31b8b4ea52b034c5c690590cd62ec2914d27124522dc45b685730c6e2dd2938c59d0b3e2d2a914c6db0dae192491485b10caa195c82c8b9d15de2eb2914d22524522ea45e485730c6e2f7a914c2e3239e15cc81b8b8ca44b2d2c9048b4698331b6c36c85930ad6165c2d88c190b8a19ac5a74c19983248942e2866b17be42f45d852258b8a19ac5ba4c19a44a015c60c8b77170e40ac2be8b8498333fcc60c8bd117de19ac4064c19a0563064406866b17b948965da8ff320562f1290ccf591aaa2f6a905cbb917320fcc51e49cf8ae615c45d24479887a15dc4e784788fc316a40f08b0d0fc203ba847c381211d01d602e820f00e93eae0f680571f55330611d8192809f013c0f6825d1f55232611d8cc08fff11ac2fb87fe918b232446a85ff118923262fd85f9119148262b983f11ff948062d585b30441473e2cf85c08f4b01543d251ab87da10f42bb83e500020f3a7d5c59f1f55415e075905723b5469e318855c97470ebc5d14b3d81d63b7c3a8cf0709710a5e0f182968e9f198c3c34561804608e459e874f0ea215543bc85608e9f2c3459e874f0f0146368c68c93027230aa8c6c13b026a351a8bfc133186d45d616f879f1bad43d600c90f4a2c304dc69a5147809243d60f5806a9f7f16a47df44b9897228aa7d3c05d21e9207e40f8fa689d313a42a94467917a119c46249b986f626e41e4446d88da22e2895c2931d4a0ac471d4ceb86fa33aa894c353079144161c086eea1e704141ce9302a11f1c7c37850658a2a058a51bcedf211e05a250ccb1d211e2862151c2a3244228da822c3810e3a370a304c64d0a6e116a216c609085940d63898748901f2b5c349880ea03301848bf4c53a31a314a603c3a326410ade0a282b709ca301a7efc32f24e13c7e1da8f1e919b014446647f383da1fca0bac02702e93d1e1b891469e53031c914479185521e4276ac64b20893a7e1af80070be20d3412a4e95803a0a4a250c057094126fe1d289be9c7b14648954da98a6211726a9c5292209348e1f68da88fff14043ff4cd1870a378c60682da94eb052494a49338b06458248bc39514e91d562908cd10a8111662d689b685731484291851f1265014e3aa853d0312348c22c86450ce20ae43aa80530bde14f438e8917221e133a48bc3c7070a12dc29e8917053e354a704c4ed08b9354e26a84210fea4c3416949178c5e4c6c48b4d238eaa454248bca6b109a15043ea8ecf102a245c7bd88a894d71484291885091f73bcc80948b7872e2862445c7630e9602441c1825506b229aa444c88b10791e1627684f708c1132629884ac8573222415c875500a614f46a984590cde191431e88fb03060f1c33f83c1216628fc0ec81d700c60a7c18990a51fd213243c2902f116d222602991a088cb13a423247f7801e002405544bb882222fa15cc4590c7a1914338866f11121d5402985ef0a7a060c0c483c10e3a23ec25d84c5057112ee1c2842b0a3244ac2259111205e348215cc6050a7a060c1c2844710060ae43fb8157248e2f3c709829f1e4e0774852822509750ae679c82b891f7348c22c42b9a22223ec15c4e0783fe07947044d538eaa3d5269ec53d09a91d5622c86711112014c322863d0eaa19fc08a8a3e9113116433786390c7a014c2f7853d078e2222691c6710849061e0c383d8982715ac1178c12980f0e0c16391aa97e72fcc60344bb8d9225dc4b3898112b212ec4b74c0798de301c645475580a61d54337845e99c30e1c37a4cd19d3e1f52629ccfb1ab242ea4dcc351068e0b5208aceb703b20ec408a8cf28eab26e429c80530bde14f43aa84590ce2191431e8639044a089c0ce8889075633cc03181dd243a2ffe219845c8573337c15c8e9291131c9c79c904a8eab26e429c814700a614f422c86710c8a18e43aa837b075633cc44484d5099e11742108117022210cc11a8015179e0f545a84889884a22225ebc04910191d563aa845893730f1c97d83850a7a17bc0bc87270a361bd422c863d0c7244da22cc05308bd02be009800d015d014e029867108b2)) (q (ReplayFast.packedGroup 6 0x18de31b85550b46040c0ef86db0daa2f145c6866b1fe6007c07f87e714da3c2c7c5843715662ef22aac10301a608345dc80d30412040c2d18597245215545c686db0db2166c3d2858d0ad51e965bf804d1812121c0978be90f022c0a31bc10301a608345dc45558cd22e342aa801f087a450c1e745a3820606e4518425d81060052081c1b90206168c5168a3501a608340dc8103147a15cc12e859d03be19ac31b80ff0fce1f945098f0b1f2a46ac3d2858d14811e962ce86db0daa31048d5800114822cbc1258a168b47034c36d84f70db213b42c98fb908b50976069820d0372040c51e83eb04b9040e069820d0372168c08180d3041a168c36d86d90f4a164c7dc8bf9143a1ec43c98bd50fea10dc58c4a1d8f4a48a42cb90a68f4b034c10685a300962e6400f8a1d01a608343d24a1d80961d0c7ca8a1d2152300250ec04b2112049a50bc4370c55168e06981df0db61b641ff85a30b263ee45c192188b470ffc2ce804b01a608240ef85a316da15cc1788a1720b218dc32b8dd51711285e00f918a8b47012c0ef8b390b451e0625381268b47168c5d28135025e2b1c7998af48e631b6436b85b5061a1b3a2d1c1df07fe16740258a5e824f1b6436b85b50d89034e0ef85a3024e1cc45a38b4b25da049c2d181b9144a1cc45a3840b01a6077c10b8b630fd6408400f848d157e00ec16380fb01ae2bb4023806a8e63049c5a581b9024e289406985a303be2d3c10b8b630ae20ffc0259229007e2d1431b8b5f0fca1fac2d88f9520422d9c560806b15da006c3988abe824f168c0dc812701a6077c2cf8add0fca1e7c5628a1717de3e545838a4d204e2874518805721d61e025f7cdd714612c1e58382df0602402450e4b078db21b5c7778a3119ea291256ec1270372034c2d1859f03be1fe42de8571042e29223fcc66b1469049e2d181270ff20ffc02490308ff3049c3cf87e50b46167c06981df042e1fe40dfcbb1082206fa559c24b0c55049e2d18127082226ce1ff8bb08ff315c45e2412781a6085c2d181270ff226cc09387e51a0a2e324d9c5a3024e1fe43f59021003e451a3fcc9cf03be473a10bc6d90daa341a093c0490b46167c069821703be3de40938bdb0cd61fe416482c718222b742b8801b0fc716fc3f191468ff301247bc8ac51562167c0de82df0dae2acc60a8bc1161e43d454084d3180a26cc3f28f951f7e0424583805f0ff12c3e3a18f95215e3efa559d2290d4e16da3fcc04909a6020c6028f451366035c3f58add20423d92093c5a3158a48a40ef859f009206f406986d90daa16c467f907321ea049c3fc8bef0afa2acc58784d325b62a12587c6d90daa4b6c6044ab38b261b6c36a82c9032e302454284490c551fe62d181df01a601243fc8cfe824f012487a82df15662f7c544866b00d6006c57082c709a601344d987e51f2a3efc2498109024e2c3a67fd2290b622b1436c86d5154e2f248138af919fe40843f5857d178a341e16492da99ff017c02490f500d629b400d808319fe2b2a5f7c66713652ae61e386cc8f030b7c84945a397de034c10b81b9147a2d5c02481df0db21b5c5ea8e090b462fe45dc903715720b7c00f801900363bbc5cc8a7915aa300404182e91a0e2c022d1c6d50dae168c12f8f790cc643343c083bb0f2611dc29e87271805382627b8e0897df034c10b81b90205034e0dc80d30449049e02f80d7024d2a8636c86d70d8a1b1c24982df17dd1e960dc81df00d6040e1f587a481a7034c08181b9069e13b41ab835d09e641e42e485ad0b960c445509017095630641e489f193c60c844f85017a02e1b5c4f189ff13f21ac460e50178daa1b5c391872502fa0482550d02f1541375660c8bd095432a8460c918717992fbe80b8fbe97070ffc02587f893d3006400d8a5693631b6436a869a81a72dc40698b6d245206e451481df13d22dec2e485ad0b562e1c4d887830f6a37545bb8c191711034e0dc8225037228a45b883f31686077c06985ab1705034e5a181df01a62e0e3dc8b8281a7077c06986711711034e36d86d70caa096c06949e9837216e411249e788860f3a4dac12f160124861ff840b17191e96817920a84bb0fc48178a2c82070d741ab830f0372077c27684f3044a2a7486985970b9216ac25a825d149a2e1c5b38b0f1792040c5f78c191839097640b835706ba0c3c49087a506c20d5c13a8b4b17820b8c12e47a586c20d5c13a86d70f4a2bb45af82e5093626d44f4863113cd1e967e182e30f061ed43d2825d160d24861b0835704ea0d741878b4315e22dc45c182e9093624828c3cbad07e62942869c1b9044a41e62c38f998db61b642b54c198daa1b5c2a88722955f2d0c5788b710f7e2e1a550caa114722ed41f98b9495432a8451683fd17192a861f7840914612a7636c86d7230d26c65a18b83261a3de212ec25f136906e612e81b907d640bc3d0492184be26c23d0c7a107ee100c5c647a197620fc45c843e787ce0fc41fd8b9487cf2ed42038b8c84bb06e412e83eb00623e3a12ec21904162d5c10a8b7b16020b841ab836103be00c40dc83eb17720d7418787a1221a09cc555825d09da05dc49087830f6a16a402b90d2837308640dc8bb90372086483c820b1a0a2d5a0dcd0791f2a1e7c10a81df03720f9c54e8dcf15f12a762cf8cfd1b9e2dc21f3c20b037241e47ca8aed24e2) (q (ReplayFast.packedGroup 6 0x167431b80d3040a080c0f68667146a2dd45a791210b662f7c7c28afb0b76410c5604051840a080c51a807b16e9000e36d86d90dca000c2c38a5e800705bc0698003087a10fc3c08bf515b629e2001c9590c6e034c00186910f022fd4704866913ee068421040038dca034c366800315b629e4397873d14a5000e32b86e502de00a431b80d30f022fd40018aab01322d5c0f581a11479000e2bb805108e6348c3de87bb00061fbc7858f9521ee46ac05e855b04fe18023c0c6e509ee13b422e873d8052034c04c873d040a0684512473d83da00a2397c4f709da2aa2366c72f02de195c4ac863701220d841a782550d9a46745fa472f82de195c37286370cde300c366c59d0ae6267a348c6db0daa4a920b7c6e502de2e642c386d90db6297a0b7cb91005218dc2ce816f15461aac3da87eb0c6e080c102866b16da28b403d89cf0b7505be2ce8b91005218dc0698203040a07b43358b6d145a2d1c018805900f605bc4e78ba90b761f947ca8ac115d9068602c8c9e8053256431b80d300522e440d08ac71a9e17cc5cc859d139e1a445348adb173a19942df87e51f2a1aac8148aa28d5701446204691812217cc069802903422b1c6a7803b0c6e1a4411b823d20662e72348cba517220d841a78b990b3a19ac7f987e90f160a641dd8bad0d22259437289430cde0952348c41d0aa21b320d0c02912b21b6c36a81a1173a163431186e50cde2eb20d0c0291722256431b80d30db61b6436a86d70be217cc5cc859d0ade19942df87e5034225a44b089650bfe250c33a869115ba3ee45d486ab168d1a4631b80d30daa16440d28ab31749068601485f30c6e107421086910abe16443978ba903422a845a341a181ca44843c081a102562bd2397c0290be62e642b7859d0c6e2e4433285bf0fca256406984f709da1b5436b86ab0dca2d1c356c09908b91a462f98029173215bc2ce8637172219942df87e512b2034c36d86d90daa1b5c3488ba90dca1aac7dc8b468d573e543cf8dd71f7e1ab4358872f130617d44b94691805217cc5cc856f17221b6c36c856b0b6a16c45a380e7174117ce2c386db0db215ac2d1c5ab0dc906b639e897a805325640698691005210f44b740298052161c3d340298d22168c0148637035a16442f986ab091a2f72355d1591dfe279a2f9c48d17f906b634885770b4600a44ac863701a61b6c36c86d50dae06b43f88bd5087a25c44b983cf12da17cc2b587a30cb6165c3cf8bf90e5e3ee42d88b5718021aac6eb47f1835a1a444ac80d30f4e10f4332896c8f4f168c36c86d514ad06b634885770b4600a431b86d90daa195c0d6859d0b7e1f9c2468f0b22b2239a0d6c6570d2215dc2d1802912b218dc06986d917aa10f44b083cf08421e9c01887f1035a08dc85b8b5117f11a462d186d90daa1a445ec858d14af1234473c69b17b91a462d1895913621a4407280d3069e1394048843f02c603ac4734691891a1a4250ecfb90dc9279e2ce866520b11a460698c0915b62a122d1ca5712b218dc2d189e7146a012c00f869114e228745ea918b241128760698a1d17b2110c4b74a1d8b0e1b6c36a8b070c451a460698d4f17ba15ec4ac863715b62f64348858712ce107c25b86db0db22f8c6ea873d8b8e15aa348c6d517aa10842ce866712d225842df86910bea1cf24f3c5a314ae00ec0698a1d12b2034c6a78bdd13ce121c5e849e79672034c6a7803b0c6e279c16e8bd493cf2dd45ec8bdd0af6167491287e71e1600945388071001e18d2012c02513cd2ce60698d4f17ba15ec36d86d50b1a188c5838bd516722f6c3378be2967318dc0698807169e017464f4b078ce62f8a2d1ca5712b21b6c36a8b07087a168c2c38b390c4619b43724b398b0e18dc36d86d90ad616bc2d58b5b16071ee46024a5f8b5615aa2d1c43f087a297c59c85a3160629e4509804b16924822581c0d315b62dfc520812f20e22c0a59cc0d30076108459c925701ed2ce621f80d3007601c40218157167229e252fc0d31a9e18dc36a8a17058e16346048ab314be1082583c959160d2cbe27b84ed159a01c252bc959159e295c583c0d312dd295e069843d087e2b6456d8a569603121c5fe4aeda29e2bd256ecf950db61b642b585b51b9e2d1a4d8c59113612b1636c86d70b6a0bfc3634ab392d21a4c4a74a5f8062287616392b892af2dec35384ed06ae0d742798b01096a0c4c24d82e512ad285e01d8f3c9367097c4a4463787d618dc4d98f3b142e28741fc83f31721287651a83ed1459285e31b83eb13663cec5188b8d080a2ec24d9c3eb205e256606984f709ca113456d844a9243248451883f114591e967d089b3146918de1f585a381a601e20dccbb517ca0fdc5e8419f833e06e45da83ed17a106e620083ef1761067e5c68b9107ea2e52081c2e312b1034e0cf810301a608340dc8a31177210445d845558b1a45920cfc19f02062ec20cfc5a301a6040c0cf820916e204bc57c81351e662b2a0d0cb6d170a1234561419f833e17c42aa85a30206034c104820d03be2dc45dc92250fce3c2c0978af9026a2b2c0d08b8d0397007c8ac41a189ee13943fa907108a1067e2d1810301a608241b084f7033e00fc91481c903962dc40978af9026a2b2c7bf80d71e4a41c47a6917b21d9067e2d180d3041218dc2c681a1033e2dfc5ce8c09091a04bc56c8fe31605) (ReplayFast.packedGroup 6 0x201630a901c8ff70e8450c45e38656178a3fcc3bf06c91fc67db83c88fdf0e2c30b86ee8fd30c941de47e381f6058a3e3c71d0c2e43623ddc6170c7d1ec61c681628f4f0cac6ed478b86f61e2a3c9c86116291e2e14f832b05ad1e061b690a08eeb29fc3b2cf0709ad1d3e1d187548e9b0e64990453f9ec614fa0d7c219035d1d2e289852f0e22154a39ec1f903c23832397c52b09591b361d48f9e8d6715e466046ad8a2614ac2a94695847603ba348c3b321c918de11c8ce68c03427424745f38ff61a522f1c37b23c916ee7b0813c8b47102c8d94593a2fa251214cc2991dbd15be14f83831edd156e47d8a7e89171f5c239c76314cd0bb614e82ec86ab154473142f98eca1f1c24742c987320ef2163c3790ec63b44860874a85333bcc4a242178d1e039406441f181221d1a0e5c2f9222906fe2af85650c4d06b68fb8634835303ac471416f809600743ba40fd8aea16fa074c3770bf2140437140d38b121b9c7fb4097887e03a201fc5e52502188a002c513211d000e27984ed0db21b6c069863700062a942c99229000a00fc5e8809716ea1fd42f98bd5040603f47dc85b517622f6c3598bdf095619840d440fd969e080c5d89301217a20145ef85b117b5025e01f800517a2034c00188770b260b2450b8bdd09162b3a028c0bb15e100fe0288005007e2f52028c003082a40ba01fc00513622f742b885b9007e001400192290b2e164c31b8bb11f3628d4044804b208d00fe0d0800517c500a61bc8edd1289001601f8004803307b41018b42800b000c2c980d301fa001450b801900a2000c91485970c6e2ee456585ab0b5e006c5e080291695014600c80d30006164c0028a1710ee0b2407e92290b2e2a9411b86370db61b645e28acb0ae2006c102866b00f606fc5a587e91f721e2c5e08295230a04a412d8aa715f20bf47f3401981fa28c2002c0fd146203f40b780d300062a9411b92290b2618dc36d86d900a216bc7dc8089177a2ee45b88bc10cd62b6c5368f59197e00643f387e90fd609843a6878b20422a9c14c806b025e0eec09d800515f22f345da80970aa205b40a6818480a303f40698003154a08dc914805117722dc45a585ab040201243a78bc080a303f40b780032452165c31b80d3177a2b6c5368b711696006433580510092203412f8bc90b622f0207ec6db00061b642c98a1d01f906862a88ab881fb000c91481ad01fa1fe43318a3d0b56291207ec1ad02de18dc069866b0cc6072c6028b5f03422b6c07e82c68397000c914863701a616ac5fa8b5715b603f453c41ad8c6e000c91481f106aa05bc2cb80d3035a16ac2d88bf516ae2b6c0f581cb1f8906b602580032452165c31b81ad16ae2d7c10b820107ca2d0c3d88d5d0f262afc58c8137086e2d4c20a8f3a835b05bc001859301a62a9431b86db0db207ac3dc8c0517f206b479d861912c90d562d18a3c83e318dc0f88355144a29140f687b886ab16e400192290b6e05bc06986370dae012c102821706aa01ac00c82c715b62c0a1aac74322ea2c3a163c7b91501085e0b780d316b62d7c56d825914c107c62dc816f000648a406986370b6207c40258205042e2d6c56d81cb1b75085e001804b245216c40b782c7009618dc10b9146858f16e400185930c6e034c00d81cb15b6013456c880d142e2dfa10bc63720e5072e00185930c6e034c00c89e9142e072a0f8c003245216c406988770c6e289452681ed00ae203451482c91492349c2be416f800648a42cb863709ee13b40b785f3007e28f4332856f1462116c2d98a2503da330a01fc00301a600fc59741cb94f229845448bd714c906860f58b5e82df05bc03280032452168c0d041a9892a25d20d0c425034105be0b7866501a608140d4886282df034c00181a924521b942d885b3034210540b786370dae2ee45ab8c010cd207ac4be89750d6240da0d4c003034210542f8911b02de133a0d0d02f000505be001902f01a6000c55287f509ee13942f88451014248a401f84ed09e605bc37285b1096a451402f865101a105be00187f5099610540698aa509ee13942f8845101520284914803f09da13cc0b781a10b6212d48a28182834313b41ab85b7094e05dc0c1416f800648a42c980d30db60d8436c84ed06ae13cc7dc85b504f212d40318f450226075203dc1f30b3e19ac3f1402984be0142001c16f00ca00a44ac80030c6e034c5c6807b177210840d08bbd15b629b421f820512c106860018b8d00f62ee4014816f00ca10844ac863701a613dc276843d0396258478581f30fce2d2c3568355178101ee0b7800300f62e320b7c00301a628c40188b2e817b13dc2768acc80f702f46ae821700f502f600180d306ae0d745b890790b5a16bc5e48b4b062207bc081407b978a1234565405183d6012467c402980062ec2012c5f70bf22682001c0d3005205bc00185f317aa01445ee81a100f60094538900303520b1c05e41a984062dd2012c02902de000c2f98bd500a22f740d0807b17b215cc31b80d309ee13b40128f0b0fce11cc0d482c716ea07c45a783550d5a2f6a239c0bd17b90686069858d04062dd450b80bd891a2b3a03dc23702de000c2f98bd50ae618dc5ec807b17b6178c32c80bd14e2110c6f68024817b000c2f98bd50052034c01b820503da28d45a7805d00e101ee0018bd9005205bc2f98bd50ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a742df8301095a1de40c787a88c93128403b8c03179a074c27684f30c9212ac25a87790d2a1ea680391868d2b442434a4779979a128403b8c0303a6086c34aca5107f22f8a324c695094225dc03b8c03179a074c10d8a5107fa192234ac07718062f3424985bf183a1254324c4d117e116fe36c86d70b5a1b12250c0771806074c2508b690422259a250cbcd00ee300c36d86d90942305c2d5856b00062cfc2c28581175a1a5460744cd84ea26ca250c7b917990b8e27684f3164a2b1425a429780563cdc349819480ef2f340018b3f0aea01dc5f883fb05c6307424a829720910b8e0e98ac516d22f341718c1700ee2fc41fd8003167e15d440342e3979a01dc5f886d909da1b5c27982e316d237645e6807717e20fec27684f3183a12ac5a942e387f6000c59f857503ce015c1718c1d1816410c83742e380062cfc0f383fb0b622a8203bcbcd161a074c03b8ac516d20a5c0018b3f0aea2f3455085b1182e039c5f14077979a01dc52883ff00062cfc14b857517063ff2131c6d90daa05d62c4869a80ef307414b81d300ee34945e68b6900b60a5c0018b3f04c605d45d690c9151e33bc3e7417580b6000c59f85752056306c2be84a10fce035c79b817515c9098e5e683f104c62eb203bcc1d179a13b42798b13096a126c03b8b69161a1efa03bcbcd03a6083c02e896300ee0fc40198bac852f000c0fc8b3e82eb000c59f80270db21b540ca8175055a3fd460d426380663e3a0e9c2631806074c14b8a511712000c59f8bcd0aea07ec00e83ff1ffa278c18f8cb284c7074c1318a9d1839098e5c48b4b03a60a5c00186db0db20d3c1ae87a905aa27444e382e316d216bc2b58bcd0b0a461a0e9cbcd04c60a5c5c48003167e1b6c1b086d9069e0d740e98c030b5e15ac2c185850b02183c60d9187181e0944158823b1311074e5c4829714a21de42ce8003167e15d414b8a5107fe074c5c481fb003a3ff409d81350fce1f945f88ae51e6e3e5406b819516c20ab4249811f099a05ec07c426385be2e240018b3f052e29440fd801d06ae1b5c1ae8b6906220c3c5e68dd70efe3cdc6f0813b18362fc432484a7032a1ad42ba8c0283a72e240018b3f052e29440fd801d06ae1b5c1ae826305be16fc0e98b69061e046c5e68dd70efe3cdc6f08c1b0d6a19249288c0283a7098c5c48003167e0a5c52881fb003a1b6c36c81c703a62f342b58ab518060ffc8b64ab59712000c59f829714a207ec1a7835d0b0616143078c1b230e0ac44a745bf86ae0d7418880630625098e5c4829714a2098c031877884c72f345b485a90b7e30745c48003167e0a5c52881fb003a1b6436b813b17e22d8c60d8de10ee61e7c5758cfd1626017c2538ab50d9e098c2d88c1696c71b5436b92108b7f2da40218b8900062cfc14b8a5103f600741718fc30efe3cdc6f08c1b179a16fc81b4779825e2c4a2dfd06d230d0a5e5c482970b7e2d2c3bc8003167e07d41a7835d0f520b545b1821312a52d8e36c83570dae0d74188830f0b5a4c8a3d4c6d90daa1ea25a5c003167e1b6436a82ad0562496c60d47798b7e000c59f8b8903ea1b6436a87790f53160c34d4779953a30745c48003069e0d7416a895304262da417189c68b7f2e242df864980062cfc36a82ad056218b460d45bf98060a5c5e6859d00062cfc2ba8b8903ea1b545a5902b175a00ac1f881950ef23cdc3d487e7079e16fc32484370cae06346074b4b98062f34001834f06ba0b544e88b0d87ee2f8a14bc29716d21b6427686d709e62c346ec84aa961b2fc45e68b0d16961cc460e8b53892a27e25a5cbf1171204cc5894b0d8db61b641fd83ef18062eb42d785850ad50a5e5f88003167e2e245868b13179a2d2c14b4b0d97122fc458687830f6a2f346e78b4b87ea2f8a586c003167e07d45e685a91bae2bac58682df04b61f7455a4b498abe1b125a2c35706ba1a9c1888f909687077c0018b3f03ee07845288fa716d12ce61928796829f03ac0a74b2f84aa09440418f20963308ac48183af06ca298c003805f0be22c3e576825082970ebc115829f1dc6355c0a58e9f24a6005497e926e960f0d641a582d29607254c192895e835303b40d44afb94b24ab437a4aed836e024a56ec00d20152b6656c8add19be10f466c4add8882110c72d4ad99d26339c21f8e66959f0c6c61647e986ce1fa2179c53b15710a7614e82f295570e9c5554acd8a422cca560c3a3234d25d61d68974957f0ea477c4ab98e2636aa559c37523b52aae1958da2955314c425a4aa7954e36c41008c46954f07d40fb8c6295130f1c1134207840e07f46244a719efa07d40fc81e11bf129860018b29163e121c59b4a5f8e761b8a52bc00304760a4a50ac04b1429260e1b0898294a70fdc2088c6a949b2d941494a258a0e11f4076880e943b07dc0f081f918a928661a783610006093a4fbcd9303d630ea4f4cca1087e34624f3ce631d020fcc64447a786f61e9a4e7cdeb03da36922aec39f0ab926c62b9802b03f232ea34acd050ee61a524cfc7130d3d260e001825092fb0e943aa49219242482a0a9c375047a054a4bdc00306c20d3c1284975870247124b9c1351a3925c61b68b6a8f2f22dc3cb917688db0dac82b446788ce11ac236496d87fe31b24b4c4bf020e4c0a4accf77077923ee2f78f8291cf4c443eb48e387764bea406c76323b5) (ReplayFast.packedGroup 6 0xd3c1ae804f017e087c02e80ff02ba0b4c8648ad500062cb41b084f7069e13b427284f314f2093c798823901d623b20aec04f000602fc676821e81ff013c00180bf043e01745968b7b055e439c56a40bf80f2013e0018b2d16f607d41a7835d044e02fc16a8bfd0562253c4908003165a013c49f823b047203fa05fc003165a28f400e822716f607d45dc80bf009605bc0ae8b990afe04d44578ad514f2063c600907112ad063e67d89b482df000c5968b7b03ea0d841ab8b57168a300455085b1099a2fe205fc0bf1241057600186d9069e1b541ae8fad0b1e0b4c34e40ff94f242645fa40fd80e600bc0b140bf8db21b5497f40bda5ca1e62026c04d017e12cc05e80bf809a063c03b8003017e03fc07e82931bce2cb45988a211646081402587ed002e156207ec15d0f4a07e407e87e70fca3cdc7ca8f57000200746208a3081fb07e40b78bd91762199c2ce80fc82df07e46aa415d97aa2fd451e8bb90af207dc1fc816e81ff013c36d86d50b16189433786e4817f013c00186db0daa02fc2c590990c4a195c33780ff05262cb45108b2314ba2cd4102825881ff08e453c8a13152a29b205fc00300f6025c05f8b3117ea2ef43358a94817f025c03a8039000608ec3348b2d164608140258558812f000c510823b148101ee52b8bd880eb000c03a82e3166101d611d823914f9013e0018361069e093c84c8982809b063c001804f165a2f545cc857f009a08dc03a8a3d080a07dc0b78bb880eb0d841a78003049e08dc596857f005619245ab81e103261dcc5dc83ed1a0901360c7804f17322f5403b8577031e013c03b804d0342000c59681f7147a077c0f08b571f4e2b545cc848917c901360c7804f1732000c596857f0056013403b86db0db21b540d08be500ea18ac21b8af70f561ce40ca82ad0d3a2c0203ac18f17ca1624580404f809a01dc00186db0daa013c1498b910afe07e403a8bdb0b32198403d87a102ba26c43f384370c56162418b8bdc80f7000c14981f9172200ac11b8f571e6e1f9c3d0815c80eb2e4400182930db61b5436b866f00ea28d42058097046e18a4958922f086e096c5ee8af70f463c2c3cf87e708aa01ea04bc40b0cde000c149802b0db61b5436b80bf1eae10dc3b98f37007e188c3cf87e704b6162422a8bdd00f715f434a407580fa000c1b084f7069e139436a8096809f013403b800306c213dc1a784e50daa013c03d80750cde01f404bc44d234501f605e90c880eb100c001807d166a07e414b802d00ea01cc5af80590fe62ac203ec07d04c60684530407d8b32100c33586db0daa07e404b89b101fa10dc3f38f3701de08dc315858900fa2a643c2407d8ae6083a03dc077009a013c20185730cd6000c36d836109ee0d3c27286d500f61134127862b0c521624337807d040a0a5c2cc815d01fe1f9c52e820f841e2a1214bc003166a025c540407d87ce291203dc077031e013402784030ae619ac00186d90daa01ec03e8a2103f20f9c522866f068627ec52482970f190f9e0018a2103f215cc36d86d50b3205744d887e7086e3cdc07782370c56162418b8a4880fb01dc026804f080619ac00184f709da1394279801f040a01f41f3866f166a460c88b43e7880622f203ec077080619ac45e866b152a081400f84030ae61b6c36a866f178216640ae89b10fce1fac21b8f37204203bc0ca806b046e03b4023862b0b1213dc27684610106083c56f8b0b006a01f2107c6d5062d01ee2018003044201ec58b81f910b901ee20185730cd6000c1b0835703da259433782751292097c59a8a45005601ea027c66b00062c7c2ba820f047229a41f38b47009e28b4208801d00f5013e5a38003163e15d401687a1009e443455143e780062c7c107823914d20f9c3248a2c87cf000c58f866b152a2e32107c003163e07e4335820f145a104400e8f571e6e1e32107c361069e000c107824f163e15d40fc866b07ce2e843248b4701ce2e32324c02d00e90f9e1b0834f0006093c016866f0c9201d41f34649805a13b436a86d7007e128688686a487cf2d1c0018b1f0aea096c5c687a11f55083e0018b1f03f219ac2508a2d07ce0d841ab8999128619bc1078ba1168e09d412f89848943000c58f8411003a26647ab866f1e6e2e843f3859901f901360c7807700060d841a78251009a2c7c5ce823b13362e641f3c1a107cd01360c7804d09ca13dc225800306c20d3c12886490942166c2cf87a10d2a10f44cb823b16762b1458b469597be2b145a7464980ee000c1b0834f04a2063c5968bd5047610f44cb8577880206845f244a189ca13dc22587a100061284149843d117112863338577005608ec8b5404d80061b545ec8b3117ea19ac015857f03f2100c250804d20b21f9c79b81950b2b0ab4316404d8b36167c0268ac516b512865fa80030db61b642ca8c090942165c2b544a180062cc42bf86d520b21f9c18bc29713f90c0611d899a85c708f452e418f80ee1b5436b86e50ce2063a0e9c5dd0ce21b920c7c3c70e4901de180807717e22d0c572818f09122eb203bc0771806074c1808003167e07845b482e309a1063e18081df00ee300c0018b3f062e063c2d781e116d10c5e03b8c030602077c2c28b4315ca000c59f86db0db22fc42b585af16d207945288033062e04b45894301894201dc6018bcd03a613b427986490b5a)) (q (ReplayFast.packedGroup 6 0x183c2c48089044e12ca266c3a906f60d7400182d305aa1b6427686d5099a03c406b81830d3605dc307858900ea156413786748ab3087c5388946899b0dec1ae800305aa1b6436a84cd0d3515560618278899b0ea41bd835d00060b541b084f70c1e162403a84cd23a60054063808e899b000c0448227128d12ce03a8946816702cc92991f688c3006460c9067084d11560078009015910b6119842c88a7429422f810107cf18bc51d43578b063c4a18bc6531fb50c0625f854085e3067c38442e58026004487642e38d7a1adc2b542b38a3618840549110853b18845be42978a4213f439d8ad684c70e643f44259845609cc7768555049d0926115809d018e432a111c52f0e320eb4384420f870e1bc20fec52f0a261c240cf870a83a73ba48ed41bd8c9a191c2b54049803a07940248aad037906e6121824906c906ce2d686890ad506be7e0900483430fdc2378fa51881067e2d88f751e19064e27e8540831f14a40c740a587a60294226418f874a3b3c40a8a110dfa02dc3178b0881ff1b2c8aa86c4817f00e452c83df0b1e1bd205dc37b0fe1026e2cd85710b79025e01881ae80ef14042908a5e80a300d476d401980ee418400c404f82da12d2026c507101d009e01983d88033009c0288019009e16e402681df0112017487e40278032026c01384f309ee000c27684e5222e025c0c780bb0d4e12ac4fc40bb8032026c01384f309ee000c27684e5222e025c027818f0db61b6459d85b50ad615b482440978006124c24a849716761cc45744027809a013c00c8051031e000c36d86d9069e13b436b835d09e615d404b858f1f5a15ac16985970b6a170425587e71e6e02ec4a789d3139a06540e48027138a1ac457040bb809e15d40268019031e1b6436d8051012e163c2b58fad0b6a026c05d80bf092a412205fcb71055e2b2a05dc0bf170d025e0278575009a006404d8051031e06cc00186db0db20d3c27686d706ba13cc16a80ff0b1615ac2cb85b50b8212ac3f289f912ce27fc4e88f950a4a072404b80bb13c612541cf829c81ff000c1ae834f009a0b540c780ff16fe302415889d081ff000c1ae834f009a0b5402785750032026c028818f0326025c07f859d1ffa00f43f387e51e6e3e546e980bb033e299457880d72081067e158813b1616067c524419380060d741a7804d05aa063c11d89831311026e028818f009e013400184f709da13942798b2916ee15d40fe8bb51ffa1f9c79b8db915a23eb45f6809b1bc206440118a232132064a028c18f009e01340288b9500062ca45bb81fd0aea1b6436a8bb516823ff4156809b0fce3cdc07786a30b12064e11d8be880a3063c00c804f009a064c2ba805116da2e340fe859d1ffa1f9c3f28f371f2a36e405d813b158e2bd4516802f033f018c039405183422dc40fc859d0aea0bc47fe848914521f9c3f28ac3033e3e5402841a18aea1b6427686d709e607f424381a103720bc45e281d3005615d436c86d51e6e03bc0ca82ad0d46162411d8bbc83731b545188a490b2a2d020d0c1fd0aea1b6427686d709e606840dc81d38fce302c6ec8bc883731224565819f02662be20d0c05d03fa122424386d516820ab4873862d15bd067e06b802f08a5064e00184f709da13942798b1f222e000c58d820305e212245108ced1575063e027818f07f610345d8418f8b7206e200cc04f031e00640c98a3907f628c20c9c41307fe2ed200cc04d009e00642dc8003031e088c4b3418f809a000c02785b91e95026e5bb82b117d9025e5e282b116e101f603e8097131617dc4c640978bfe17e44ea407d93ae26442fd89da80f700f4848404f809e013403b80030db60d8427b86d9069e139436a807d0326496c0c78c190ce609448cd819f012e01ec07f907b0896026c1498b7505622f7204dc09b12ce10145b682b11749026e0018b1f1662101421e896080f7000c1b0834f04a2253c49f807b07f22ef411d8b22812f067c0018a291442025c04d8a48833f000c0cf8a2903ea28820cfc00303ee080458d418f8daa1b6403b804d0326496c001836109ee0d3c27286d7031e16142c08251033e173c392872302fe112c07c80b101fe01d44c7419f8daa1b640c9925b031e16142c085dd0cae067c27284f70896000c58d8a2116520a4c58f8b310402103c42f801f08f1067e0cf81d3034229245d2840517b9074e5bb8b6d081228a20d0c1f50562215a0cfc00306c20d3c128830117d22e742438c08831f000c36d86d9031d064e00186db0db20d3c1ae860f031f15ac2d7818f043a17720c7c5c903a505be36d86d502bb160431141558642430a07fc00301fe2c6c59b82b3157503fe7ce82b1056a2b0a03ec04f203601dc026807d20c20d3c1ab86d50dae0d7407f83110d4e16fc08c81550dca19c442487251c121614307817f016e067c0ae8d6313fd057649588e12516248a0aac07709ee13b436a86d70e4619c422d40ff953a016c27684f31f1e0034255812280fb01dc830804d06ae0d7403e8a9d20360c3a03ec04d06ae0d74189807d0b5e084c897407d86c20d3c001804d00fa093c704805900f201cc0ef802f006613cc27284ed09ee3cc4001835d069e0b4c1ab83130daa11340cf8155155e03fc17082e516cd05564e28901132627840aa89e481ff2bf455b848915e902fe0018b3b055e2b82027c04d0006) (q (ReplayFast.packedGroup 6 0xa8427991e2944f02a48294a23886646e2510c3310cfd03fe5e780fe86e70dcc3ff490986422422348c1c10d21284e0e0832f0d231a4405b8dca93ff065c7738157017523e67d488f893f7146c3e349f9871607f24fbc5170c4244424f2c37d22aa0cac5cd81a519ed278606e89e093c71c4c758470f8e1e3ac24f0c0630245276e30b8539028e129428b842b263e275e7c4858f16a20b124eac7191e2d274e0bf8722928b0a7c196901482a7143c3b0880902a62512473c8e7150d27461b590a089d712dc27549cd8c8e1d9a4e4c32b00a12716925921c936b11fc66449b38bce3c324d8c42b23291c3629b870c935b05b422f40a58a6a0514215910f09f602944cdc4811b3d266629a914502ed13ae2758d88927b1bf437d862f0d4e24f24cbc5ad131726442eb4989871a262c52a898909d9264e37f819e9323160c2c087f2931b41140c4498b807a3eb476187f2931329643f949858d8212d239cc51b0e711c36384870d0c821caa4c1c481022203c489f49798a6e0bc239cc5370e7102fe1c6851b017e13b401e8abd07be162c3f949778e223c5a4b3c71f0d3d259686490e709d925862158b8e92b700e476c49598a5a033c3524957803213ea286cf690e6a41921b8c50d06e1253e1db81fc9293142407582f923a9250e2649039214a11fc2408671083a2d441ea8d9e8f931f248ed493f88a602dc0a18d630ee21a9c40e8ff1127b435c8ca493386da45da495c5f71289248e1d981fc92430dec7de42e985d2012248ec157258e03ea39ec53720f907b639e81ec922b09041614901818605da47cc22b06920a941288a831dd918ae76788150c5523ce30b870f20390bb658e918105d901362628ad7009a204426d88ed8f2a064a18fc31f0642272220cc033083242420d6c03503591d9653384c50ec90bc61d683810a2e0bc20f7c499092a359a0f1c1e318be07946d641e383c607bc62148eb9c5204dc69648e998b607a462748e58a5a0562470cd671ae212546b541f98bca493a0cac1f91e82065246fc5890bce15aa0cac1f903290c2e18586f0918b145c93e48c383ee315a45ec1eb189107d60f481f5187122e62f788c2915f03ec27648758202480a2bec3b70af9217e0cd863e908b19e42f2867a901f068c6064807844a00c410f430986120c0c1b24743854a436a035c3f91f89007600e874300d51fce1c688448ddb160c2c086ec85eb0034004812281c70bf417a80e28ea31d447a347f19a6204a462f41b9800606e2052c51901491fb61b38b38829f14240a747e7828e43a22d1c4030b45045604c81148f9f19b477d47c3805e453a3dfc37d24b10b9600682e48d570fdc35540978b0e025a3ddc60d17251ee60018b3e8f63028c77247ab870a49223d4cbbb22651e961db91b4830f4c2c0c341158b6604523d1cb5118251e861ad92ea863b0d9c18e479f8b024ada3c6c14521051e162c089328587000c161437f874e0dfa3bcc3b323811d9e29982e30e111cee299873987020eb41784731854e1a32178c71305e22ae2362c4a50c4202a45fb8d4f04a51a8e11592ba8d3b25642a041fd8e2207f234ac6d5255d19261db83648c5729cc508462983c207e470845c193ee07840fb8c4a8b7f0e2c3dd45bd899612c22cdc2cb066916563768f0d070e1a822bec52f0e15079e62781e718f515e63188a3a81670cb405945778e2a230a2b9c52f21b9074e1b581d28adb284491a90d48ab3324c6c281291a8d064e262819289df03ec83244ed8a361ec2130c26104be342a0f6cd9b03da3772266cdb10472334a259c14d030111861cc846115ad0dc61b8928888c3204c39f87e888973e3c18a43438e523c320dbc3af045609e40a2838906ca0a94153825902c3027405180148297066410e40b383823d3a044c8c510ea21e42fb887c80a302cc74f80510752355c115837b06b6494c3db83c901120b5c169819702c206dc8e9814b144e48143298fe50c5e051427784f5028e0d0c4c08fe5028e245431784ef09ea28ec7788101096a118449e844b12b511864bc844b8d2e48821a1c8eb11be239451d810b020212d447442a3854630cc6b481351a350a8e1518c25025e34ba151c12b02523172101c27922ca09ca059c0b301120ea41bd83c904060a8c125902285470ea41bd8203016601447718ee104561d9c43091d10dea00dc252851b0685080e05983a900a23b8411582030ece069401b82a286873f3422a921684070224059824b05b216241d4822b06f62f3c34d40b380a23b8c1d48ee104560dec773824f034602cc60680c7242d05d6310872281670dec115824f0752328c2c68bcf24423f6c0308abe811308ac028837b075202246df8e9f06c902261d48051006a355c81e407580ea022410182011889022603a8daf040a30ea03ac1f524a901461bd835d0daa1b6400182d500a205d44c1405186f60d7400182d50db21b5434d86db06ba0dec00182d50daa0ea41e480510e4248bc2a8817d02fe0b4c072868f00320d8427b84ed09ca1b5c279858f0c1e109c225846100de02cc10f81c11efe01d490884af135a247479687c3011203244d5408991f23744479405186f60d7400182d305aa1b6c1b084f70db213941d4808902ae0144058827904e63ee41a191de81130dec36a86d707520f24391837b06ba000c16982d50db21b54266802f0d36) (ReplayFast.packedGroup 6 0x1fc06b84c5018614f451986c10312078e11b83b9197a0b0484d80f3005e00ec01e8335161a37dc6d68e1b1c52317c0f18a149467288c03f80d7018614f40c4900508fe0ee41608b9f0e1a03cc0de899115f1288e03f84c51446030a2f7c641173e1c1479285ef1505288e88c80d70a7a06241dc8cbd02320b0484d801701e600ec01e8335161a37dc70d8e2918be16a40f1916e8b4f0cd458684671c6501fe061853d0b4e146c556872b00fe129c5cb407f818614f42d384e11446401436083eb0a3613140a682370e5628cc7438b1720c63d4c0af87dd1306383c1dc82c119d2344c6e7801700fe2b9c3d74a238a7a169c28d8bf7098a030c26a8a23155b190497a4a238a7a1cac4dac4671d35169e1c48acb02c515fe28c80a908561cca174c5a70afe0ba24c2c5331309264e35b86bd14d2094a2dfcad51322416a19fc2e314d21fcc2c88252863f182c81287f285d7146c1c491bf0c9a1fcc534899313690b0651191a881a714f439588ef077214cc36b81450a3202a45fb80d315d610ac7b341a58236044c00a401d9f2a0072069c98301a5068e12a8253045a06940d1856b228a2aea069cefd15ca46a2061c8db098a14f40c488b309fa291c3ef873f0e9a1a9c29e80c3155a0b0489685bf05d6229450f811901a6032c19d927685d70e6418f83bd06ce226a160c8b309fa291c3ef873f0faa1e3c3a683990eaa14f4061898305d6229450f83b11b3e032c05182c085d718bc35383990a7a0c841de833f1e3e223c142863104be2b5c43288d305d6135455c810115e2440a56bc62f050a18c443288d30ba6185c33a4a278f0222a2393cad7107d030e0618a270a7a4c6c3938a1f03111c9e26288db0a4215043ef873f1166139646c87811149137e46c86931135030e26f838901861c9a26fcd3d09ca137c3934acb95be0622393c53d0e4e13f4262804d162e062408c8ae90961139626f83890187030c27244238abe16b41ef84228187028c05b853d09fa131456581890962260c0618b2889cb14f40c4853502da260c25684e102c603cc6cf44df816e14f425b84fd09be028c56584e5031213f429a8b011337266c25a4b01809a12dc574c6a70e9a22ca565c10115be1dac42644e58a7a137c0518b0089bf13f41c4853d09ca2ba40b1818909c2137c0b6804d159622d457a8896809b227c076804c852f236414b889a95d314f40c48ae914962c6a026c8dd009a227a58dc53d031214d457484e5144e13f425b838916361a9c25a84f108fe12043f18f4d005e00ec592924120b617343d14b2584a600fc8ca44e5944e13f425b83890a7a2c940b1818909c2137c0b68983096a1394594c6a716352c9607880f30a7a367c0c44b2386b22d5258fc29f06312c6e46d874d180e2212306c61f0c1a15aa570cae100292c5e19a8e43161b0c7c4524a27944e443a585c6bb0ad5289e513853d17ee2ba458580a90a3213545754a278a7a062428c8a2700060292513c53d144e2ba60b68188944f2c2c29e81890a6a2fdc0548519071205145138b0d01f6120457484b51e7e40ec4d84b0d815214641e98f1a96172fdc29e81891dfa03c46cf40e78aea039a3bdc621094a1dec12b4b018312260c6cf4733889a1ccc2284901853e1b0c5e144e58712058c27284ed028a09e44808ab71dc6068c58082529613350c6c0812b1c750af600182bc92db43e42d1896d1ca12c060c6931495fb045c8a28fc9011d0b060a284ed01e62ab47e482c10d292b7e04e8ade95e32bc46cf47e389c212043f14af99e9a00bc2114901876a240257bce431ae604c46344af581da0132575caeb15e312042644aeb9e9a3c6a574d1490f752b9608b816d228a2b867e4911c95bf028c8a24ab784562ada024c57f00912b560518ad1805e13b2562c0fb002a027427640d3955a4094896851b0daa14d41c4814502da2b1424084fb08ae12d42568f6d01a613545c587288d1b11fc3464acb899212d425b86a70e992b1e25b90a4958b2ab4812912d0a360e246cf8ac515721ca47b64ac5955a14d40b68d9f15721ca480e861d0d422aee23f84b49573185c051819904a52ade1c490d08b7f08ac1da8145155a16fc34a907f0222292a55ac46509912ac686580148b7f0e240a2822b075e29042df872915264074557c61d0d4116fe30b85bf0fe616443504a05854a1a524feca05079a27f2556ca930fe6185c3944aa3864a131434e453f89fe212c2358acd098a14fa550c8c708d6234a54ecfc906c92a6612782530b0230c2511cd9f022e45147e48a229187230c6d24a8f866247ba543cb071cd60b62542c1971dce094c3738cf69507004400480fa950304a469a40d9828a08ac48e80d90d2929f68f8915694f302c467249e193c209ca539c42b1f1247824ebc6150fe6051428b842b0a72275c8ab4a6d8d0e4212534c61d0c1615aa530c32d032e0a7c530829a94cb051c1968197053e4554530cb071d7e45e49744a5f860a1a249164a5d89f61a2c2424a578e2e190a52ac6d7085619f429b888709f5292628085431e0a404a303c6450cee181c33c4a4580f23672283c5072585290636c8f508c0f17c4003858106fa1efc1158fdb157e181c10885af17ce15ac36c81ca94730e7408280eb146d28d61d987151f0528b6190922a84f308ac1c483b5028e2d345e791c90c7609e42aa80f11aae)))) (q (q (ReplayFast.packedGroup 6 0xb62578d14f21e20a7c8bc4a858a66422a4c2c425083e260e2c2880a922734244c28b7e8e8705b498c837d0fba458c02f8921232e3f8474545df8ac6177a37cca1f216a2662183c19922d10c161be8306819301bc03f871d0e2e14d48d4894309020a943a184b7096a039407c84fd0d4e1aec3618b150f463ea434789830c5e032429091310df1032650780c912250b165748535235212041528743099212d47848fa3061e30641828723238603e41628b4315092ba60cc802d049e094c1ac8f09061e1c8c0e4861d1615288e02c8073033200b4129879f1446448c89e4a2396b63bdc89e48af973644f23f1d2d316e23f847c085671dce40fa226c47f0d8d05ae22383c106fa05ac226818305660c1e18387e30e451136226842302d511360b5844707820df426a844d2632060c18388ae889b046451187230c424a14578416b8fba24040c189b108560acc05485190fa2413c3918609089a08940b584b092032ca426a8b9c8fc74c643608b8325520c52183d2d32632017c8b18fe1232e2904580824f1dce06e4562830725421c8a211c447023205e429a83c10196108c8d484810e86132425a80f918321aec33f87851201108e08c853507820df40068199151208742e585d116162cbc5208a6922ca422c39140a58846306429892d3163602947f0806116be08742e585d104822ba41b292cf096902963f184ed096a1c8c3a286bd044a17440524423899212c43a28423044a2e1c10e4b298fba2ca2052c7231672065c57484b5259e0292594c1790a6a2e341e091a9019612045c584b5032e066c3a2904f01f2089486d8ecb036511662988b2900c2017c5af8b7308b2264a594cb711ffe16cc5b948af89aa2e740bc92d314461c8c5948a85115d2ca67f08b2900c21b0c4c94b9d8fba12c45cdc745044a16b44c94b998d821c8a5cbc02d00120664795825325ae2ce25cac11b16f92e4e004819916e22a242d7821c972346644c94b8f8016052c8064b8d801206645c54b0b86b208bc58583128e6311fc3984b8b951208742e581dc970f17440cb8ae88297052c4cc4a87832e2a1a050c0a701412e1618a8313041a34524a5c94b1511052e84d814a970714cc36084b515561f8a4c2c5311e72117c7e084b5130a1b0c5984b7f8a62117c7e0904f0969028605080a916752df650f818316f705840ab81130e852dc60ee8992886314c422f845d21ae10c45b847318d761cc25bac79f0bca188c3898654932708944c9821c96e7089410e858710912dc62d88fc694870854521825296db066c1104b6b89023f2457547538a3a02b47e5875296cf486c0c148f39e0223cc12841e9a4d60952061c0c3040207a25b2c5ab232913d627a8ae896c7463463491611c852a065408d7296c34b1492f4b5f80c201641124b5b8332087a5abc22b06fa3a2c7804b5594ea15aa5a9cc9f049d2d3e2af8d00953b0df41d58cf302220aac54e4b4d943e060a5a5c4f515d52d1e0b68182968b0f1c03f4b4386b208b498e4b4184563cfc12c911d033229d400a4b3f82923cd259dc1830782266259ccc9704a52cde0cb8cf71dcd2cd622a90c883ab3f9c75b81d5217642fa0f4c1e918a110d61178015086a023a0fccb0104aa07e43114b31a2921952596c1e918ad2ca67f0805f09612c961278b01142d2c6e969931901f52c5e8e990ce960309542c6824e95f34014575c4f3253a0d9227bc4f72329023e00a8161011d2ba623f929d15cf3e8c2b54ae582263f241844ae18b9e4aaa56fc413080e31b256bca831e492b5608882aa959702d447786b70379122e24581929577107401984248c8714cc3214ab987aa3c52556c393072a220a521c02d1fa11c0602987010c91163e1c18b72830f0f5c2c7818694670f2c2274a2f8a2e412a4d9c9b31ed9288e36084b0942b0e2c270847f0de22abc78649938b0e17524c1c5cf0ce923ce01b8fcc8cb334a441946498a62250c8a280c517fd17be0198fd48b7f3a7432c8ea08b4f20dc44f928b11b916461b6836b106915fe6cf81e287ab0524907433f8d421a0c25542eb8856116c52181bc80ff01fc97d41e395c2028400a41a7884a107c2c283de82bf08bc12a415b8dae08ac32440f38afe2fda061cc5d03d637d203fc53d031201fc06188f3077223ec069c8d915ea226a03fc53d00fe0622052cfa305c501fe06186d70a7a034c26a807f0a32029203fc0c30a7a01fc06980f30d7a1adc2ab80cb0a660e240a2815b02ae057c0b090db257a260c1ac8431034e0b8c53487f30b2209420adc0d30a7a030c03f80f30d7a1adc2ab80c50196056c5fd81a7063e0cfa0d3c0c30a7a01fc06980f30d822c3419a872b154238ea0adc0c30a7a01fc06980f30d82155c0658cbd1fba127c35b85330dae05140d3815b007613ec22b8993145d069e29e84d509da1cac05a81bd034e0f54020841b00de0ce4538886481e7155c06583b90a662e7c38684b50c8e193415980bf05d611fc240856b0b7e2b12069c07f0186155c06584c501a603cc264848102c1034e15980d281e7030c25886c10aae0e2426484e109022bc40b181e301e60fac2d342c184aa094c01d8fc880ff030c03f8a15094e0b0486285ee858314f40c480c3142a129c33e853d09aa01fc06b83b902320b0484d8b9f0e1a03cc017803b007a0cd42108991043a202a50aca2307d6) (ReplayFast.packedGroup 6 0xfc19783a70a7a00c40e481c70416058c21190c909ea2ce2211d0c904a618743914163814a00c401f807f02961c4c36081c700fe0df419783a702c60c4c1ac830700e5058e29e830300e6060c8bc80d2806314f4052807f007e0cbc0b1803108be108c361844a88631aec94d4423807e01fc197853d02c6066c0ee85310caa17ac22e41dd8a62422c35c81bc82c714c41be832f043e058c0ee86c31dee37bc21141dd878a0c545ca824e82c70e9c8cc81dc814b01fc01f853d014a10c40b144f5849e094c1ac8b0b0dce29a4186868c886307244a585d1041a10c421acd090a3910c6298837d0e26422c0de8a9908fe2d0a0b1c53d007e02940e4807f06fa058c2ec8def03ba1754211c5811fda1c8c84086f483bb0df419783a70e261b042ea8a990b022e545c24163803214f401f80a5038e072403f837d065e0e9c0a58a89033606645768ae516162d541b2856b054a10d40c140a580fe00fc197821d044a066c0cc81630149057e0ee86bb0ad629a40af41dda5360f1457e4163865e08942e5821d033614c479c845f1f82342459886ff0d724a82052c07f074e14f477b8311078a0c541528b9502362ac201fc14b00fe0df40b192d3007e01846cc91971fc22e2c0ee8aed1dce159c15583c1037100fe0a58163168a01fc29e80a500b23ebc7f08ee701a2022c1be91970a624b4c98c91950862193401f8ac5030502965a2821d032e108c0a58163016e2d1403f853d023a13f458d84c5054602941c883ad222629ac4308459907a14fc42340a5823a4c641be8447014a060a218c37d232e2dd47ff44238296058c5a2845882c713d40b1843908bd058e27a8423168a052c03f853d06fa0f0422381831c1201b479c84311226106c7928f2702c6087a374cf3b14ee09422d9c9910ba9108e27a814b08451476298845f1e723f0459844f580fe0f0427a85310b65058e807816289eb01fc1be83c1168a08740cb819b0a3a08942e584f50a62117c79c8d0916621b3638980d28a3b2d1403f8531078214742d9cd091e723f0422f914923862efc479451d96e6117a211d23d16fd052e03f837d0a7a051c1d5851d065e04640bc82c500fe147408c832f029614f421184c509aa119c5b7451d829601fc1d58535028e077c1be853d168a05e40b685b31f9a1b3402c807307d61d4c12a824f16023b9c57580030372082c28e86e909f6022c00a8b3f01722a843dc486191ae11ac46547b99a3634e469791411a55147631185690bce0aac28e83d48ea7016403983591f92120486d84b5099203e43a2841b1e311b3629e807f02962d1448045b38b6601bc51145b3971a22ba1f1c1990e46426c5cb821c829701fc29e814b0a6a05e450f83c70b662cec1d581770222051c1be83e30e261a544cc84331b1241340d68a87055516ce1be83070b650f8e1d5853502ee05e41e38a1f028e0df439186d706ca0f8c59d8999086636243268b7510c22bac3a943e3860e2e3a0a5c07f075614d40bb811702220f1c1be853d045e3f240a5871307c516ce5c68b9287c706642d9821d005a0f8c12945b3a386117a1f1cb5b0bca117a0a5c53502ee044408b8fc9045a287c3918b970295081610281eb1c210ade4bd8ba684132fdc0548b2483c74a7c0f180cf03062fdc0548f3f00062cfc78a41e386620df4115929f1dea0ea47ed86cd03c616cc1048a7516be15aa0b7c22b23a605ba0e5c37d04562d541d4836503962e6c55f8b01244105be1158b1716a500764bd816f14a2300c5e687b9040a012c00e83e2831b033406387bf075208ac5b682b7239206346684b9b8306028c0b08f03054a0cda5c1c22b0752033c36a851b17061a52573c6d5203a146c5ce49ff8cce3a823bbc331225227fa2ccc37d07560f2494386790cee40642c085c70b322e6c7d445998d761b0c573444d889a12c212fcea31b02339474e8e0b05261ddc2cc825f176526de2988c53136d2e861038c94973b0c2c53445e58bca16ac33686548e87162416d45cd874e02648ad85cd12f62d443a186bb17370a9c18c4b8b9f023f841274a4380b20df48cb8179148512366a18e63091a3a925c3cd431b0204a46444b6d92f60df45d383c88ecf0eb43b34b5f845e37224e6c3ad13992b2e565909b16d908561be821500de093c1a9899903052d0e35d8b4296ab0e9c5204b43972a12d25a0c22b1dea4a7c0e28b551e2923e60e688f915da0d92479c5330dfe12d212cc3a906fa3f6c3668259039a2df20dbc6cd039a06da3dbc22b06fa23ca0f1c6cd2156078a050c3a904560df47ed80a102ee045c5a0921682eb0ea40ba897b04561edc5d3837d06ca2bac5a147b782ea3c04053837d0456094476a83a902922bb43db8f150c8a19443668723145e42aa0bac61902e913de32284f7018e3f6a5a1c531170e033479384b50d123f5c5af8abe94f717c453d40d9878e01442238183049213dc06c872289ef14c41d4822b06fa19148ca8fdb157e13dc27880cd06ca23e47938b5f0d1212d206cc3a904560df436a86950a36036427680a316862e0e29883a904560df457584fb170e033422b8f1517062afa5c3c5311fb61b3432892cd216212d25c1ca7516bd23e615381cf11f12d7e79391e909692d0e1528f1502c207343664ae785ee2b9a57eca6904a926666798111133210cc57e4b298b5a12c216cd0e1193e)) (q (ReplayFast.packedGroup 6 0x2e0c78a931b11b629d44268ecd074a47a488984b715f1029602680311e2e01fc29e844706fa0ea41158fdb0ca203640a58b6d179e486c53480a481b301340188f1700fe0df411583a90a7a111c7ed865101b2060c57380a5a636029446d40d980fe0df4018804d07520f2478b831b02f2292c27e810111b6131405c85210b761502069c22b11f1013603f804d00621c5c29e8f2301b10296018807f1fb618bc05284b70193114c42640a592fa2132050c00714f63a7a026c07f006208ac29e804d00a20cac1989261243605d427e8aa101920292026c07f006214f402680a101b103264df884c81431314026853100fe00c429e8179019e4b1478f80a109fa236c3178aa109ae15743eb8895251e20aa026c6cd00fd00c6064821500fe14f4018814b0f4e131406984fd111e0294426804d03aa444c3aa80b704c1034e03f80c909fa00c43d38535098a085446d804d0eaa4c8431786a708be46543ee90e2809b0e7c08b4031842a01fc018853d01a6060c4fd84c509fa29ac02682a30a821f543eb8ed10c56091a069c53d0192085403f80310a6a05e426280d30c2e285408e84d502be0464256415f8a7a01fc01880c902f2131410a80d30c2e1fbc08e84d5142a14d491184aa823b0df41d583c902f2111c93d833702322d342cc85cd0cf5034e14b85a6819314f408e818300fe0f041e380d3019200c438e821506fa068c0af8af1231214c479c8fc1242612d402e91af2421068e29e811d030601fc1e083c7098a13f410a8a6b0a821f5440a80d30192057c578918905b201748d780a5045e05de317845e82bf034c0298030814b0294428411d80fe0eac29a814701a60324018871d06fa0f1c432811d0ce61e144bd815f25f20d5c8e8869b1f460d9423f822d096a068c929914482bf01fc01880c901a60f1c1d58535058a014a08ec07f078e0eac0188053232614d40bb815f02390b168af82d88547224457a8880848f1c9c42740c9819201fc018871d06fa14f41e3818301a6091c339905f02ae163a123c197030619fc10f805d1716091c97c91fd053e2df41698ee7045a378a123c1970cfe0a8c10f805d21da027459b40d3806201fc38e80d2845f1d5486a83a31079032603f80310e3a14f412384d50ba608bc29a83c702f2034c029806f019210e4891845f0fba266a064c07f075600c408c80c8845f08bc03f424780fe1c741e380d3032e014c123805d04261c0403982a3805e2c1c8e3424780fe1c740bc80d300a60f1c1178ae10ce617243d1847f20be163c0168f7f099108be1e3821f032e034a10ac07f23ba00c20fcc8d311b20dcc44d41dd83ba37f40f58c6883bb0804596419b83aa14c486382fd096905ae29e84d51369059e45190f3109500c601888d3050e223a0b1c03307bd057e50f91bb0df104761238a70806300c443241178746220a088c6310e9d029645484c521e500c6088853d00fe00c40a580a501a62854298837d24f21f7425a917124464bd437841118a7a01fc018837d022247bc0a580a50306034c1d685310e16191c38482e30d6e1af41be9279133e29a452186ef0b062b2a088c0a500fe0df4018927902f2047429e814b0a62034c50a831f0a362a4c25a912d1ed9029603f837d006214f40af91ef077e057c03f853d0062060c1be8447014a052c8f7816324f2034c36a845f0a6205dc088811706fa413454e92dd033201bc7d192010ca9058e887853106fa49e436b83ad0e121c2c32387670306174496c8acb045a4a0c10a415f8062057c03f80310a7a052c0698a93225a10d20afc53d00fe052c298837d075a1c2438586bd0c8e4b8406940a58062029434f807f0a7a034c0a5c37d0eee2a3a052c53d0986119c01884d51d3500fe425883d15822142018c07f06fa14f401880a5007e0e9c197816b00b2111c0a5919703061884182414b86fa0e9c197816b088e05e40b682c4807f00fc052803100fe14f41be815f00b2058c9698faf1fc2060c773814a82c7057c3ee806f0a6a26c46cf904f23ad057e1e3816a807f0294018807f0a7a00fc0af9319221a0cbc0b5415f86fa0e9c197816d02d601645748072829724745fb403f814a00fc03f853d078e1f74511403f80320294018807f06fa14f41e383c1172600fc030874516e2459c2d787e3144214d40b68b6b096900fe1e083c7007e08744c98723032e44b425240a5a21e00c201fc53317220892018c07f06fa14f40a5803f074e0cbc01880a502be07240308d99232e3f845c58aed160229048b28a69150a1c8a0afd2d32632057c02c8faf1fc22c04773818303ba2b14391415f88620874112819b032e172c0ee856b0e46057c18f91d8814b052c018807f06fa00fc19783a708ce006405280611b322e2c57683091242082c58d82a2814b00c403f837d007e0cbc1d3814b0a7a029402c8faf02c63f8458086c30d82057c39140a588ce052c01892d3263202dc03f803f065e14f410e82250336065c77b81dd062a29ac080805f168e13f4562804d02ce1162018c07f06fa00fc19783a70a7a0294018806f00da111c5be81f90392082c127825306b20d845728b0b062618745cc41f986fa0cbc1d3806d16fa01bc2188307033607e43618311078a0a9455841f98a6210c40af856b045e07e2183c21f04a62a642e58a6882c70f1418a83071f1d00c6052807f06fa) (q (ReplayFast.packedGroup 6 0xdb4971869d0d1e0c6c1948255162a0b9492582d5048221541308838878b13fc52387d71da21d3435383990a422364160c25b053e0e0c1dd836d25c61b8c34e868f0be20c6c12a8b1505aa25ec120829b25cd0a5627f8a470fae0e6429082c111b213fc52387d7073214841b6869d06520a52160c29f050a2364768836d25c61b8c34e868f0be20c6c58a888b104509561c1836d25c61b8c34e868f0be20c6c76282e504aa0b041a983c500c6368a14aced1046e13fc1b686e3052a17d42fe88010f11139e21d84ff007e233c25f8a470fbe1cfc131889a89bb0a7c1968d95243a298a246cb3f01f510ee459843b11b50d06247834109b910ee246843a89af110460f44c38d621f32246c03f119e13fc1c9846782f2213221dc43909fe148425f85410fae20cc3e28763097e13fc23e80eb029e1cb421d848e88b33f6c55f87b7039e29a2225c4cf01f202e46a34439807e233a1c9c3a512d10c861d0896883970e5c484407789fa01da0c6cf0501d101de1d281ca807f231c03b803f031a194c173c0cf08bd0b264958878831b01dc01f801d05ce0634235844b10c221e406792c50a420da422f88a30c5e28b20c6c2e7003a13fc21c82c910fe22a41b48393064206341de42c98a42150c3ef873f10f60da4164845386422292173c01d00ee00fc22582e708d621844588521019e4b140bc845f11460dcc317839f23cd112e03b879b007d0b9e173807702f222ca173c01d10f60b9c27f85210a861f5c3b18a7f106510e603b92c5007d108e1b687fe868b00ec11042cd866249620eac91b0bfe24da03bc84d03aa00fc29e8077031214cc52b8aa080ef075429e81890a4613fc2a187d51d9e3dec299801d007e295c166842311ce29241a28077206a20aa1a2c3b7114e0a343a48a1310cd0b363eb8ed1059a40d41e041d583aa21341a288da83ab29ac0ea40d38006034a21ad01313d90dde4ee9013131d0c9e581832720010b363ea8ecf1ef627aa0eac4ff098a15020bac53314ad05a62fd8910829717fc50641438ec62aca052c2691d962eaa03bc51b0e7500fe463817509fe00fc052846b084608dc03b88d5111a0f042ad8809102220c47678795028605e44254077884600fc27f817500ee22442ad901323ba209c768889303aa05e441e4077884608dc01f84ff02ea01dc8ee88dd0296156c4048811106e3b3c3ca814302f2214203bc423007e0e8c46c852106ee404c2ff880900ee205425b893c8287148c1d0814302d2150405b8101158d072e26281ca814b10d4166801d007e05d40528890886b0b3400e8986859b05d401f82cd003a108c052843185062352052ca490a4621340bc80a48847007443d43c191aa404c43c439b9382404c4c3422f89ae1f5c3b1822e859b0e6c0ba803f05990e6e262817523ba007401f8a6b10f61b4446c42cd82f20074052422f94fe1b4441a414b91ba404c43f40a590f623642ad8832809f17dc2fd891e807f131401f8531029613fc53585410faa2054027822f075618bc41e845f232a3ffc60384f100be480a027c14b11b500fe01f814b02ea05e400e80b1098a00740bc871d0a620e0427f82cd0a4215043eb8763014a0e8c60387550d4e18bc02742cd803a14f4166887f112620dc0758cb101f209fc5478868868b0eac3ea403f95420e6c27f83450a42150c3ea83ab029600fa1d5c8151d9e14c46a9924314de13c443a439b89fe0d1429085430fae1d8c00e817502f2029400e817502f213fc1a285210a861f5c3b18ac106e720c453f8878809f117c8ca84f1009d0d160a588930296007411440a5814a209a173c83710fe13143ba42cd906e025443f422990fe0a0c46b414b82ea1c4c0a591dd098a05aa0a5c14b02ea1cec28d9150829705d439d851b0e2640d484d91dd003a02c40a5846b1e72228c4188879111a1f741cd814114fe08a404a8375196a151c6658a8d05ce0d120a5c01d0e260b3439d851b09ce14cc6d58f3901960314134814b01f202e46a1414b875a1c4c1c086d523d6052c4a085810b164acc246420987120822047cfc9011d0d861c48a6086af0e0c53242a380aa0a8a166c9cd20e90af616682bc863f1c84303430987062c8a183c3831ee50c161d38920860712f451242fd86064b32171c01d119d0b6602c90ce858b08ac48140b3875e02ca151c5a90ef90a5e12587b084c30ed42aa425983c21582123c38d25c102360468234842b0e541cc889283c70c941b3869c83ab148c40c876d0fae29bc86a924314221504353862f020202dc27541cba2261d5405b817683470e1c89b86f082eb05d4447418d8f3a1e5426284d682eb22cc00e909682df15a42f48cb682bf09a414d414b870e1a64377411d8122053a08bd1a1157503664d485f7135d029653f886a80ff378c276404da472175a018c02d15a1007603f8031009a0df41d483c9045614f400e80d924f2029206cc53d00fe00c41be83a9009a0f2400e822b06fa03641048b6681b30ea4115837d03c502961048b610305007603f8031009a14f400e8643088e3c8c27b401d80fe00c4026853d014a111c1d4837d0456290412c83c924f205bc24992c5018e03340e5801907d60072052c07f0062013429e844706fa0ea41e480a5019e060c06c878d0319036603f8031009a14f40678183016e3c5c223837d07520f241158337156e) (ReplayFast.packedGroup 6 0x1a5c34c910101e20c2416582d106c214ec5e1877b213646645d78fc880a7145c1c38dc324ea47e40298a7306f300b47fc413f91c6425c01192f7027d0dde476879c860f03c4183425586ee2b7c12a4377880210342078c7086e7320c98783fb18ed0d5e1ab8373027204ec61443739a8a04d464743579c7e34cc09b8c64837f06fc87f43439322202a1a0c10714750c360088009244d0c061c3834285e71b9c66242ef86f21a4c6948ef30a150b962d585b285930cb43c942c18c2619ea10bc1971dce2cdc10b8b06852b1a5c89c428da2723c32143c51303450a160028a9b0b121c7c1c085130daa0ea411587bf01421a54185817f057629a49108abf08b20714155800d25262d5a13dc4ad096211fc7eb921e84f30e2c30e85830de9095672e8e910812320a122c22b075e2812117ce2519aa10fc71d422d96720d643a141f9858a2adc78a41c9899e36120dbc0af248e047a0dac4bf0a420e7c358819509b24c820cac36f0212130a011c023118d06162428013002202bc03f416b86960f22092c28911a903fe28f8300804703fc01183bb04aa00fc0b5812524e606148c78a4b0cfa033c13d830d0fa61ea4276418584aa05ac65e812524e6008c0afc88f027f0a24469412580460eec12a853d027e04943958f17231d049609f8023077609540b583b90a7a1c3427f803f119e12fc28f85410fbe1cfc3eb8ed11172049485083770fd20e541cd923314960c3421a815e827f008c12a816b09fe00fc07f88cf097e147c2a087df0e7e32f409f888e82d709e40114167865a46ba0afc9ab0f02265209fc4e5072a1fa4142886506ae226a07fc8e30045022607f8269046a2eec2ab404d80160024051807e804722cc026802304aa1b5c27f837b011210e428f84bf0a821f543eb87cb0ec61f1409f89e30e260bcc47786a7052a267408081090aae057c415413f82f2095421c84bf0a3e477427f85410fae3b443b1837308d608bc41282c910f9022612a804d004600fc29e8439097e022438984cf027e04841388d84827f1c4c3d3408989fe12fc28f85410fae3b44456825506f6477427f84bf0a3e15043eb8ed10faa3b3c4b4833d01120f041e286e3045a21f4195813f051a219a09fc3ad0d224962026c2e51166095401f88cf0e72147c8ee81f8804706140b388b304aa00fc011817909fe233c25f851f0a821f54767804d111201441989260809b0c84426402384aa454465e803f04aa47748a88147119e12fc1d68383055a14f484d804d0e260bcc8de8a8f11de16c48f581bd220a03fc0b584cf0e0e1a240dc824507d6383c7568ce91d6637942b8859f00460652026c03f04aa47748a884ff119e12fc28f85410fb21d7c3eb8ed10faa1e3c1c1853d036e04240268a8f11de07243538323036a0bba026c8cf036e042484d853b075a0e0c0268331032e0f8c7e8821f0f3e46643118b7524622e7a026c53b075a0724191813d027e039403283c7236e466402641c990ce218c4958822836f20ac453892b114506d60da888e82cf22cc0c28255036e10e40e482c102f212fc27f9265050e059a160c14504560df41d6871312ea0cdc3278ae6850f13fc28f84bf0a821f5c768822d107e4a34427422d897e147c27f896921e60cf43ff88a68393095465e9150836f00fc16088cf09fe05e41a0418584aa1b5c29e81b7053e07244e48ee30fce05140c241c9836e095436b84ff007e08b40e488cf110a0c84421836110b6108c14388b0839308b40db8255007e072427f84bf0a3e15043eb87d5120e1f143b1829483930a7c1c183b3120a26ec21189f3087627d48ae81471f46112c143895d162a44dc35f81c91e9d112e196828712b910ee235876488470ecc47d422d836e0e0c12a832b08724794211822d0d1e05e439c84ff097e147c2a087d71da20f144258de9109d08b61d986d707060a7c0a28365045a3e8c195917913ca43b455580631e9d108e12a81b70872108c38991bd0ef1108e195838304aa0a7c27f84bf0a3e15043eb91e51da2108c4138835106217dc14386df1ebe208a211c4ff097e147c2a087d70f8a1d8c14a87d4878b147c27f896906420cf444887ff111906de12a84ff007e0f1417288b30dae06dc46780b70a3e12fc2a087d51d9e2c8423342c184aa00fc16088ce878b0b9445984ff02f200fc4678341909a0c8444742e584aa13fc01f88cf0a3e12fc2a087d70ec60b044168b1d112d0b0625f853d05821c4c22542c189fe147c25f85410fae3b443b182c11052227449591dd11310b067a38832852b050423e91db029e03ac1a0427987763d5212ac8db09ce10ec27f8255087212fc3a686b1114a13fc25f874d0d4e21ec140828b111e02cc4324255887613fc01f8255119e12fc3a682618d62229212ac25509ce10ec01f88cf09fe0e4c36a8261028a3b8c426888f06c24bca130c4ff097e291c3eb876323aa20ca12ac521087613fc01f826104aa233c25f874d0d62229c21188a284ab10ec27384ff007e233c47188d9097e291c3eb8ed10e9a1a9c1c983990a420b0412a426189ce10ec1cc852109fe00fc46784bf0e9a291c35887d71da20984453836d25c61b8c34e868f0be20c6c3c9885884c3233c27f84bf0e9a1abc35483930cae0a541e28255109e09e44484255853e12fc52387d71da20e643aa862f0e9a1a9c1c983830a42))))) (q (q (q (ReplayFast.packedGroup 6 0x233c05b82671f2506d603f904501d224e20b8c53d01d2062203fc07f0045048e1ba9056821f31fc24d8c9a80ff0ab400e807f1e2e14f407481830a3201fc0c483c712ea0dec22382ad003a043c29b842b0cfa0a0c52a87a101b62f4a087c53d01d2060c77e851900fe1b5c156801d0a66194c1e090b88167194c4d8407f81d214f40c4807f0f4e14f439183c505ae01fc195829f01d2131426782ad003a0ea41bd8183088e3bf41828231021e070405981670202048c05b92fd04d243b437386b505ea24d427e876a82470ab400e81c10752059c059853d088e0c1411880e90306233c19582b9098a133c13b8fe921da1e2c02d80e516e6107c1e584fd032611f4300410f85e61eac83b407f878a131429e84cf01d2048403f8d85013f09c4467407f8a7a03a40c18efd078e111c39182d7055a00741d4807f013e03a429e83c50d9201fc0c18efd078e1c8c16b82ad003a0ea41bd8123018e03340878de321da3034119826905a61b9c89b81710b8616da0b8c53d03060e5471e41238a2e0ab400e82770ca2192c82591370c3648847e08cc880ff14f43918517078a03a409084c5099e0ab400e83a906f6060c1e38efd00fe05c415b812303a2262c3028425036a262412a407f818e033403f42b784ee09cc328864b06b20ada04fc1c3038a0bc404f810f21da08cc89b43c5855a00741bd80e90a7a443c0c185191dfa10ac06380cd0782378c60686d50db21b6c00182db245e477c34d42f187520dec6cc826f038a2f3c21682f0878314c42158ab8876718a44e7425584aa2fca0dac1b512c50e7e74d8d81092e3a021cdc3f91d0506d64aa81b512d508261158208840b3af4744849b1b0d050610291b0811305040444387833a447a1b0cd7b093639da15bc2f3209505c690b835904621eac5fd40e981d2008a091c05d193e485c8708b0681d303a41568fd30039043e77e8f0281d30ab400e80cf055a007415b80e902e2043c78b812282e32d7426e41238046043c1b08493098a14f426786c91d6a0ab400e82b701d2292c0b88bf11a26077c0b281470a3210ac27d80df0246018c7438e0f0b4a4042171c5cb0ba215aa15bc2e3055a007452580e9021e0d8424982ad003a14f426784c5004605e477e809f229e487464983391c86080443240e981d24bea101c147212903a6156801d019e008c156801d076a043c1bd83c9028e03a411582b70c3e2f3c10140e9870e0d8428f84c509fa15043eb87631da203a21c3c023055a0074525837b028e1b5408785170de20d84249817123d9043e087802285eb0bd432e86611d510bd675786671d5501fe03f8c0d0f55043e156801d0a7a043c91d8728821f0ab400e8a4b02da043a16bc6d70daa1c8a087c2ad003a292c08782ad003a0d8424982d706620dec14f8fdf0382240c13b82311fd2271216bc36109260ab400e810f066205e4028837b076a0bd45dd8f7f01560e1c91d82d71dd614f483b8722872b07142e58224821f0f1c156801d14960ab400e805106f60e5414f8179021e4934929924b1dd6113c7dd8aa50f590e56156801d06c2124c028837b076a05e417a924d070f0d644f043618872233c156801d019e443a074c0e9156621ea190ce9b192612ec7564309957647d2178ca2f0c3615aa171c2ad019e0072168c44d09590b361bd82cc845325cc61a401d803a223c026822885071b5c29b84628453213427e8320803b0074467403f8c2219ea00ec01d007e223c1d0853109fa131488980b70d490076114888f009a007401f888f009a477427e84c512761d3c31789b0803b007441d828312690b2e8228022858704e40998a3685571d547cb9112845301347aa41b186fa49e2026c04d111d054635889c682871a2c155404d809a226a0a0ca81026a04bc68f413f843e201c0d84089986e31a40958c2a80a72eac161404d8112014c02681790a76008c17888d905c62cf4419408980a6013404481790e2622e409f88d5050621f209fc8b9027e21ea044c053009a22e40bc837b0a7602d4477864702820cac044803f05e221ec218813f827e20ca0a0c053009a0dec1dc83c8827f0dd446982d123b502262d883b9028e0222026c0530596007445c853d0316008c29d83b90dae051c215804d0a322fdc38684fb01e2221a029c053027e22cc0bc8832823b18bc8ca40818a42064c3ea8815010103a6418883501d22092040cacd121d014e0118053045202042628141119e13142818a2b0fae1d8c08e837502a104762628a2b0fae1d8c43f811d13ed05064678a2b0fae1d8c53388dc810310ac29c84370a0605040a386d30a420e8c0a183090dba1b5428b84c509f61d54603854108f618cc31887d71b8a1d8c3e283610d5203ac0a78491091e02042bd85f308510d8617189a486130e8c2908503119e12fc3aa85410c621f5c3b18a67141508a600e8229003a140c1d18143098a1d543188878828714842818375098a150440687d680a7053402983090286233c1b08b3d0a0626bc25f84b90c321f5c3b187c508fa03ac0a7848f012228ca029c539028e276c0294361919e0e8c29c8503097e1d5431781588287233c2628a2b02861f5a184c8db028e14e40a6801d00a6148424588d88603148424542d19de603a209fc13f111d0b2e45c918e809b013428d83870daa051c31084a50d3e02a45fb86c50602) (ReplayFast.packedGroup 6 0xe8e196856e83e7107c2ee41e583e6380c0f28dc683e707fc0f98d9687430e541fb8c8a87370a4c70392cb18a10e561b98393081a0fd463d43938822103c1cd437f8bee164a1b9c373261e104c1fe8e7886ef21644af42a385461dca1bac2db053e0ce20f7c1ef1c5d0d9e289827886b30d644b685a314a50d8e3fa82db0b160d8a191c3290646277a1afce1f1c6e10fc669435992da0d6420283ed18f50d6663883f91ca90d367608ebb0cca3a8a1a0c399103d0cf638c8748841f144c1074317a43a49fc00a431180720f6a0ccc4cb03310c2e2888a7d15fd0c162889156845335246c3812b1c8d081e1038229027604e46104207985e35ac09b8d1680cb01944f383f9080a39620a5ce051aca126c70b40d981b2052c2fd82068297052c501430191e217e4486404f809e24642fc893083ab0754496416991ea05a448542cf82920b3c78a42ef820e042449342cf8012024e0498aed06be0d3400385f114b50b2e1ae800305a50b162c2858b0cf5014e5f0805304410aae1dc873c83431014155401d803a0682155c01d08f1099e00e88cc84cb00742384263803a11da11ec01d08dd08ee00e8a0883d7117c02c8964839f0b4431e9038833314a449f416780b6108203bc8331136231c46982ef11b100de01b92970332073c162838903d500de1628083006e05141c4816703c6217c03b4167a5460ebc01b8389045605145208ab7058a020c94b81c103be0b7c11d823d0e4a059c90e805f023e0a94910836510be162c5f18bcd175a2da41f6903682cf07041d78167006e08f411d88cf04c205ec4598263113e4a6441f42638fda2132130c01d11a108f64e9837e847700dc16280cd16f5080e4e98724806f0b1401b81eb86fa07a606781808333191494b4037858a020c115819903c6094401b80ac83c717c4309800700ed066694b82c5038208ac041845525263f349418b2f03322c9c2c08220839f08ac9538eec83271604593418b9ac207ac6174179899a08ec11e8cb882e30e247e48161049d054633981e8824b0494448411d8c8a033422f41118a5a13ea059c26111b501463588928809b1c6c402402380da088200ec05102e20074180811c803b13140b8811d003a04448a885030a4215043ea87cb009a033c05988cf0046140c29085410fae1d8c7c9862f0eaa0cf48ed40b380461484059804d113a124c52581010a72033c215814707521b5428b8381040613ec378847b01be12141e3849d110e1a2c0a883650622099c23241718166007447f411d82f202ce26284fd016614842a0801d0fae1d8c32c4111a5f60076011804d02223f4c2628171009a04441da811d00a2007444f8899073213f43aa862f019e0a3c78e886c8223044408e805102f3007444f411d82e202cc290811c82e322cc0bc80b30223148442684fd03260e4c3ea83ab119d034e1328a4081030e240a2808080ef08ac1d78a410c7601da040c2490c8a01de11583af14823be40e780d31f520942026c077031604442908081009a05c4413418b80ee05e4088852101020134442811d86ee098a088c3050103008c05983a30a4201dc026842b010204440bc82cb03c6233c0c58f470ec2205408e86fc83c701dc088817901020b2c026875103172bd441a4111a5f6020401180b30746148403b804d13ae13140c584fd03c50206059852100ee01340888179010205c67a387630fae064a088c0b30746148403b804d09fa13140b88111116105c61b38aa280ef01dc0b882cf15ea249203bc07702e2008c7aa9045127105c60b8802306160e9418b88cf074a13f426282aa862f13f44b4430b803a23741678af5113d05c6011817100ef00745358077109620f44288b3311da2072182c01d138501de03b80b281ff18c41a040b391b6007600e80b301fe01320c6c653076e40b20c5caf51169007600e853d0316008c0598305003a1c3c159923b231d02ce7aa801d8166007407fd23b004502ce00e924501660074185802281670c5c011801d01fe02cc46740ff91b2140407f818d10f50c5e8ee88d2861708ac1be83ad0dae14dc18b867d0ca6033455f87bb16821e945d192df0c3e2c3a00ec01d12f2008a00ec01d060b2bd446c42f58a622ad432882d085e70e2477642f1a3e629ca175c7f7219109a602d811e807f173c01f41958a4a0652093c12704d10b5e28491ca83f70e5c0fd41838702060a122c14904890b3e156801c828703840a1425f8766097a166c91d01f10ae652589b6856f138c4d9428b8a6e0baa134c35914bd08ce36c830a846325341494209841208f446442098c6e377a103c5f9140d07ee1d283a1137907466bf8e99092e39fa0e4c51b203a180c0d140d981b2268a0dac94511490626322919483071c7492c417582ea2e84634417582ea49746da417583f6081c6f540e9859e442a03fc28b10f50146074853d031201fc156801d004603a429e8051078e01441668209030501fe03f802282e314f44c6407f82e213140da850100fe0ab400e82310a4615043ea8175065630b42f188da82eb06d4118807f055a007407481d10a0243cc29e89ef0e2e05d446781210391074628085230a821f5440a8ecf07520e4c0e88f2c846303a442641b580fe06d41188523055a00740c9832b0bc641143ea8c2d141d072608381c8846313f4262904521e627b20e8ca110ada)) (q (ReplayFast.packedGroup 6 0x682131c5a10cc6098a1f8c0df233d0d861d7822b23a507460e88361093212546bb43ef82ae04b2079c0f303010fb68d0914a87d7324c64a834918fd0a5663e82e5190d083e14a820e84c7098c1d042f18b520bc21f2c1730e5d098e7d2826281eb055c07a42659f4a09920f7c8e103de38a424d8e4083df125c0f743e384aa00f409640e981d209521f0c4cb229508ce8c4845e811b3e24046823287af231c43d85ff11b10f3e8aa832d19ed039e26580e682ef20640bb86fc879b096c0dd87830f6a0e821e2c58510910f067678b21016e3d6a132c3eb04c9098e1f58262876b0fac1e743a187d60f921cac3eb0b8908f61f5823c8727102445f4387881622fa1c1c407117d0dde20288be86e7100c45f406980d222fa1adc40f117d0d6626088be869b0ffc45f434b87fa22fa1a4c3fb117d0c961fc88be86470fdc45f431787ea22fa17fc3f3117d0bde1f888be85d30fbc45f42e587da22fa165c40d117d00061fb8000857f0ec418b4187809a061a0d0c01f0341049e1ad8126832719b40c941a38572068a123c4a914d908be1a782ca841f083c1304207857233820fbcf99176d07ae20088be83ab131c45f41c981aa08b426583d6837f017c25a41859c4e198c716416584560df41d48364809f013c0ea412f850222ca096c12d025e081a032c8b3064a226a030c551152640740bd817f0a261bb42a484b70daa01941f584cb083605940df85cb00c2189c39b85690bce061427d406182fe233c80e838d0a26182c0d1824700c2253c11583b9075e0cd458680b31c9d0186289901d0c16091c0d1823703be05fc46780bf02f60e3446981c920ca134c15f82df1246179422f8fff0fb601840a5903705d23a020e4c513203a182c0d180bf152605ec0bf80e502ae2c6c22f86551ee227e42cd8b0d07221dbc1178846837f175c0df89cb225a473403b886482cb233c80e86170b8e174c0e48a97064e0cec6348db503ee0592032c551203a0b940f5806485cb19b41724065917e02fc2a8806485e3015c87d412d840e1fc40968131184507ce0f9825485d3198c64c8e731d8e37c46c682e91c290b9e2d7822c84ab095421388be858f11a445f412f825604cc0978c2683f707ec3b742c588823f3a15fc335057b048404442bb9092117a15cc51304c101162c58f9a800308f400e87bd0002011215bc2c507bd0a8e05988ce853718448a98f99257d0a1e191837681ab109406a88be84bf0d7c666843d199d08b62108359117d034e34280d283fb0f3445f41b3870a22ea07ad29301e9061e6e0861509f21c6c46285130a5a0bc20b9c4e109d1059641c88570fda216a088c9e91a3504363358eb8817b0e6405e40e9883a01e2073c71b0d5903561b9839507260e8463c405580aa25fa052c563169101de46181e111790156349895280a714442158110802f117c0b9826102f605f400b88e502ca124c22f816d076a014c6c08ea31d0201542d083e90f661d6403b83830162151467240779b0203e46a18b0901aa0cd416f810c80a7117c0b68017028e14d422d84f115521a9c1309039099612dc1da80b5019e05ec0be88e500a622fc45988d91066236c46383cd042a0b1c4a4881909b61bea029c34b06921a54020d2ef1165005e4d6801704c2239429a817d149633cc1da817b016a116c81c80a509e2132c55480411eba16b415b80530baa161c54c92d500ca1782029c0530ced019603289e718ea0fb463f40538cae16b411b84cb0be202142c08fa91f0e1aec3a2805313e222ac460882f042a00a2029cf5d00ca231c0ef83b3045e401c40b8c990f0e315a020c67925ea14d422d84f11552098481c84cb1496029476580cb02fa239402080532616234c1a685bf0cb6197c75c405380a63c347b68243010a16d42f0825f11a611a4463405380a601dc0cb80e72192439c11640e78442089c17f874480a701e41ac885c8083077c03c82b90281005e372814706ca098429a817d01ce154422f845b1d9602d406280cb019e05b42788aa90d12005c17b83390e8a0cd436389410b5a014c8e38679231d005e0a3836504c2039c22f816d0a6a116c2788aa90d12033c06580c50aa202d4265817b002e239408c829b1282200c3a286c7242216b4020807906b2022415e80e910b9046631680f90172137c6a640e788be05b481c4041870e3b4a00bc2e7028e0d9408c82a1179e0a6c13081fd02fa239429a8493008208dc22f845b1d960314065816d1b3e13c440783b52072005c554820f237a0a1c26591e903660aec0c3859701d20ecc1518e31057e38647108da701ce37ca15fc3f107c21ebc79b8f571b690a8e71a8d6d1c5638746fc8daf07da0a8c07740e983be2912020c29b04c207f402082610a26239429a845f08b63b2c0b684f1076a2aa478685df0c4d0106130817b11ca02c40a3836505422f3c14d81fd0a2614d438d855308be116c765820f1e1a132c0b68d9f09e21a6407482bb057e4c2c554804123d206cc7a543b388a622ca08cc2610a26051c1b28535076604641e0871b08b61bc4786823311bd0f06130817d231d046613085350a26051c1dc83c102324b445a5855109550f061da826087731bc47868233155d0ece13085130ace44b437883b3076b154481c43b382322b521d5c38925690da614788d2817b0da405e83bc845b0e0c129822d049d) (q (ReplayFast.packedGroup 6 0x2104421831d107d032606488da84a309840188389028a132c0398011150641940308551052e4072122c26102f60a741c4894f03f203a42958031048a4434397827b14290916018806d04c20ac456240e984c214ac03c90f109960b4459480bf01d107e61308201066a2c341c4894f02f6233c0f9c12101671b24024409d853a02741308145017e0184116409d84c200bc1008335161a0a741c4894f02f614540f1809d016609e455b821d03e6098429583891fc6419412587f324460cfa0f9c261056203ec09641e3919e048436481ee816709846e081f2813b02fc12a4049816609c46b8402f805e012412281f8809309840178245075e08ac14e8dc10712145402481e320ca0eac0b0914f00be09f41a1809c83c709840a2802f00920a746e087c303c601840f9c0bf03e5078e02487c3005e0a7411583af013b09841c48515028a0ee405f835e80930984100833b005e37041d78389045614540a28315132e012401883b90aa20f8a024c02f07121b540a283f904c200bc100833b048a08ac1d7838920ca05841b082610712419428a814507de15441dc402f871200bc5fb803704560ebc024926d032609d2024c2610a2a00bc5fb8037075601241b08070809300bc5fb822d006e21dc1308389045605ec8328bf7013a012412840a3855e231a024c037075e08ac56d81e304ea09cc1d08b270b1608b2017c14504560ebc1c48a41005e00dc94b8ef5244100be130814504560ebc1c48a4105be080411b830f014600ec017803d0802095c797862d06762d3c19390ff1b3a01546fd8db31c46319c722859f0091101e7978260861f080419d83af071205141fc8fe306ba0c3a202c2610aa20352201c22b1d163bb2200cef90c76184c776420182fe0982012c5dd004a17520fac5c1040207d2160c5cf05810fde215853105350fa680c845e879b39c4933867a87433ebc16c824e87272adc0e1801484cb09941d0408b8116020c788436782f6132c88780cb019e05b41fb82b1060a2bfc18580390afd0b1e289871b0aa50b0e23e84bd12910ac6240872e855f0b1c46941e186b607ac61e81e1189908ee11d80d8855b082456c89a0851b0d6c18b81eb18d50a2e2ee80251ded08ee1ad81eb18e5085e162828a829b1c6c10b4119823205341468260829b14a451c88a4823308ec46982610e4205343d38118851b05f4426423b86fe231a09ace31047631fc09a8d3b1ed20b14740423b9c620a3469d812b1af23e3c019823b1cb10a3603c802f21ce3da4886800f00ba396468786351c0a3374718828d1d123a0410c843f04b23732146c3731d0108ee0fe88c6846341a487342178a260a320c8c575032103f686480fc840f08d45d5908682d32a4498b8162827311045004133842e009442440f58dae14ec27d407d82f60982027c21304e900ae04185a900ae0f340684025804a00ac2008e3b0b0e00ac20080250b0644ac2c28e630b023a842e78261060a4534149804f01ea01f409c8d2119c9013e2e785830b02161c200802b004a09842c283050266013a09cc0f514f104ce8a689b919d63a84895807c809f0ecc032829f2321009601282610e32173c02788d310f60a3c459404f8b061604200802b004a098438c84030f0a137c0328e38804b0984012802b080216142c085d11c6e397c2a88e93026604e41c98d7d1a7e446464240258ba241842c38401052605a42c185d10b0a013c1308581060a081c0ea8e970562396c4fe802b11361e1401242078b02161413083050b0e1004149858313220d9c05882071cb603d466f420781621514671848719ad05a601584010b0a174470c8e3305d2389a07ac443047e2682027c02b080216142c085cf0ba2013c11d83051c3207f450040d9880e3982027c5cf047600ac20085870b0a16042c183e901ea276410387930e4a05f40bf8305009e02c40b48a0101b20e94294823115b20b0c4d340f58b9e160c2c085850b0e100411d82ad05260c1415882af140239846a0844301ea338a1f4c55104750a2e1458e6285ff0bfc1a583931cb10bfe63f82e918e9084617f8e86805700ac200821b0b0a1744034c0691cb631b41a58e5080d301a41c982ff1ced01a663b82e9190100ae2c384010526077c10d8585005617442c082110d661dcc7ca84d500d21342108c4051cbd01a62498211043610042c285d100d231dc628805707d101a624985d10802086c2c2821100d20fa42a88e8082bf057c4594407990e0e4c74b44059cf60bfc64244038e224532200c4010b9e234a200c5d1058e231c13085850b020c121f4c3e90b52314417f8dfe86eb0dd419d43ff98d238ec1928e30870f0e1c1ff837706e631821c3ce1918ba0e1c71a43ff98b212ec70e43fd98d238941bb8e3a86bf154412a4301991a0c9474242c5858a0b941928c74858b31fc1bb8e58852b0a5473e8c8705fe3982015c2931d2a00ac6364295852a395c1928c72852b0ddc14a425f86be0b1412f416982d223dc2fd830087f7320426b8c8c817b25bc4bf8981128e02f44af42178ce217720f8c1f1042d0a2e64482ff1d0104365ac84f8816b19a408640ab8a5e1b5c2888147085613ec05a88ef093e16c434386cb0a2205ec3bc80c5051613441e8888722ae003430680aa87f308ac1d78ee309190fde2159195099616f45778b0487eb162c0b143f38cd2) (ReplayFast.packedGroup 6 0x28c46782bb03a201640b680fd03010b1e04b82610bde101211fc097118e2b6411f8027080908fe5488f3b012e0fec1638cdf05263a4c11f825310f50b1e18083250882336a15ec6731ded0ad60fe81d51cb50a2e97a81c484c30a2c130402d80d200b403482b1a21a078a146c18d013a04cc0ac406980d20a3403482b118de0b9463c42b180d20c941bb8e52855f0a2441e42ad84a60ab2154cad9118d0a2e15482cb05150aa6154831703d63952154ce5d05d239e2145c26106920e0c72841e1949a0784579423b847600942788b648477054414584aa81b3036411d8c9106ee39a2130c2611cb6394c1918e6484c3098473b82f71d21098617283731d05022e0458260854b0d9c1304297858e09820a6c14d04c10a561828260850b3c3c130427d87ca0982073c0e704c109ee1e0826084f30f84130427787da0982055c0ab04c109d64b3826080c301841304187830e0982139cf1104c109b623a826084b7452c13041c9839209820b9c17304c1095e7da826080a7014c1304251861609820ccc19904c1093e19e8260849728d4130404d809a0982124c28504c1091618f8260845325dc130422586aa0982111c57704c108764ea8260841b256413042038a1a09820fcc8e504c1078e7ad826083b715cc13041cd844609820e2c75704c1063e0c7826083871d2c1304005800a09820ddd06504c1064650d8260831b2c14130418595fe09820bfca9b04c105f66e0826082f73f64130415b8de609820a8c52b04c1052e2658260828714b4130413b8e36098209bc71504c1049e297826081df1c8413040e98e3e0982071c71904c103760be82608193154c13040b58a9e0982054c54d04c102762a58260811f145413040638a220982024c0b513fe3a72021c5a104c900c624181bc805f09840bf832b017100861308515028a08ac1c48201004200bc0189213008641945fb83ab02c201241d782a506ca13cc071832704c22b0c514813716ee15445c4404983b6157c1ef82e680870984017820102f60e2411590ad049e00ec201403195060984010805d00c6080401781cd06660e240bd9065008600c2017c26100420e241158145038200bc2b9804923d21b6434480a8809309840178dc10042070c55b8389009218b43c8816109dd01260e28fa90c7e083442f863b0ce900c6856812c805f098401081c50386070455b8201071208ac0bd8145161a0cd40178049013a13c4279836504d6023c24080df09061b3c018409d84c2008411583890092051401781c102f6080455b81c3038a02748f486d901530d94135826d08bd02761308335161a0e2404e81211e4a14ac8328bf7095609842658f8f0e6a0094116409d84c200c429584b48093098401780210382080419a8b0d038a070c1c4822b02f60d441ae814305fa012459f8249072501261308ab7071205ec8328bf702c20aa436380310a5612bc26580e900e600941c340318092233a017c261004207041c4817b028a056c0a182fd0cfa049c329857d0aa21322010c261005e080419a80a9004205ec0188b6315ae0322018c09d005e080419a8021071208ac0188151147d00c6130802f04020cd4054802100620e240bd81450e4a14bc0ad80dd025a17b433e40dd8286048496884aa813b00bc100833501520084018822b044a02742e980ef16c6037410140ef84c200bc10083350042089404e85d3043a000c55b80a902f6145407780c90aa614ac09040ef80620e241158ed709190276130802f04020cd40108225161a02a40188389045605ec077813b16e609d476b8673013904ee6348e4306b638ea077c02f0042080419a821d17ee3cec018862d09be0a52064d17315ee04ec8bf40b38ab202cc8d68c36816704dc0988d1e81530984010802f04020e24115817b161a0cd40548bf70aa202cc1308551066a132c15e40a984c200bc1008335161a00c40bd80a90996233c316812109be09c46b740a984c200bc1008335161a00841c4822b0a2a025c06480a917021ccc22283fc819308ac059c6e907f902768568eec812f154413040438aa20222010c261013a0e2428a809700f24b242a880310c5a080426588cf24260164021841b082e00bc0bd90f1066608ac11b825b23a603241db802114e21b24077409784c20274018802f04020e24115817b156e025c265841b161a0cd44678121043e000c06480fb167e0edc05940c984c20cd4586838920ca092c2a8867b0c5a137c6b78e391c9219a41774097956e0274018802f04020e2488680731f1e09dc0648bf7012e0cd40c240ef840a052c2cf81bb0efe3cdc07781911a6e0ad473a418584c215445fb8229026a0c8c58440c980222adc07d4097812e064c31f409d84c200c40178201071208ac0bd851501922adc06e809d233e016c06b807320ca2fdc3ab80e9083a174c39240e994b21fd431f409d813a132404e822b005e03740648ab709023c5417a409d805e080411580dd066a027206ec3b7241902761308201005e05ec04e40c984c200bc0188201071208ac28a9213031a1d5c08e8724813b2c340f1403184c202740bd802f053a0e244a781f901d208ac36a814504020cd41288245233e03741b2839104c2467c06b833501d209440a285150a561b541f884fb0062016c039838920ca04040ef8b0d1b82032422b826111a6236c0c281990056)))) (q (q (ReplayFast.packedGroup 6 0x35e40218d8d0b56050c14a842b00a61604883856b03ee1a0c6c88d8f0b4a15ec595905d0769010e025806b086e010a012c06b0002106c0c64001804a0002059c059045900963358d868003009421b8d87000235e2012c0251b0a07ac1e5841c80d700946c281c5234a32d40478489035a347a015c02502860324548858500d605ea012c025005630dc25d83771b0e3d746ba402b804a35e407e83231522361a012cb13003635d4012841b1b0e35e43358001087e32d41338cf125aa016404182d9203e01f40b081df01a200ac0108d5704d63592012c01b045a009461b8d79009635d41f982631b1636348ad85d311a501ae01e80b2804b050c32b86690cc6362c6c68581032616ac87782b90716067c01285d70192364420d81df003630dc6ba8d79003e1694035401b8036105c20a8437186e35e402581648037105c61b815d1a3e006c6bc84151b0e16746c087f51abe07fc035415d9b0235e420a8d87007a057421b8d79009610540b2cd870b3a09946c0415d8fea0f7c6af858b152a19946c5407b80f602ca096c7c905ad04a67ae8d5b07ee444208ac15705d503de22b81f681af0b2c1304099919e03dc04c807906b204542688261043209dc02c90c901ae4bd433682ac822b03dc013809881ef02640a186a500b2443406fc0330601026604c80df00c6050c0ac842b0cda11446ad829481bf037c177806881bf3d7404c40d786b2071404e823e8133134406a407585e2375a033c0c72275003e0fa81df00ea003c1f480df0ce603bc04c845f25ea031c066926300ce01a40f48081258206cc193817910f5019e007809701bd003e0fa809900ea16bc0ef86710cda191455390a31c96076408a800f0022002407b818101ae01d414f838500ce0b4c1ef863505ce097a07bc3a707920df41c083d681bf07d404c807503be19dc47e858107d20a2c22f82fd24c6037c0f48245030647fa06fc581010201848ff40c381de0642033c29f2472183c1c280f680af030c131806700ae312a01ac1df03f200d414a915b01bd00d601a809703c6077c37581f9006a077c06a8671130500d60318129028e051425185f12222078c01a81808253077c0c6809903f204a4096915b01be0114817839b03ca0c141918a1d188904b60c681df025213440f180990856050c0319111052a00e416c80351ab640bc4ad82f71b3a0e6c19d830b00a60f5424f8d9f057642b4982412983c6063404c806303be04a4888829505b210540a04129831a07e404c81df22b6037c20b814081bf078c0318f1b05b208b2056c3c30ff102660ef8098814f037c07083128133078c04c81f8806b00d410092d501ba0d048ec80b10492020c05680390f6e050c883815d045900d606e8201006a07e4094805906f23f8432880a6825307e401a8449045a16ac3368069012e0b8c0124069883e01a201ac42b0286116c06e820104a20a5401c81651fc2017c02c897b006a04a41e3809720aa04b2094d055149e2c440948ae2806b03741008251052a00e40b28fe100b2014c19e80350d0e073482680ef05c619ea19ec039067a025c268849f1ab619ec1ee81cd1fd90cf606a83c502e500d602980dd0402094414a803902ca3f8402f805925a6018c01a848502a2052c1e3812c82cb0b3c4bd8f1502ca038402940a7875203741be80a71f02183453a8f1485c7050c19e8063032210ac20a826d220e116c2f8858122b60b8c33685ab000e1b647c481f709f600140e6868b0c4a05942f2433d81ba08040a180b123b20d0412487b70b02064c7658622806b00d419e9028834f4c640d3426f829609f20c4c1890fb904fe06e845720d604fc3e8826f24f24b4c0a1841d069e02a40a58da0809f086c06e816b0a4e0ea4322804e86830804058824523b10cfe3a4900d07b23e3c11640db81b647ec7dd8035080d0cf68fd805286670374090416b86a605aa195c47f09a1097e129825e850b23ac474425f82f2097a125cd83012e3642119c06f0689062e03680d4824f088c14281db04960cac85d91dd06720a1c32081270296027c090823303162192195c641026e4852093d1dd026e049c064808f0653088c0c042a9897a0aa20f3c7f5097a079a104cf530191014629280510681079e129820883cb07940f3431f80c644440fc866f03190c760778678862301a418880d48413082443d430f814a092c5e34285826e1c12107c20f05090c2e185832509762ee2185ca3d064628c20f3c1e7187d0c1619281e485f3011433d414f88fa03ac0a7850905f10b4615e8f9b05970b441654301a192101a06bca83011100ee06b803b00290b2e04b82ca81fb03f46bc42ff8586208a16fc2df11b505460a8814b01910bf60a1845a85ef0bdc884809705790b4604b82d105ca0dcc74442cb844a0b2c74e42f79ed608b217ad0450f8e02c2177c097042d0ba643282e7865222ca16fc8330232236215ec2e7057a0b7c1928c9485cf3a74740834d19110b7e19182bc85a3089472c83231cdd097e12f89a085970bdc74042c7882e009a15ece89097631fa15dc33b163e0ce211dc23b057631fc18b8c8885770d6c1a58e8084773a6c64983251d0d08462d5802483a30bfc7368211192503f66ba82e51b01027604b82c7013a19cc11d409d812e02749858068813b0b1c2c082bd0ce6027405a8097220e189c311838b01d2) (ReplayFast.packedGroup 6 0x33c0c0800f012e010c06680c70c8a0ce419d83af053e378c1c2809d00920b6c45086768087045c0c0402f807a010c0c18005001e0c6c07786450cee180c1c08581019e0b3c1d48201016e12dc054804b0bb615ac1078f6d02960cdc0698101005e233c09e875b0eba3b3c3b18b210e81012e0078143007a1914021818308b613c418d8201096e171c2d684d11552040443d81231065010e077803d0c8a19dc08880fc801f01e401e8645008604640c081430206012c0338297007a076c08e800f0672020405e807f1165003e08c804b215a019c01e8645219e003c081808108be498c1ab88650622015c142400f80962fac007886480cf046401e864506360c9c143829f075e3ecc03381811bc60e1404090508097046401e86451e52012c18d8327050e0a7c7d980a0809704640a182090ce600f408d82f30236023c08c8143041219cc0c2803d1e520a5c0ed80bd2342012c066808d001e027419d411b830204663cd803c822b0e240c04103807a19140fc40a18302027604781b280f300f43228078811b0b6454881b306760c9c12f407981aa117c184807880ab4c24316403d807a037402a4089928609f202ac2e9007a015403e88b3106608540e94071916611b44194055824e04dc15580790476006425384d0807b050c081803d00c610ac30c92f722ae116c02a867b01de060202ac63d0ce2427c20a818c807b015401e86410402023416f405590ca02740448097023201c402a8e4b0142003c2c385db029601da050d0191f82066c03bc115119d0156044809700e201dc081803d0c8202740c0838910e6022404b811900e2161c3d185db0296233c02a80a124d209045e781dd05f6045642680d9820e0002050c587071206ec50b81dc813b022404b8071013a0504432409d820606041c48089012e12dc01e8641023201c40ec822d00121fd484682030296233c432817506360dd407281fb1099022601e80710286082433880d480ab0ce414381f2807b01c401e8055034e117a02fc1432072117c7ff811b0fb9015601e845f00aa025c0a18fff00be052c08a40558232040c0388143040203bc18e867707d23ea422f8fff2632017c834805510ca03bc03b405581420df407783cd04862f3c1df8088808703bc145403d8232040c01e804301de19dc30985da8087010c01e83e90232040c0468071028608242ed909f013a161c2c1825303c203640c090ad00aa0e241ba92388087046401e909f00e20bba01ec03d05ee010a01ec31d020601c412a83d9007a4c648408134823301c42af863d02560464098413587560602098c0d503921342095c63d0abe01c422f924126320f7a08cc1430b5a116c22f8fff09e24c640df83db09a201a2088c63d01de19dc0fc81aa8207040c01a8864820721c410091dd011a21ec447827f1046219c08c886881fb050c8358581220e15aa046c07102fa023407e8871057205f409d820f198e061c100817f000a0e041e4800f05ea03e489c8681074e2a7c0d48caf03ae32940818ca681fb02340a18297030e04ec0be85670abe18f407e8201000a0e041e486a106a20c347ff40fd827604aa046c143052e061c09d817d01fa02342b3855f0aca081c088812b830219e408bc87300c1044615c813b0b2a17c436a800507020efc0038f8d0d41023609d817d0572050c107833b02fe00141c083bf0be2180c04640fd827605f415c81430c7218f40d1833b02fe00141c083bf0be2023689c8007011901c607e918900e201e40888085012e04564678001020e4b9a088d18900f203f422f863d04ae10cc2f581430d4a342420b8071010a049c92b8201224e2b2407788c7119e0b7c0be820f0702053411a80b916aa09c408840fda31201e403880850286233c352845f04ee3ec420e8865097a1fd40f64071a4ae01e402d826900e209e40a58116810b052c852407b8072097203ac06f00da0052039c3a5033101ae36c848300a500c6031803105050176042824c8097170c5528068809324545f54045800e0a6a021c097003100ae3fa83f504a5007e7408cdd087e396200cc01f0032000403c81df00560864109821b008a439c02c804b0092010a025d0e700b23a0473182931c1634443f08237047204546724049809239647008d0d0b520b84808810700e901261728dcd1c0a04d4687843704b2415466e4045803201e4015821b003e00045848043025634ec1728d36808738c41728e248057035c00fc0190056007c03c821b008a0be402488d2803f09f44678099073e007c051402b803200cc039805d00f200ac20c821e803f007c00c402b80323cec00fc0330561006600c85b9057900660158c95003232247ae82c4803300ac64a801f149e322400c82c50b0a0092015c01f00563a7410b907b170d00ae15e8217064a007c00c85851eba2f2c012c1f900a608441958b50803f007c000832102620faa00fc07b03a100066c080011aea007c0158025008600046ba801b02e6132406a8d791b0a007c0b188cf061e12546c84043800235d4012801b157603546c3801f038a096c1fa808f1f9a32d46c5866502710096012801f000200ac6ba401f800235d400f80430b0a35e418b83251b0a3e6c61b4043803e00966c383231af1007e0008d7500360632000c001079603f2000c06b00c610dc00083cb16222c4c0128c37003e)) (q (ReplayFast.packedGroup 6 0x2b74090820100ce003c85681b70746034c33c82b70c5a134c0b38ffb023e1e4400782c116a100260008017000e023c0a887db03c5001e419800701d6005c06985f105322362003c001002e003c0738007070249e41994007830e000400b80e70fb605f40588545000e3dfc00480eb01da23fc066863d08bd002600b8067001e077c32b8c9d195a32ac1ca87e51f2a1aac6544007800e061c0be80b1002e003c03780090016000403382270076067405c8065194d001e0a1831b00020a5c25b810100e10006022800100220034009801b002e034c2f8800700ce211433c80330152009c082863d002a007400f8023007e1e9c0c0403f8286005c09382bf1ab2029407b4023802e019c007879f262647f200fc01d001e0cb401f401d802e034c000804500ce19e431e8015020a004400680130be2001c4228027024e003c07c862d003e352c5a88fa90b1a08d400e84f301c2008c8fe80a7057e36da011c0ad03020e3c5bc8334803b005c06980670cf2000402280f90c7a0054316801f16a2009c0828127001e44d43cf801d0669007e0608790802b033489c80f909064492000c0270002005402d88cf00fa080406c9236802b000401f801b002e003c058801f00de01b4011832f0029008e00b801b000202c4007801f00da01bc0118015802a0602011c03f00360004058800f002e007c03a802300660b1c06985f1000e019c33c92790f4e0e0409f4023801e35640c0832f02d6432a00fc01b0002005c0338027045a0f2c46788c710f620cc04a81108003050c01f801701a617c400380670cf200cc0548027001e05f40d88001008a06046ac83b108ae010c00f8a1909f61214443868306260cb426f8ec8803f006c00b80d300ce296496a822c8003003c160803f002e019c422867901a61a9c0238389003e3ee40e38001054e058418d81bb06260d4c77382cc803f0e2400b8067001e0c54196801f0376134c0118160803f005c033800f046603ea000c047071201f401388cf001e00fc0d882c100b6006c00b8067108a19e40698033096e049c7dc81c7054e05840dd80e503f624bc000849b003e2af41b18f4c808f050c353802702fa233c007803f03620b0400b80d30be2001c03388450cf200cc05481811ab20ec422b804306320c4c7dc832d1f12000424d84df1d1900fe01388cf00020424452401d81ba009200dc14300c2015401388cf001e00fc21b801701a617c40038067108a19e401980a90cae1a940278077082e006c0008205008e126c00e4077802e019c007822d011601d2030c00f007e005c033867900d62d4202dc105002d015600b806701a6003c01f85f1000e211433c80330152013c7478143002e019c7448e81001e00fc21b80d30be2001c33c80330152077c32b842b16a208f47c487c11d1a1fac04d404f828616c421581f6803b0074753404580fa009c03b404382860d7452e40338286005c06480d3002e019c20e8abb1e85009e1378016804b0a8c02140178132009401380b300aa02a400b842b028609b42f88044802f015404b8025042e015404b8099004e02f4030800f0462086c10c8b35002e117c5a8866d006605fc05d862d0e62016c00c403381320094030818104be287c1d940178152025c04c8027016602f4030800f00b2024c0278181002e115c0194055804a009c030800f051a01a410c8b3503aa09dc02a807f009e07a414585e502350156339811a804b050c0138f5d2122028405980bd1f320154061810d004901560138f5d00c610640598873023a015203dc09705a1009e03d802701ad00ce0a18f99257e2d42013c143004e00cc250407b880a0af2030c143011a04ec026829700f64074030858905a1047603381288237113c1564119801e261208bc2b915f5044625e814e821f052c3244031829200c2030c14500c104160338f488207107413040fd8296107207ac14701e9036e031828281a749ec00740cf82961322035c14900d5033609d820e818f09d412440bd8b9e003a059c5c9001d028630c9285001d01fe32081370e0a050c8ee82230412049c03f84d108be3e0c1a3896104063b2c00786b72336076c0598ffe813f089415a408d813a023404f88db028601f4047813701920064268833f218a3d748068f8f042d027e04e808d12c2236a04ec07d10990236100800f0a5202344638505013a223c45988d908c20db448b828125861b8444d81cb10f617c434782c911490276294800f11662364230836d013902362948201001e023444786a31166236423092f1013b226c0e581b4811b080497b812f10f5020633f800e80ff4774194405b80b6037491f407b82762a4a03cc1671fdd019e2e9800e80af14943b18176802b46a400a8d9f06a6432a00dc10f003501560fc84d1031a04cc06a404b83f210ac0a1845d00c6035403485ab0b0a01ec2b5910708a101260ab80da8087027c09086c9119e12f4125403d84e20002017c8a5020a2132007c03d028619140ac803d0c8a117c01e802f048a3c8c06380cd0086060401e822b048a05f40078645011e020401083390f0a378c8e4809721da19dc8e680548087003c04b8f49007900be01e8645008600bc33c4043812e003a017c03d0c8a117c007803d019e00bc02182dd0cae025c02482e91c7631a41ff84150b8e389407e81a11c9901260178873007a) (q (ReplayFast.packedGroup 6 0x229444d85791dc6223a004c0011066001c1c583990daa0eec00188c706e2074c44d831b05d20ecc14f8b1902bd001e00088d30006231c00491d50ed2204c4b887630f320a3c4e88291000e21f2004c0090002234c00188c7106a25c4409873f0b220a4414790a10512208c47b882b006e209a004c0010006231c4698009001601f446c836d12e22024409873f109a245c0aa8933111e2b3c452400991b200241cb809c8013000436b81450776234c007828f052221ec004815e801f00044698003118e25c4409873f06da0eec1d983bc8017000400188c711a623744b888130e7e0a44147828910d221fc4498037144d002600180371dc600844114007824a229c01b88668007002400380030776002c008829507a20f4c00790b30302004c01881f88027050c2158d9f08b90046000800311a600340a1861f0022000c1dd80070012002c031818d0856078c0fc80690ca61c0c08c81bd00620f4c6cf88730302036c7c48bf7071211fc34580e51e9a233c0dc8b15079e12f418d884d155a1dba008c0030776001c004800b0386063421586d703c607e430480590ca61c0c04980db0022187c30680310d16017420383d31f92367c08a8364802300043e78feb0205003e007887a8017002c0088951005a101a008c00103f2084406a400b852a06146ad80d5030a0a5401c82b08013000400488d3001a000a004c0010022001c00183bb0016063400481808017004446d800b00260004469800300e60aba009c01100060eec07940118286002c0038063028e10ac152895708fe12040f180cb1b3e037c025400f8002234c14780028017000c467800b001e21440088013106e0acc85988dd0be209ec40485068027002c00183bb119e003c25940118002000c469828f10fd003e000800311a601f441b836b058604b41e5868f080e0a5404885f10e8e2374252800c8017000400188d300160036147887a80170004003818d00060eec392814300c6002c03e8147085600d446780030daa1294310838b13ee014c25e8f89052a012423d811707960bfc0ca83a31149002e426800307760604000800311a6063c1478809119e002c00682b3216617c40f180b71aa218c42838890801b000446980ff10d5002e00088cf0006234c147810b006a002c429886f0fda2514436400b8002001c0c680030776002614e8724800f0004215800709a200241068da903f208440058fed00f5002e04b80aa8013000400183bb000e03cc1b4887a800f052c46780070012213400188b70ee220740fc8ff111b500260038143029610ac00183bb012e21cc78b80db0012221c969845c8013052c04b8003077621cc06d8009119e340c01e40098242091c68140078296233c2158063012e001c07a80ab11de091c2ab400791b6000400183bb08fa00d425b88d3032a0a3c43d88650002057c94888a48007000c4598009049e233c06e884d02b6236410088330a1e0874003888f0ff6226a004c001006a219446d88d301ba213486f888f0c62354405b81e28007000c45988db01ba0804419815b11b2143c0e686a7114a2134017839d05da226c003c37b01c60eb401a886506620f22001c8b301ba00bc42683e703f100060008017024e236a000c013002a005c007800900da006c6f184330286003400e8007002a002c004801b0026055c0788011070a000446780ef10e6025c05a813b04e61e8416a800309f6121483582a8801b0074009800b0012005400d81570022000400388cf012e101c00682a8803b050c003801500fa002c004801b15a6004c00b800f00da378c0ab80f1070a00040778873016a04ec00f881b0039007e0008007119e025c21783f503cd00760a180090002001c46780ef10e6025c05a800f0f420b54001820b09f6221c0f783150765006e00980150016006c1c281bb002e003c03a8087028608bc00080ef10e602d427d80070f424c1c242401b870a06ec0088001027602bc150806b1c25004600b8067001e065c040806f00da0c1c0b8400b802a01f4009800b00220db400388cf001e0c6c196879700a1005600583990026004400b8067001e20cc00a862f003621ec33a85f100520c6c0f8401b802220cc00080ef0302002c1b68007119e0e642928013001e054c40a836f0df62294353832d0762368c8ed816d00ad005600888330016001c46783990a4a1bf423988188027004400388cf0606226a008c00102762362005c00101de22ca003c1430016001c0008097002e049c0e787dd0312191421580128017001c00580110106000404b801700ce005421280fd063e00ac00080ef002e049c91b807310410056003800b018a0042009c001012e005c033841d02d20352008c0110002025c00b80d102da0222005c0170016120408980ce8017003c0e0800700223c540008097002e019c007800b00de09547a282208023000404b801700ce062c00740079b7a001c03e8001012e005c033800f084a021407e805f035e095c8878abb086601d40d287fd1fad0036000813b1141001e0038009802e019c00080970849001e00080ef0302005c007806f021d000602d80070012005c047815100fa0004033817d009a02fc1c681b7002100260038009001a004c10080408027000403e8017011e054456e806707120adc008c079037500360048001000e01f400b808f02a2) (ReplayFast.packedGroup 3 0x71166000c06e820100121bdc16f884d1066002437b800b000201cc0124001800220cc005800502fe03a436a800911a60e9c00780c7111e15e4083800c801f00042c48003016215143138a8b02dd003603988ce8017000400480e90006231c46980190202490c2bc876d0ec629fc43d80c7111d002646d8001000600240ad88d9040220cc463837f11a5002645980078002001c1dd800911b608a40af40098002234c0068001000e000c4638009017e01f4426800b119e01cc05181fd013d002e000800911a601f44268145000e1b5490387ed020e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36385 : (runProg 6 (evenMask 217) (s36385,get4 s36385 0) p36385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u42 := (R (R (R (R (R Z4886 u8 8) u60 60) u72 72) u106 106) u124 124)
  have good : Claims4 f s36385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3856,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1006 24),(R (R Z5811 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1829,Z6668,Z1829,Z1829⟩,⟨Z2757,(R Z7596 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4813 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1203 24),Z6088,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2122 109),(R Z6856 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z5128,Z512,Z512⟩,⟨Z1396,Z6272,Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z7090,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3245⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5416 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),Z6518,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4751 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),Z5976,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6748,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2780,Z7693,Z2780,Z2780⟩⟩,⟨⟨Z283,(R (R Z4839 u8 8) u72 72),Z283,Z283⟩,⟨(R u93 Z1286 93),Z6128,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,Z6901,Z2219,Z2219⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7811 u64 64) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z5223,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),(R Z6366 u99 99),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2385 45),Z7202,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3310⟩,⟨⟨Z925,(R (R Z5478 u60 60) u124 124),Z925,Z925⟩,⟨(R u29 Z1567 29),Z6556,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),Z7497,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩⟩,⟨⟨⟨Z87,(R (R Z4772 u8 8) u72 72),Z87,Z87⟩,⟨Z1127,Z6012,Z1127,Z1127⟩,⟨Z1940,(R Z6798 u104 104),Z1940,Z1940⟩,⟨(R u103 Z2821 103),Z7716,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4866 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1343,Z6190,Z1343,Z1343⟩,⟨(R u12 Z2251 12),Z6952,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3044,(R Z7845 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5316,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),Z6406,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7269 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3341⟩,⟨⟨Z967,(R (R Z5584 u60 60) u124 124),Z967,Z967⟩,⟨(R u80 Z1642 80),(R Z6588 u99 99),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2652 u60 60),(R Z7530 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4793 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),Z6052,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6833,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u24 Z2847 24),(R Z7745 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z452 65),Z5063,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1368,Z6228,Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R Z7011 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z715,Z5373,Z715,Z715⟩,⟨(R u93 Z1497 93),Z6438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2507 113),Z7321,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨(R u24 Z990 24),Z5663,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6626 u64 64) u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2681,Z7548,Z2681,Z2681⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1017,(R (R Z5863 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1833,Z6680,Z1833,Z1833⟩,⟨Z2768,(R Z7606 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4817 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1210 24),Z6096,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u42 Z2151 42),(R (R Z6862 u64 64) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u113 Z2934 113),(R (R Z7786 u64 64) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),Z5148,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1403,Z6282,Z1403,Z1403⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z7094 u64 64),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,Z3260⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5433,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R Z6532 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),Z7390,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4755 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5988,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6760,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2784,(R Z7698 u99 99),Z2784,Z2784⟩⟩,⟨⟨Z293,(R (R Z4848 u8 8) u72 72),Z293,Z293⟩,⟨(R u93 Z1299 93),(R Z6138 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,(R Z6908 u99 99),Z2231,Z2231⟩,⟨Z3011,Z7818,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5255 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1430 12),Z6376,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2398 45),Z7213,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z930 u81 81),Z5505,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1581 93),Z6564,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z7513 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4778 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,Z6020,Z1139,Z1139⟩,⟨Z1969,(R Z6805 u64 64),Z1969,Z1969⟩,⟨Z2828,Z7724,Z2828,Z2828⟩⟩,⟨⟨Z343,(R (R Z4874 u8 8) u72 72),Z343,Z343⟩,⟨Z1348,(R Z6198 u99 99),Z1348,Z1348⟩,⟨(R u12 Z2260 12),Z6957,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3048 u124 124),(R Z7852 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5330,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),(R Z6414 u99 99),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2468 80),(R Z7282 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3357⟩,⟨⟨Z971,(R (R Z5605 u60 60) u124 124),Z971,Z971⟩,⟨(R Z1654 u88 88),(R Z6596 u99 99),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2661,(R Z7534 u99 99),Z2661,Z2661⟩,Z3715⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4798 u8 8) u72 72),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1190,Z6064,Z1190,Z1190⟩,⟨Z2042,(R Z6838 u64 64),Z2042,Z2042⟩,⟨(R u24 Z2856 24),Z7751,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z471 12),Z5082,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1380,Z6240,Z1380,Z1380⟩,⟨(R u109 Z2318 109),(R Z7021 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3198⟩,⟨⟨(R Z747 u16 16),Z5380,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R Z6448 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z7345 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3458⟩,⟨⟨(R u24 Z994 24),Z5697,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6636,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2714 113),Z7555,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,Z5954,Z1024,Z1024⟩,⟨Z1837,Z6692,Z1837,Z1837⟩,⟨Z2772,(R Z7622 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z247,(R (R Z4824 u8 8) u72 72),Z247,Z247⟩,⟨(R u24 Z1219 24),Z6106,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u42 Z2159 42),Z6866,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2952 42),(R Z7797 u104 104),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z551,Z5188,Z551,Z551⟩,⟨Z1408,(R Z6290 u64 64),Z1408,Z1408⟩,⟨(R u109 Z2357 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3293⟩,⟨⟨(R Z905 u17 17),Z5441,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1553,(R Z6540 u104 104),Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R Z7397 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4764 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z5996 u99 99),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6770 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,(R (R Z7704 u64 64) u99 99),Z2796,Z2796⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4855 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,Z6156,Z1322,Z1322⟩,⟨(R Z2239 u99 99),(R Z6916 u64 64),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3018,Z7825,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z574 12),Z5283,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1450,Z6384,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7241,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3319⟩,⟨⟨(R Z934 u81 81),Z5526,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1591 93),(R (R Z6572 u99 99) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),Z7517,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4783 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),(R Z6028 u64 64),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6810 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7733 u99 99) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,Z6208,Z1353,Z1353⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6985,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z694 u16 16),Z5343,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z6422,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2480 80),Z7309,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3378⟩,⟨⟨Z981,(R (R Z5614 u60 60) u124 124),Z981,Z981⟩,⟨Z1750,(R Z6604 u104 104),Z1750,Z1750⟩,⟨Z2670,(R Z7540 u104 104),Z2670,Z2670⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4802 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1194,(R Z6072 u104 104),Z1194,Z1194⟩,⟨(R (R Z2052 u8 8) u39 39),Z6842,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2871,Z7761,Z2871,Z2871⟩⟩,⟨⟨Z491,Z5093,Z491,Z491⟩,⟨Z1385,Z6252,Z1385,Z1385⟩,⟨(R u109 Z2322 109),(R Z7067 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3207⟩,⟨⟨(R u80 Z757 80),Z5388,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1506 29),(R Z6500 u99 99),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2524 49),Z7351,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨Z998,(R (R Z5714 u60 60) u124 124),Z998,Z998⟩,⟨Z1821,(R Z6652 u64 64),Z1821,Z1821⟩,⟨Z2734,(R Z7563 u64 64),Z2734,Z2734⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,Z5962,Z1031,Z1031⟩,⟨Z1860,Z6704,Z1860,Z1860⟩,⟨Z2776,(R Z7689 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4834 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z6116,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2199,(R Z6880 u64 64),Z2199,Z2199⟩,⟨Z2990,(R Z7801 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z557,Z5213,Z557,Z557⟩,⟨Z1412,Z6358,Z1412,Z1412⟩,⟨(R u109 Z2364 109),Z7178,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3300⟩,⟨⟨Z921,Z5469,Z921,Z921⟩,⟨(R u29 Z1557 29),Z6548,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),(R Z7493 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4768 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1107 24),Z6004,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1925,Z6793,Z1925,Z1925⟩,⟨(R u103 Z2816 103),(R Z7709 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4859 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1336,Z6178,Z1336,Z1336⟩,⟨(R u42 Z2243 42),Z6948,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3038,(R Z7836 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5310 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z6394,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7257 u99 99) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3328⟩,⟨⟨(R Z958 u17 17),Z5532,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1595 93),(R Z6580 u99 99),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R Z7523 u104 104),Z2628,Z2628⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4787 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z6038,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2023 103),Z6829,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2841,(R (R Z7740 u64 64) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z6216,Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z6994,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z709 80),(R (R Z5360 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),Z6430,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z7313,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3427⟩,⟨⟨(R Z985 u81 81),(R (R Z5647 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z6612 u104 104),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2677,(R Z7544 u104 104),Z2677,Z2677⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4809 u8 8) u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1198 u88 88),Z6080,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2056 u8 8),(R Z6849 u99 99),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7770 u99 99) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5100,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1391,(R Z6260 u99 99),Z1391,Z1391⟩,⟨(R u109 Z2326 109),(R Z7086 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z806 80),Z5406,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),Z6510,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2529 49),(R (R Z7369 u64 64) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨(R u24 Z1002 24),(R (R Z5776 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1825,Z6660,Z1825,Z1825⟩,⟨Z2749,Z7582,Z2749,Z2749⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1007 24),Z5813,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1830,(R Z6672 u64 64),Z1830,Z1830⟩,⟨Z2762,(R Z7599 u99 99),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4814 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),Z6090,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2128 109),(R Z6857 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),(R Z7776 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z513 12),Z5139,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1400,Z6276,Z1400,Z1400⟩,⟨(R u45 Z2333 45),Z7091,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3246⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5417,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z6520,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z7381,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4752 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,Z5978,Z1039,Z1039⟩,⟨(R Z1868 u99 99),Z6753,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2781,Z7694,Z2781,Z2781⟩⟩,⟨⟨Z290,(R (R Z4845 u8 8) u72 72),Z290,Z290⟩,⟨(R u93 Z1287 93),Z6132,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2221,Z6903,Z2221,Z2221⟩,⟨(R Z2997 u106 106),(R (R Z7814 u64 64) u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),Z5237,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1421 12),(R Z6368 u99 99),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2386 45),(R Z7206 u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3311 u124 124)⟩,⟨⟨Z926,Z5480,Z926,Z926⟩,⟨(R u29 Z1568 29),Z6558,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z7498,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩⟩,⟨⟨⟨Z88,(R (R Z4773 u8 8) u72 72),Z88,Z88⟩,⟨Z1128,Z6014,Z1128,Z1128⟩,⟨Z1943,Z6799,Z1943,Z1943⟩,⟨Z2822,(R Z7717 u64 64),Z2822,Z2822⟩⟩,⟨⟨Z340,(R (R Z4870 u8 8) u72 72),Z340,Z340⟩,⟨Z1344,Z6192,Z1344,Z1344⟩,⟨(R u42 Z2253 42),Z6953,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3045,Z7846,Z3045,Z3045⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5317,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z6408,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7271 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3351⟩,⟨⟨Z968,(R (R Z5585 u60 60) u124 124),Z968,Z968⟩,⟨(R u80 Z1644 80),(R Z6590 u99 99),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2653 u60 60),(R (R Z7531 u99 99) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4795 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z6058,Z1167,Z1167⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6834,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u24 Z2850 24),(R (R Z7747 u64 64) u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z455,Z5075,Z455,Z455⟩,⟨Z1369,(R Z6230 u64 64),Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R Z7013 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z722,Z5376,Z722,Z722⟩,⟨(R u93 Z1498 93),Z6440,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2508 113),(R Z7323 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨Z991,(R (R Z5669 u60 60) u124 124),Z991,Z991⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6628 u64 64) u104 104),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2682 49),Z7550,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5869 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1834,Z6682,Z1834,Z1834⟩,⟨Z2769,(R (R Z7611 u64 64) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4820 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1212 24),(R Z6098 u64 64),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u42 Z2152 42),Z6863,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2939 113),(R Z7789 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z5161,Z531,Z531⟩,⟨Z1404,Z6284,Z1404,Z1404⟩,⟨(R u45 Z2337 45),(R Z7106 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3261⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5434,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R Z6534 u99 99),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z7391 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4756 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z5990,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6763 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,(R Z7699 u99 99),Z2785,Z2785⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4849 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1304 u81 81),Z6148,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2236 u99 99),(R Z6909 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3012,Z7819,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z568 12),Z5275,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1440,Z6378,Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R Z7219 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R Z931 u81 81),(R (R Z5506 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1582 93),(R Z6566 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),(R Z7514 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4780 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z6022,Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z6807,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2829 103),Z7725,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4875 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1349,(R Z6200 u99 99),Z1349,Z1349⟩,⟨Z2273,(R Z6970 u64 64),Z2273,Z2273⟩,(R Z3049 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5337 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R Z6416 u99 99),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z7285,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3359⟩,⟨⟨Z972,Z5608,Z972,Z972⟩,⟨Z1712,(R (R Z6598 u64 64) u99 99),Z1712,Z1712⟩,⟨Z2664,(R Z7535 u99 99),Z2664,Z2664⟩,Z3716⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4799 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1191,(R Z6066 u99 99),Z1191,Z1191⟩,⟨Z2044,(R Z6839 u99 99),Z2044,Z2044⟩,⟨(R u24 Z2859 24),Z7752,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z5087,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1381,Z6242,Z1381,Z1381⟩,⟨(R u109 Z2319 109),Z7029,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3199⟩,⟨⟨(R Z748 u16 16),Z5381,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z6494,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7346,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3460⟩,⟨⟨(R u24 Z995 24),(R (R Z5702 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1818,Z6638,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7556 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,Z5956,Z1025,Z1025⟩,⟨Z1838,Z6694,Z1838,Z1838⟩,⟨Z2773,Z7625,Z2773,Z2773⟩⟩,⟨⟨Z255,(R (R Z4825 u8 8) u72 72),Z255,Z255⟩,⟨(R u24 (R Z1222 u8 8) 24),Z6113,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2189,(R Z6868 u64 64),Z2189,Z2189⟩,⟨(R u42 Z2965 42),(R Z7798 u104 104),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z554,(R (R Z5191 u60 60) u124 124),Z554,Z554⟩,⟨Z1409,(R Z6292 u64 64),Z1409,Z1409⟩,⟨(R u109 Z2358 109),(R Z7157 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨(R Z906 u17 17),Z5444,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1554 29),Z6542,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2558 113),Z7490,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R Z5998 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6771 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R Z7705 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z298,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z298,Z298⟩,⟨Z1323,Z6164,Z1323,Z1323⟩,⟨(R Z2240 u99 99),Z6918,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3023 u60 60),(R Z7831 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z575 12),Z5302,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R Z1460 u76 76),Z6386,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2420 109),Z7244,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨Z936,Z5528,Z936,Z936⟩,⟨(R u93 Z1592 93),(R Z6574 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z7519,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4784 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),Z6032,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z6811,Z1975,Z1975⟩,⟨(R u103 Z2833 103),(R Z7734 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),Z406,Z406⟩,⟨Z1354,Z6210,Z1354,Z1354⟩,⟨(R (R Z2293 u76 76) u124 124),Z6987,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z695 u16 16),(R (R Z5349 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z6424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u104 104),Z7310,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3382⟩,⟨⟨Z982,Z5616,Z982,Z982⟩,⟨Z1751,(R Z6606 u104 104),Z1751,Z1751⟩,⟨Z2673,(R Z7541 u104 104),Z2673,Z2673⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4803 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1195 u88 88),Z6074,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6845,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2877,(R Z7765 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z502,Z5096,Z502,Z502⟩,⟨Z1386,Z6254,Z1386,Z1386⟩,⟨(R u109 Z2323 109),Z7082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3208⟩,⟨⟨(R u80 Z758 80),Z5389,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R Z6502 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R Z7352 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨Z999,Z5739,Z999,Z999⟩,⟨Z1822,Z6654,Z1822,Z1822⟩,⟨Z2736,Z7578,Z2736,Z2736⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1035,Z5966,Z1035,Z1035⟩,⟨Z1864,(R Z6708 u64 64),Z1864,Z1864⟩,⟨Z2777,Z7690,Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,Z6118,Z1254,Z1254⟩,⟨Z2209,(R Z6883 u64 64),Z2209,Z2209⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7802 u64 64) u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z558,Z5218,Z558,Z558⟩,⟨Z1413,Z6360,Z1413,Z1413⟩,⟨(R u109 Z2365 109),(R Z7180 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3304⟩,⟨⟨Z922,(R (R Z5470 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1564 29),Z6550,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z7494,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4769 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1108 24),Z6006,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1931,Z6795,Z1931,Z1931⟩,⟨Z2817,(R (R Z7711 u64 64) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4862 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1337,Z6180,Z1337,Z1337⟩,⟨(R u42 Z2244 42),Z6949,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3041,(R Z7839 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5311 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z6396,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2424 109),(R (R Z7264 u64 64) u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3331⟩,⟨⟨(R Z959 u17 17),Z5536,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1606,(R Z6582 u99 99),Z1606,Z1606⟩,⟨(R Z2649 u60 60),Z7524,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4788 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z6046,Z1148,Z1148⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z6830 u99 99),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2843,(R Z7741 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z6218,Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R Z7002 u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z710 80),Z5361,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),Z6432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),Z7314,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3432⟩,⟨⟨(R Z986 u81 81),Z5648,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1761 u97 97),(R Z6616 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R Z2678 u124 124),(R (R Z7545 u64 64) u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1199 u88 88),Z6082,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R Z6850 u99 99),Z2083,Z2083⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7771 u99 99) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5103,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1392,(R Z6264 u104 104),Z1392,Z1392⟩,⟨(R u109 Z2328 109),(R Z7087 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z807 80),(R (R Z5412 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),Z6512,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z7370 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩,⟨⟨Z1003,Z5784,Z1003,Z1003⟩,⟨Z1826,Z6662,Z1826,Z1826⟩,⟨Z2750,Z7585,Z2750,Z2750⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1008 24),(R (R Z5814 u60 60) u124 124),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1831,Z6676,Z1831,Z1831⟩,⟨Z2763,(R (R Z7604 u64 64) u99 99),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4815 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1206 24),Z6092,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6858 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u113 Z2928 113),(R Z7777 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z518 12),Z5142,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1401,Z6278,Z1401,Z1401⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7092,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3258⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5421,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1532 93),Z6524,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),(R Z7382 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4753 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z5980,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6756 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2782,(R Z7696 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z291,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z291,Z291⟩,⟨(R u93 Z1292 93),(R Z6134 u99 99),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,Z6904,Z2222,Z2222⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7816 u64 64) u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5244 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1425 12),(R Z6370 u104 104),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2394 45),(R Z7207 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3312 u124 124)⟩,⟨⟨Z927,Z5495,Z927,Z927⟩,⟨(R u29 Z1569 29),Z6560,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),(R Z7500 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4774 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,Z6016,Z1131,Z1131⟩,⟨Z1956,Z6800,Z1956,Z1956⟩,⟨(R u103 Z2823 103),Z7720,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4872 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1345,Z6194,Z1345,Z1345⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6955,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R Z3046 u124 124),(R Z7848 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5318,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z6410,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7274,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3352⟩,⟨⟨Z969,Z5588,Z969,Z969⟩,⟨Z1645,(R Z6592 u99 99),Z1645,Z1645⟩,⟨(R Z2654 u60 60),(R Z7532 u99 99),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z141,Z141⟩,⟨Z1186,Z6060,Z1186,Z1186⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6835,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2852,Z7748,Z2852,Z2852⟩⟩,⟨⟨Z459,Z5076,Z459,Z459⟩,⟨Z1370,(R Z6232 u64 64),Z1370,Z1370⟩,⟨(R u109 Z2316 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3183⟩,⟨⟨Z724,Z5378,Z724,Z724⟩,⟨(R u93 Z1499 93),Z6442,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z7331 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨Z992,Z5670,Z992,Z992⟩,⟨(R (R Z1788 u33 33) u39 39),Z6632,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2708 113),(R Z7551 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z5871,Z1019,Z1019⟩,⟨Z1835,Z6684,Z1835,Z1835⟩,⟨Z2770,Z7612,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4822 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1214 24),(R Z6099 u64 64),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u42 Z2156 42),Z6864,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2942,(R (R Z7795 u64 64) u99 99),Z2942,Z2942⟩⟩,⟨⟨Z538,Z5163,Z538,Z538⟩,⟨Z1406,Z6286,Z1406,Z1406⟩,⟨(R u45 Z2338 45),(R Z7136 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3263⟩,⟨⟨Z883,Z5439,Z883,Z883⟩,⟨(R u93 Z1536 93),(R Z6536 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),(R Z7394 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4757 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z5992,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6766,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2786,(R Z7701 u99 99),Z2786,Z2786⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4850 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,Z6150,Z1307,Z1307⟩,⟨(R Z2237 u99 99),Z6911,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3015,(R Z7822 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u12 Z569 12),Z5281,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1441,Z6380,Z1441,Z1441⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7239 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3317⟩,⟨⟨(R Z932 u81 81),(R (R Z5507 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1583 93),(R Z6568 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),Z7515,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,Z6024,Z1141,Z1141⟩,⟨(R Z1972 u104 104),Z6808,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2830 103),(R Z7726 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4890 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1350,(R Z6202 u104 104),Z1350,Z1350⟩,⟨(R (R Z2290 u76 76) u106 106),Z6982,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R Z3050 u124 124)⟩,⟨⟨Z671,Z5339,Z671,Z671⟩,⟨(R u93 Z1487 93),(R Z6418 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2474 80),(R Z7291 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3373⟩,⟨⟨Z979,Z5611,Z979,Z979⟩,⟨(R u42 Z1723 42),(R (R Z6600 u64 64) u99 99),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2666,(R (R Z7538 u64 64) u99 99),Z2666,Z2666⟩,Z3722⟩⟩,⟨⟨⟨Z177,(R (R Z4800 u8 8) u72 72),Z177,Z177⟩,⟨Z1192,(R Z6068 u99 99),Z1192,Z1192⟩,⟨Z2047,(R Z6840 u104 104),Z2047,Z2047⟩,⟨Z2867,(R Z7753 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z5089,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨Z1383,Z6244,Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z7039,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3205⟩,⟨⟨(R u80 Z755 80),Z5386,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),Z6496,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,Z7347,Z2522,Z2522⟩,Z3462⟩,⟨⟨(R u24 Z996 24),(R (R Z5705 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1819,Z6644,Z1819,Z1819⟩,⟨(R u113 Z2720 113),Z7559,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3880,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1029,Z5958,Z1029,Z1029⟩,⟨Z1858,Z6696,Z1858,Z1858⟩,⟨Z2774,(R Z7629 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z267,(R (R Z4826 u8 8) u72 72),Z267,Z267⟩,⟨(R u24 (R Z1224 u8 8) 24),Z6114,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2197,(R Z6873 u64 64),Z2197,Z2197⟩,⟨(R Z2968 u60 60),(R Z7799 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z555,(R (R Z5205 u60 60) u124 124),Z555,Z555⟩,⟨Z1410,Z6350,Z1410,Z1410⟩,⟨(R u109 Z2359 109),Z7165,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3298⟩,⟨⟨(R Z907 u17 17),(R (R Z5451 u60 60) u124 124),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1555 29),Z6544,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2574,Z7491,Z2574,Z2574⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4766 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1091 u81 81),(R Z6000 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1917 109),Z6772,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2809,(R Z7706 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4857 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R Z6168 u64 64),Z1327,Z1327⟩,⟨(R Z2241 u99 99),(R Z6931 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3025,(R Z7832 u64 64),Z3025,Z3025⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5307 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6388,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2421 109),(R Z7247 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3325⟩,⟨⟨Z941,(R (R Z5529 u60 60) u124 124),Z941,Z941⟩,⟨(R u93 Z1593 93),(R Z6576 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),(R Z7521 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4785 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z6034,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),Z6812,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2835,(R Z7735 u99 99),Z2835,Z2835⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4899 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z6212,Z1355,Z1355⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6991 u64 64),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z696,Z5353,Z696,Z696⟩,⟨(R u93 Z1491 93),Z6426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z7311 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3384⟩,⟨⟨(R Z983 u81 81),Z5621,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1754,(R Z6608 u104 104),Z1754,Z1754⟩,⟨(R Z2675 u124 124),(R Z7542 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4804 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1196 u88 88),Z6076,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6847 u64 64),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7767 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u76 76),Z5098,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,Z6256,Z1388,Z1388⟩,⟨(R u109 Z2324 109),Z7084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3209⟩,⟨⟨Z767,Z5404,Z767,Z767⟩,⟨(R u29 Z1508 29),(R Z6504 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2526 49),(R Z7361 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨(R u24 Z1000 24),Z5741,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1823,Z6656,Z1823,Z1823⟩,⟨Z2742,(R Z7580 u104 104),Z2742,Z2742⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1036 u88 88),Z5968,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6712 u64 64),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2778,Z7691,Z2778,Z2778⟩⟩,⟨⟨Z281,(R (R Z4836 u8 8) u72 72),Z281,Z281⟩,⟨(R u29 Z1255 29),Z6120,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2212,Z6884,Z2212,Z2212⟩,⟨(R Z2994 u124 124),(R (R Z7807 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5219 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1414,Z6362,Z1414,Z1414⟩,⟨(R Z2381 u106 106),Z7181,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3305⟩,⟨⟨Z923,Z5475,Z923,Z923⟩,⟨(R u29 Z1565 29),Z6552,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),Z7495,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4770 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1111 24),Z6008,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1936,Z6796,Z1936,Z1936⟩,⟨(R u103 Z2819 103),Z7712,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4864 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1341,Z6182,Z1341,Z1341⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6950 u99 99),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z3042,(R Z7842 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5313,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1468 29),(R Z6398 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R Z7265 u104 104),Z2435,Z2435⟩,Z3337⟩,⟨⟨(R Z960 u17 17),Z5541,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6584 u99 99),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2650 u60 60),Z7525,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4789 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),Z6048,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z6831 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u24 Z2844 24),(R Z7742 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4903 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z6220,Z1359,Z1359⟩,⟨(R u45 Z2312 45),(R (R Z7008 u64 64) u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨(R u80 Z711 80),Z5367,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),Z6434,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7316,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3433⟩,⟨⟨(R Z988 u81 81),(R (R Z5650 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6620 u104 104),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R Z2679 u124 124),Z7546,(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3763⟩⟩,⟨⟨⟨Z194,(R (R Z4811 u8 8) u72 72),Z194,Z194⟩,⟨Z1200,Z6084,Z1200,Z1200⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6853 u99 99),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2893,(R (R Z7773 u99 99) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z510 u106 106),Z5106,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,Z6268,Z1394,Z1394⟩,⟨(R u45 (R u42 Z2330 42) 45),Z7088,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z813 80),Z5414,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),Z6514,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z7372 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩,⟨⟨Z1004,(R (R Z5786 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1827,Z6664,Z1827,Z1827⟩,⟨Z2751,(R Z7587 u64 64),Z2751,Z2751⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3868,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1009,Z5816,Z1009,Z1009⟩,⟨Z1832,Z6678,Z1832,Z1832⟩,⟨Z2764,(R Z7605 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4816 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1208 24),Z6094,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u42 Z2150 42),(R Z6860 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2933 113),(R (R Z7781 u64 64) u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5145 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1402,Z6280,Z1402,Z1402⟩,⟨(R u45 (R u42 Z2335 42) 45),Z7093,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3259⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z5428 u60 60) u124 124),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1533 93),Z6528,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z7387 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z5986,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1870 u104 104),Z6757,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2783,(R (R Z7697 u99 99) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z292,(R (R Z4847 u8 8) u72 72),Z292,Z292⟩,⟨(R u93 Z1293 93),(R Z6136 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,Z6906,Z2225,Z2225⟩,⟨Z2999,(R (R Z7817 u64 64) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z564,Z5254,Z564,Z564⟩,⟨(R u12 Z1427 12),(R Z6372 u104 104),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2395 45),Z7209,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3313 u124 124)⟩,⟨⟨Z928,Z5504,Z928,Z928⟩,⟨(R u93 Z1580 93),Z6562,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z7512,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4775 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1138,Z6018,Z1138,Z1138⟩,⟨Z1967,Z6801,Z1967,Z1967⟩,⟨(R u103 Z2827 103),(R Z7722 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,Z6196,Z1347,Z1347⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6956,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R Z3047 u124 124),(R Z7851 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5324 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z6412,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7277 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3353⟩,⟨⟨Z970,(R (R Z5595 u60 60) u124 124),Z970,Z970⟩,⟨(R u80 Z1651 80),(R Z6594 u99 99),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2660,(R Z7533 u99 99),Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4797 u8 8) u72 72),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1187,Z6062,Z1187,Z1187⟩,⟨Z2041,Z6836,Z2041,Z2041⟩,⟨(R u24 Z2853 24),Z7749,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u42 Z466 42),Z5079,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1374,Z6238,Z1374,Z1374⟩,⟨(R u109 Z2317 109),Z7017,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3195⟩,⟨⟨(R Z746 u16 16),(R (R Z5379 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),Z6444,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z7344 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨Z993,Z5694,Z993,Z993⟩,⟨(R Z1789 u33 33),Z6634,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2713 113),Z7552,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5872 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1836,(R Z6688 u64 64),Z1836,Z1836⟩,⟨Z2771,(R Z7617 u64 64),Z2771,Z2771⟩⟩,⟨⟨Z244,(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),Z244,Z244⟩,⟨(R u24 Z1216 24),(R Z6100 u64 64),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u42 Z2158 42),Z6865,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2946,(R (R Z7796 u64 64) u99 99),Z2946,Z2946⟩⟩,⟨⟨Z550,(R (R Z5187 u60 60) u124 124),Z550,Z550⟩,⟨Z1407,Z6288,Z1407,Z1407⟩,⟨(R u45 Z2339 45),(R (R Z7144 u64 64) u99 99),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3292⟩,⟨⟨(R Z904 u17 17),(R (R Z5440 u60 60) u124 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1552,(R Z6538 u104 104),Z1552,Z1552⟩,⟨(R u113 Z2556 113),(R Z7396 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4758 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R Z5994 u99 99),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6768,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7703 u99 99),Z2787,Z2787⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4853 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,Z6154,Z1321,Z1321⟩,⟨Z2238,Z6915,Z2238,Z2238⟩,⟨Z3016,Z7823,Z3016,Z3016⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5282 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1444,Z6382,Z1444,Z1444⟩,⟨(R u109 Z2411 109),(R Z7240 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3318⟩,⟨⟨(R Z933 u81 81),Z5508,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1590 93),(R (R Z6570 u99 99) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z7516,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4782 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R Z6026 u64 64),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6809 u99 99),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2831,(R Z7732 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1352,(R Z6204 u104 104),Z1352,Z1352⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6984 u104 104),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3051⟩,⟨⟨(R Z693 u16 16),Z5342,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),(R Z6420 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),Z7307,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3375⟩,⟨⟨Z980,Z5613,Z980,Z980⟩,⟨(R Z1735 u33 33),(R Z6602 u104 104),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2667,(R Z7539 u104 104),Z2667,Z2667⟩,Z3733⟩⟩,⟨⟨⟨Z183,(R (R Z4801 u8 8) u72 72),Z183,Z183⟩,⟨Z1193,(R Z6070 u104 104),Z1193,Z1193⟩,⟨(R Z2051 u39 39),Z6841,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,(R Z7758 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u42 Z478 42),Z5092,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1384,Z6250,Z1384,Z1384⟩,⟨(R u109 Z2321 109),Z7054,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3206⟩,⟨⟨(R u80 Z756 80),(R (R Z5387 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),(R Z6498 u99 99),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z7350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩,⟨⟨Z997,(R (R Z5706 u60 60) u124 124),Z997,Z997⟩,⟨Z1820,Z6648,Z1820,Z1820⟩,⟨Z2731,Z7562,Z2731,Z2731⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1030,Z5960,Z1030,Z1030⟩,⟨Z1859,(R Z6700 u64 64),Z1859,Z1859⟩,⟨Z2775,(R Z7632 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4827 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z6115,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2198,Z6876,Z2198,Z2198⟩,⟨Z2979,(R Z7800 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z556,Z5207,Z556,Z556⟩,⟨Z1411,Z6352,Z1411,Z1411⟩,⟨(R u109 Z2363 109),Z7177,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3299⟩,⟨⟨Z920,Z5464,Z920,Z920⟩,⟨(R u29 Z1556 29),Z6546,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,(R Z7492 u99 99),Z2575,Z2575⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4767 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z6002,Z1095,Z1095⟩,⟨Z1924,(R Z6778 u64 64),Z1924,Z1924⟩,⟨(R Z2810 u39 39),(R Z7707 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z300,(R (R Z4858 u8 8) u72 72),Z300,Z300⟩,⟨Z1335,Z6172,Z1335,Z1335⟩,⟨Z2242,Z6946,Z2242,Z2242⟩,⟨Z3037,Z7835,Z3037,Z3037⟩⟩,⟨⟨(R u12 Z580 12),Z5308,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6392,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7256 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3327⟩,⟨⟨(R Z957 u17 17),Z5530,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1594 93),(R Z6578 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2626 u99 99),(R Z7522 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4786 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z6036,Z1146,Z1146⟩,⟨(R u103 Z2019 103),(R Z6817 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,(R Z7738 u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4900 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z6214,Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z6993 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z708 80),Z5357,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z6428,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),(R Z7312 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3385⟩,⟨⟨(R Z984 u81 81),Z5623,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6610 u104 104),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R Z2676 u124 124),(R Z7543 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4807 u8 8) u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),Z6078,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6848 u99 99) u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7769 u99 99) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5099 u60 60) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1390,(R Z6258 u99 99),Z1390,Z1390⟩,⟨(R u109 Z2325 109),Z7085,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211⟩,⟨⟨Z776,(R (R Z5405 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1509 29),Z6508,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R (R Z7362 u99 99) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3491⟩,⟨⟨(R u24 Z1001 24),Z5757,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1824,Z6658,Z1824,Z1824⟩,⟨Z2748,Z7581,Z2748,Z2748⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1037 u88 88),Z5974,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6724,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2779,Z7692,Z2779,Z2779⟩⟩,⟨⟨Z282,(R (R Z4837 u8 8) u72 72),Z282,Z282⟩,⟨(R u93 Z1281 93),Z6126,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,Z6887,Z2218,Z2218⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7810 u104 104),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z5220,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1416 12),Z6364,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2383 45),(R Z7187 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3306⟩,⟨⟨Z924,Z5477,Z924,Z924⟩,⟨(R u29 Z1566 29),Z6554,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),Z7496,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4771 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z6010,Z1114,Z1114⟩,⟨Z1937,(R Z6797 u99 99),Z1937,Z1937⟩,⟨Z2820,Z7714,Z2820,Z2820⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1342,Z6184,Z1342,Z1342⟩,⟨(R u12 Z2249 12),(R Z6951 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3043,Z7844,Z3043,Z3043⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5314,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z6400 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2456 u64 64),(R Z7267 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3339⟩,⟨⟨(R Z962 u17 17),Z5547,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1638 80),(R Z6586 u99 99),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2651,Z7529,Z2651,Z2651⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4790 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),Z6050,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6832,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2846,(R Z7743 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z447 65),Z5057,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z6224,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z7009 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z712 80),(R (R Z5370 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),Z6436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2506 113),(R Z7319 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3434⟩,⟨⟨Z989,(R (R Z5660 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6624 u104 104),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R Z2680 u124 124),Z7547,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4812 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1202 24),Z6086,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2121 109),(R (R Z6855 u64 64) u99 99),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R (R Z7774 u99 99) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5124 u60 60) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1395,Z6270,Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z7089,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3242⟩,⟨⟨(R u80 Z819 80),(R (R Z5415 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1529 93),Z6516,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2532 49),(R Z7375 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩,⟨⟨Z1005,(R (R Z5787 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1828,Z6666,Z1828,Z1828⟩,⟨Z2754,(R Z7589 u104 104),Z2754,Z2754⟩,Z3855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36385 ok36385)
