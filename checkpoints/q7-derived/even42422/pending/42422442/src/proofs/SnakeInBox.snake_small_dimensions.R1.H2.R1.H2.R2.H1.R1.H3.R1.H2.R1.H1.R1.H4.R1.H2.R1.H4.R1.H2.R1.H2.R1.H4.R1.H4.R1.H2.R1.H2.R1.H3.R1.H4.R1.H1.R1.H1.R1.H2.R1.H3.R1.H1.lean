import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 1071957873766563896) (lf 57349)) (node (lf 3825541157) (lf 7379481342685233922078) (lf 3825541157) (lf 3825541157)) (node (lf 119310502125705) (lf 1144046255204073550) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 8559964864919107715080) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 7583670313) (lf 963880277192015912) (lf 7583670313) (lf 7583670313)) (node (lf 1089988771796639890) (lf 891797947766325260) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1957999) (lf 7305586270103599759372) (lf 1957999) (lf 1957999))) (node (node (lf 5704491029) (lf 11677491246) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418967) (lf 139649520484396) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288969) (lf 1107970730551590934) (lf 6510288969) (lf 6510288969)) (node (lf 134705544077493) (lf 6789077440436839301140) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10537312397) (lf 86871887822876) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 116560447045686) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 118757658394704) (lf 15101321375) (lf 15101321375)) (node (lf 7584096321) (lf 9076861016248450646038) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1089541) (lf 3391821) (lf 8707836089169320017990) (lf 1089541)) (node (lf 15772016811) (lf 10603724830) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 138552827412566) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960214593576) (lf 8707610875103090622472) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 1482805) (lf 1080981565829988392) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 738668412469018638) (lf 16443449557) (lf 16443449557)) (node (lf 1080995317913796782) (lf 8560117989505461846028) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838659603) (lf 524323) (lf 5838659603) (lf 5838659603)) (node (lf 4362543145) (lf 9371846805035894243374) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 1107975678689460260) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 8560117993903508357140) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302685) (lf 9297942725255005323292) (lf 1302685) (lf 1302685)) (node (lf 614467) (lf 1135019264605519936) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1130533263338471512) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 7969885242734605287460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3539285) (lf 1071986461069115472) (lf 1351813)) (node (lf 1062952877763674276) (lf 131951999451166) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806791) (lf 698140414741495816) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 9002902895471056437256) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863536647) (lf 954852741669879836) (lf 43433863536647) (lf 43433863536647)) (node (lf 134702859493557) (lf 810742495222071340) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 1130538755930636302) (lf 65426780905495) (lf 65426780905495)) (node (lf 925805) (lf 6051198666989325418510) (lf 925805) (lf 925805))) (node (node (lf 963870386419851410) (lf 116553870327875) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564827) (lf 131953073193006) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1107976778201088038) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 9003074038853966594068) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414894044026257412) (lf 1080949679992717340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 15033172032) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1108015261108060268) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8707908128071660404772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 95662746484776) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 1130533257969762312) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 9076861008551869251592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171593) (lf 94568939094056) (lf 1171593) (lf 1171593)) (node (lf 34638307581975) (lf 8265060173910305767468) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 738675561106538518) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 7969741115451901263886) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933637640) (lf 1144031961552699459) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4094009373) (lf 116560312827956) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1107986673805738040) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 7969822184643240591382) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005338427527) (lf 138548935098396) (lf 127005338427527) (lf 127005338427527)) (node (lf 126458200121478) (lf 13690847308) (lf 126458200121478) (lf 126458200121478)) (node (lf 1876133) (lf 8559928836122088685576) (lf 1876133) (lf 1876133)) (node (lf 3162407) (lf 1062940778772955174) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3506491) (lf 8707836081472738623544) (lf 90119)) (node (lf 57728185999397) (lf 9371729702649489375262) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 117661971955796) (lf 15638012041) (lf 15638012041)) (node (lf 15503777959) (lf 7305649318299359805448) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3342703) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862459154472) (lf 1144024264971190312) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324303) (lf 6789140486433576091660) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670547) (lf 98966985769012) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 819750794927980590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 891802896575283236) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 6125057704176870785044) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 954848888546983964) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 131953610063926) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 129752774836304) (lf 1843297) (lf 1843297)) (node (lf 1729450434148171840) (lf 7969741127546529169444) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 9003056051943247773766) (lf 1409392645)) (node (lf 3020201997) (lf 7896125284738862252062) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 138553498501216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033582820) (lf 7305739390291907379208) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10537246853) (lf 3359103) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299797) (lf 15033172008) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832803989) (lf 828747553117241358) (lf 14832803989) (lf 14832803989)) (node (lf 1974385) (lf 8560181039900245147660) (lf 1974385) (lf 1974385))) (node (node (lf 30238650327059) (lf 139646432993344) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515702) (lf 963865983540903982) (lf 1515702) (lf 1515702)) (node (lf 1827027) (lf 1130512369261789222) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365782) (lf 891794095449096212) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 15033680028) (lf 819740898383806492) (lf 15033680028) (lf 15033680028)) (node (lf 13758963845) (lf 131948912164928) (lf 13758963845) (lf 13758963845)) (node (lf 106994141370981130044981282) (lf 1130538760896692312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 9002902910864219226148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 8781695132953935151192) (lf 2617319431)) (node (lf 1062952877763625100) (lf 139648580960286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 1130494775062216712) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478797) (lf 1098953083654373384) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961593105863866925062) (lf 10940022812) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915996881045) (lf 9371756731943835041836) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511405016791359471638) (lf 891797948303196180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584161873) (lf 6125057700878335901710) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675913) (lf 138546787237955) (lf 1543675913) (lf 1543675913)) (node (lf 2056371) (lf 100067638165556) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 101165472284728) (lf 8389369941) (lf 8389369941)) (node (lf 8389566557) (lf 7305649325995941199894) (lf 8389566557) (lf 8389566557))) (node (node (lf 1026919682631049378) (lf 7896161312436369653788) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217821735768226848834) (lf 16912449600) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852630117) (lf 1130538762373087342) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 9076861023945032040484) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260774) (lf 11677319208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078771784) (lf 1130537656016338952) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507057823917) (lf 7305550241306580729868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 1335336) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 1080958476085739564) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 1130504671606538262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 828740402130911246) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 16107044931) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 972886381565771846) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 891795194960723990) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1035927981061849222) (lf 783713199668396062) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 131955086458956) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 8707836071577133973542) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 9076861034940148318264) (lf 1204357)) (node (lf 7046766601) (lf 819741998834958366) (lf 7046766601) (lf 7046766601)) (node (lf 5302231115) (lf 131955623329876) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227497) (lf 8707601867903835865096) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 24740957888523) (lf 3252619) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 1144026463994478632) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 1130534357749841932) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140203907735787) (lf 8560027917512914272268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136348821) (lf 1135006070465912884) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 954858784151830574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 90168208523300) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162423) (lf 7969732111551181389844) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960982613777399830) (lf 6641602571436743295004) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 109956397858880) (lf 17114325175) (lf 17114325175)) (node (lf 15101321433) (lf 134150821412944) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 7305739405685070168100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3211601) (lf 1062968266563715152) (lf 10000343173)) (node (lf 59926403915789) (lf 10603839518) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980237) (lf 139654889193596) (lf 13758980237) (lf 13758980237)) (node (lf 131957033566408) (lf 8707691939896383438856) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13758603405) (lf 3211649) (lf 13758603405) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 16912449576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 137998239399950) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129856913489) (lf 1044912086343876620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 1080973869248479299) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 1135002771931119662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 1144050110474928310) (lf 972858889278717972) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1368227) (lf 963856087936139292) (lf 1368227) (lf 1368227)) (node (lf 15369674957) (lf 1080980466318344256) (lf 15369674957) (lf 15369674957)) (node (lf 1876131) (lf 1130534363923857512) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 1062939679261327396) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3440987) (lf 9076861061328427384936) (lf 4764852231)) (node (lf 4228243495) (lf 900814488306286632) (lf 4228243495) (lf 4228243495)) (node (lf 44535523156041) (lf 1130512367248523272) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 8781623031379431981064) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 783713201077731358) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 1080958476085624876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 972858891627593748) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 7969732108252646506510) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972877321) (lf 14228414548) (lf 5972877321) (lf 5972877321)) (node (lf 9224227824150015983770) (lf 1080962874132135988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1044936279022436408) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703836) (lf 8781388851895389683734) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 9371900838335818137628) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 13422411848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 6789032397843495747592) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 7969822193439333613606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2751537159) (lf 3260777) (lf 2751537159) (lf 2751537159)) (node (lf 8781505959233624260750) (lf 900819985864507432) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 698139315498287116) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590605) (lf 8781289767206029213708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 137998776270870) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798452) (lf 7969885230639977381902) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1269899) (lf 17046683715) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 1080963973643763766) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1062958374113345606) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 1044917583902015510) (lf 8523849825) (lf 8523849825))) (node (node (lf 22542605918217) (lf 1080950779504033822) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333810761) (lf 963886874261880910) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 8559955857719852957704) (lf 7986798663) (lf 7986798663)) (node (lf 3244337) (lf 9076861025044543668262) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1071965570347958342) (lf 1335431)) (node (lf 11745468587) (lf 86866653610014) (lf 11745468587) (lf 11745468587)) (node (lf 128656552321162) (lf 123159664394326) (lf 128656552321162) (lf 128656552321162)) (node (lf 13282160193960349040680) (lf 7305658325498614562824) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308936883) (lf 138546787237928) (lf 16308936883) (lf 16308936883)) (node (lf 16443416787) (lf 698140415144149006) (lf 16443416787) (lf 16443416787)) (node (lf 140203907735727) (lf 747674509326467084) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519248530) (lf 1135007169977540662) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543159) (lf 1144009971319963694) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 1130531060825522212) (lf 778323) (lf 778323)) (node (lf 13798700558169410289718) (lf 8781397857995132813332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12819095703) (lf 7379481341585722294300) (lf 12819095703) (lf 12819095703)) (node (lf 532543) (lf 112155421147200) (lf 532543) (lf 532543)) (node (lf 876645) (lf 1044953871208480856) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 8707691955289546227748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 1062977062656868432) (lf 11074117765)) (node (lf 103915460010125) (lf 9371900839435329765406) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 698134917183275016) (lf 15906480269) (lf 15906480269)) (node (lf 109412288176133265261412394) (lf 891787498379329544) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046286980775231620) (lf 711654507528044572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 7527055302971760164908) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 1062934733740933134) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584211025) (lf 8560262104693537964044) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 963882476215304259) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 8855401021365870575662) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 1130533259983028262) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1107966880113098772) (lf 1040507) (lf 1040507))) (node (node (lf 29140078370853) (lf 1144000075715313692) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924391044) (lf 1080981565829988416) (lf 116561924391044) (lf 116561924391044)) (node (lf 1990891) (lf 1130538761970434152) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 8560262117887677497380) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 1080958476085461032) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 1130522262853320712) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091627) (lf 8781695088973470040072) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1130533258775068692) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 9076536752677232869390) (lf 1990771) (lf 1990771))) (node (node (lf 5973155861) (lf 14362001443) (lf 5973155861) (lf 5973155861)) (node (lf 8389140541) (lf 112162266251316) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 1130533261190987832) (lf 15101304989) (lf 15101304989)) (node (lf 9335178535360133824700) (lf 747680006884605974) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120682653817520134) (lf 9371909845535072895004) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200129735) (lf 123158724870216) (lf 126458200129735) (lf 126458200129735)) (node (lf 1941733) (lf 6051171642093026263048) (lf 1941733) (lf 1941733)) (node (lf 3178789) (lf 7969885243834116915238) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490004103) (lf 3506539) (lf 13490004103) (lf 13490004103)) (node (lf 4362461225) (lf 131948912050216) (lf 4362461225) (lf 4362461225)) (node (lf 14295916691) (lf 747682759690207244) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 666609716033650700) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1946329107) (lf 900815587818102830) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 1130531059885998102) (lf 6510288983) (lf 6510288983)) (node (lf 134706483601589) (lf 8707836058382994440206) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164980977407000588) (lf 711654507326717980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 109963377180726) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1098987171132375110) (lf 6375989279) (lf 6375989279)) (node (lf 8523620417) (lf 8560262110191096102934) (lf 8523620417) (lf 8523620417))) (node (node (lf 7046766631) (lf 7527046288075924013086) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 14362001486) (lf 14564270279) (lf 14564270279)) (node (lf 16577798375) (lf 6789077433839769534472) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 9076689898154307928120) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 1098979471933440056) (lf 90117)) (node (lf 2751766537) (lf 783713201815928862) (lf 2751766537) (lf 2751766537)) (node (lf 128106595147913) (lf 16912449614) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 8707538817509052563464) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 7583834157) (lf 1008916274136809512) (lf 7583834157) (lf 7583834157)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 675616915288408076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704687637) (lf 1135002771931029550) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322647) (lf 98967723868206) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438565960) (lf 747687708499165220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041812513980628) (lf 675621313334919188) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12684861589) (lf 9297870667660967264284) (lf 12684861589) (lf 12684861589)) (node (lf 4228309023) (lf 8855401025763917086774) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 138003205521488) (lf 17114587351) (lf 17114587351)) (node (lf 1729451534465237088) (lf 6789149506826970382372) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 872488965) (lf 3457357) (lf 8781623065464292442182) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1134993975837982750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285802504266) (lf 139652339056726) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789404873) (lf 8781397851398063046664) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 14362001448) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368533) (lf 1130493675953225742) (lf 14564368533) (lf 14564368533)) (node (lf 1144046262788374702) (lf 8707691942095406694412) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3691241495) (lf 1335360) (lf 3691241495) (lf 3691241495)) (node (lf 11511056563710617616424) (lf 918829986730311726) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810635) (lf 828753601303609382) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 8707691946493453205524) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15100797085) (lf 810733699129049116) (lf 15100797085) (lf 15100797085)) (node (lf 680003) (lf 1144026463994478656) (lf 680003) (lf 680003)) (node (lf 843843) (lf 1071975468972752984) (lf 843843) (lf 843843)) (node (lf 3211529) (lf 8560181053094384680996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1099008059235991632) (lf 1105927)) (node (lf 1062944631225090188) (lf 9298239963929923944478) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523106831) (lf 738675560167014408) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 972852292208951304) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863667727) (lf 954848888547205148) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 738675560972320788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194641) (lf 6789068429939049660430) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870385950048390) (lf 117653516173379) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 9298239972726016966702) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1130538757541249062) (lf 8389402717) (lf 8389402717)) (node (lf 2056427) (lf 9076861015148939018260) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 10469621788) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 16107044928) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 1130538762238869612) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 8781695104366632828964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 963865983540641832) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 1071941932593037320) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307900154029) (lf 5534662810227242549260) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1155209) (lf 95668450738216) (lf 1155209) (lf 1155209)) (node (lf 65424633159703) (lf 8855355984270085161004) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 747682760361295894) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 8560036925811680657422) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261056277933621256) (lf 15033720928) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 108862053679174) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388927) (lf 8560117995003019984918) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 819750800901554310) (lf 139648446742556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 1144026463994495052) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8707502788712033533960) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1071947978161913894) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 8781623057767711047736) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 9298122900026426048596) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 738665111048454152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667130408) (lf 1080976068271767592) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 12544308438262711230546) (lf 1130531059214909452) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 61030076637231) (lf 7305649320498383061004) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117110136283283) (lf 954862087988478004) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 7896026214343152943150) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 1130512369127571492) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041811574325428) (lf 6789140490831622602772) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 34636696838159) (lf 1080949679992406044) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 9298239977124063477814) (lf 8523341855) (lf 8523341855)) (node (lf 6510338129) (lf 138004547862608) (lf 6510338129) (lf 6510338129)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 9076843028238220197958) (lf 2483134469)) (node (lf 7315234853) (lf 8855355976573503766558) (lf 7315234853) (lf 7315234853)) (node (lf 12249124504285601153036) (lf 139653010145376) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1080992019110461640) (lf 828737103596027912) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11610988677) (lf 3383707) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 16107044904) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416725) (lf 891797947900542990) (lf 16443416725) (lf 16443416725)) (node (lf 62129856946281) (lf 8707754992490189996044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832446984211) (lf 109956397858883) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515700) (lf 1008901980485697582) (lf 1515700) (lf 1515700)) (node (lf 1827019) (lf 91269867634726) (lf 1827019) (lf 1827019)) (node (lf 1144050111280365750) (lf 7969885233938512265236) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 303139) (lf 7896026204447548293148) (lf 303139) (lf 303139)) (node (lf 15369674953) (lf 639040) (lf 15369674953) (lf 15369674953)) (node (lf 1892581) (lf 1062977065811017832) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 9076689887159191650340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 9076843038133824847960) (lf 4764803079)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465414) (lf 828747552714588168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 1107960283043332104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593105864873598982) (lf 10469531676) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702322458773) (lf 819749694476828716) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1130512368053829652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 925777) (lf 6789140487533087719438) (lf 925777) (lf 925777))) (node (node (lf 3825393685) (lf 139646433083459) (lf 3825393685) (lf 3825393685)) (node (lf 1400987) (lf 98961281515572) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 138001057972280) (lf 6241820701) (lf 6241820701)) (node (lf 8389566525) (lf 738672807629848598) (lf 8389566525) (lf 8389566525))) (node (node (lf 1026915284114751620) (lf 8855392004271011168284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 17046683712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 1130538762775740532) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 9076870031144286797860) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 1071952929991475342) (lf 1144009971319816232) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078755400) (lf 1107970729612066824) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091597) (lf 639588118269378572) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 11543363628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 891797948437413910) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415253) (lf 7969822180245194080270) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1286299) (lf 16912769148) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 918834384642506806) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 1130522267014070342) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 7969885235038023893014) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8486322024707295297670) (lf 86865713889310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 9298239989218691383372) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 7305577260705321746440) (lf 7047274535) (lf 7047274535)) (node (lf 3506473) (lf 8781623047872106397734) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 972886377069412422) (lf 1335429)) (node (lf 57728185999369) (lf 8855256897381701435422) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 57731139051561) (lf 8781388844198808289288) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 42333143932939) (lf 3277175) (lf 42333143932939) (lf 42333143932939)) (node (lf 7717969971) (lf 117653516173352) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262711230484) (lf 1098963530625744908) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 132507192090799) (lf 8781388846397831544844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283269) (lf 1144013269854871604) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 963865983540789294) (lf 1515577) (lf 1515577)) (node (lf 123159866671304) (lf 137999715794980) (lf 123159866671304) (lf 123159866671304)) (node (lf 69826975031351) (lf 8560027921910960783380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 94568469331996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 963880277192015936) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 138005084799056) (lf 15101305049) (lf 15101305049)) (node (lf 3227907) (lf 828752496758816804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 1071975465952673872) (lf 11074084997)) (node (lf 95119232770189) (lf 1144001175227056158) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 137997836312584) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 8781478916191355863048) (lf 1925227) (lf 1925227))) (node (node (lf 13758734477) (lf 3244417) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 17046683688) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 972862741193359374) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211049) (lf 1062926485121794060) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 1144009971320078382) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1044926383417786406) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 1044916484390387732) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400995) (lf 1080949679992602652) (lf 1400995) (lf 1400995)) (node (lf 14295867525) (lf 14227767360) (lf 14295867525) (lf 14295867525)) (node (lf 1925351) (lf 1099005862830047336) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 1071946878650286116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 9076870070726705397868) (lf 2617434119)) (node (lf 3154436111) (lf 918828887084204072) (lf 3154436111) (lf 3154436111)) (node (lf 53331750412365) (lf 85221278613512) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 9002983960264349253640) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222791) (lf 900806791725080606) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 11543248940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1044920335634071572) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175186156) (lf 8560027918612425900046) (lf 16175186156) (lf 16175186156))) (node (node (lf 5973155863) (lf 14227767363) (lf 5973155863) (lf 5973155863)) (node (lf 4362575925) (lf 12080119860) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130531062167699512) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703804) (lf 9076536757075279380502) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 30239724216359) (lf 8855401011470265925660) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 116561655005256) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908965) (lf 7969624018563054534664) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899020807) (lf 3309929) (lf 4899020807) (lf 4899020807)) (node (lf 3154485289) (lf 963870381587218472) (lf 3154485289) (lf 3154485289)) (node (lf 7718232147) (lf 1130484879725854732) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590573) (lf 9076437672385918910476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 1135001672419401772) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 9371900847131911159852) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 972859988789911574) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 8560181040999756775438) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1286173) (lf 1144052852273938499) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 12214337590) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 1130533262130511942) (lf 6376054863) (lf 6376054863)) (node (lf 8523849793) (lf 1062931982679932950) (lf 8523849793) (lf 8523849793))) (node (node (lf 57727112241189) (lf 10603528222) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852041) (lf 1080980466318344270) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 8707529810309797806088) (lf 7986798631) (lf 7986798631)) (node (lf 3309873) (lf 891813886658396216) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1098987168514834502) (lf 1204363)) (node (lf 11611234443) (lf 954849988058808350) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 747672310303211528) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282388627) (lf 1080980466318344232) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 1130485979371716622) (lf 14295916693) (lf 14295916693)) (node (lf 140203773485231) (lf 8560036924712169029644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 116553870237760) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655849) (lf 900815588220796974) (lf 3825655849) (lf 3825655849)) (node (lf 680011) (lf 1062939682415673380) (lf 680011) (lf 680011)) (node (lf 140204310421719) (lf 7305739396888977145876) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14966579351) (lf 783712102304301084) (lf 14966579351) (lf 14966579351)) (node (lf 532541) (lf 963882476215304256) (lf 532541) (lf 532541)) (node (lf 942181) (lf 1130531064315183192) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 8781478931584518651940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3375445) (lf 1071984262045827152) (lf 1155205)) (node (lf 130304812884133) (lf 8855401012569777553438) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 698136016694919176) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960235) (lf 7969885227341442498568) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 783720898397323308) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003799) (lf 1071941932995690510) (lf 65426781003799) (lf 65426781003799)) (node (lf 7584194665) (lf 8707836057283482812428) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782145159) (lf 13690830915) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 117659421818926) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1071947981182058534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007723) (lf 8707836061681529323540) (lf 1007723) (lf 1007723))) (node (node (lf 88253503491431971867082756) (lf 109961632350236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125358017413252) (lf 14362001472) (lf 125358017413252) (lf 125358017413252)) (node (lf 1925283) (lf 1130534364192292972) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 8707836070477622345764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 96218744414351) (lf 11543085096) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192783) (lf 1044920334828765192) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 9003056017858387312648) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 7896107278036934131756) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1071941933398343700) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 6789149494732342476814) (lf 7986913395) (lf 7986913395))) (node (node (lf 5973155849) (lf 14362632278) (lf 5973155849) (lf 5973155849)) (node (lf 4094074925) (lf 9298077846437966217268) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1071957876786708536) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 8781397859094644441110) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952352403462) (lf 131951865233436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117661167575174) (lf 131954818023496) (lf 117661167575174) (lf 117661167575174)) (node (lf 15906676901) (lf 6124958618387998687240) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 8560181054193896308774) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490004101) (lf 3539307) (lf 13490004101) (lf 13490004101)) (node (lf 7583686697) (lf 524328) (lf 7583686697) (lf 7583686697)) (node (lf 16309215443) (lf 1130494775330652172) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 7969660049559096819724) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3556941843) (lf 95668451000366) (lf 3556941843) (lf 3556941843)) (node (lf 135802102669463) (lf 131952938975276) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 1062934734277804054) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461525) (lf 8781623034677966864398) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606868) (lf 711654508266242076) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 7896125297933001785398) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1130537660177088582) (lf 8523603999) (lf 8523603999)) (node (lf 8389533793) (lf 8707836062781040951318) (lf 8389533793) (lf 8389533793))) (node (node (lf 31338833174537) (lf 8855211861385427648542) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012103) (lf 1144031961552699470) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 7305586267904576503816) (lf 15638257863) (lf 15638257863)) (node (lf 3408183) (lf 972878680488017976) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 1107986671322398776) (lf 286725)) (node (lf 7046766629) (lf 8855220868584682405918) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 17046683726) (lf 15638143177) (lf 15638143177)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 7583834153) (lf 1080973869248479272) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610195) (lf 85221547048972) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826572574767) (lf 7969669056758351577100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 1144009971319988270) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 819750793988456494) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1130494776941264932) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980596) (lf 7969669061156398088212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12684861581) (lf 810733698323644444) (lf 12684861581) (lf 12684861581)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 127553751547984) (lf 14967038111) (lf 14967038111)) (node (lf 1729451534465237056) (lf 7305658340891777351716) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 1409359877) (lf 3539277) (lf 8707908146763358076998) (lf 1409359877)) (node (lf 1417261) (lf 1144001175226941470) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 9372081014206750490710) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789388489) (lf 9002758780282980319240) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472331) (lf 3506557) (lf 13758472331) (lf 13758472331)) (node (lf 64325255864357) (lf 1144031961552699432) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 747682759824424974) (lf 134704738771093) (lf 134704738771093)) (node (lf 1144046262788341934) (lf 891789697402585100) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5838725143) (lf 548928) (lf 5838725143) (lf 5838725143)) (node (lf 12416630964) (lf 112161863598126) (lf 12416630964) (lf 12416630964)) (node (lf 2056413) (lf 1130504672680280102) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 8781478922788425629716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1843359) (lf 7896017197248293535772) (lf 1843359) (lf 1843359)) (node (lf 14295867593) (lf 116553870327872) (lf 14295867593) (lf 14295867593)) (node (lf 843811) (lf 1071975466825269336) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 8707755005684329529380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1108015258624950352) (lf 1006706695)) (node (lf 1062952877763674252) (lf 9372026940224896368670) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028331806735) (lf 1130493675550572552) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 1044909887320621064) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 963856087936163868) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 7822230229749414133804) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 1130494775867523092) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584161873) (lf 6051207674188580175886) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870386419851398) (lf 131948912164899) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466539) (lf 138550143057966) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 891813891691561016) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 6125057705276382412822) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 1134992876326469660) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1135039055815114816) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852597349) (lf 1130537662861443182) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 9003056033251550101540) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 1008901980485435432) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226540220488) (lf 1130534357481406472) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 139104396091621) (lf 6124958620587021942796) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9530605704) (lf 10939383848) (lf 9530605704) (lf 9530605704)) (node (lf 93694038668630720082395158) (lf 112161729380396) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 8781397854696597929998) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 131953475846196) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 108859906195526) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443678942) (lf 8707691947592964833302) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1035927981531652258) (lf 9372080982320913285148) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852103) (lf 116561923440716) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449944167) (lf 5534689829625983565832) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 1107976775717748774) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 9076770962947600744504) (lf 1106053)) (node (lf 3825541129) (lf 819741997895434270) (lf 3825541129) (lf 3825541129)) (node (lf 1044953874296258696) (lf 9371909876321398472788) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908841) (lf 7969732104954111623176) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667114024) (lf 13690830888) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 12544200349672429731860) (lf 1062934733606715404) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69826438094895) (lf 738667310071709708) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 100067235512366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 90165322481691) (lf 123159866687700) (lf 123159866687700)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 10469310492) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 138550679928886) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 130852286480464) (lf 6510288977) (lf 6510288977)) (node (lf 3187075) (lf 8707610890496253411364) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3539279) (lf 9076861042636729712710) (lf 2483200005)) (node (lf 4094009357) (lf 112160789856286) (lf 4094009357) (lf 4094009357)) (node (lf 12249124504285802504204) (lf 138554572243056) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108541542600) (lf 7969822176946659196936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13758472325) (lf 3473791) (lf 13758472325) (lf 13758472325)) (node (lf 93089501971846011145191444) (lf 1135039055815114792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 1130512367651176462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584211053) (lf 8781541968785162420236) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832447049751) (lf 954873077803057219) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 1080959575597367342) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 137999850012710) (lf 2056415) (lf 2056415)) (node (lf 1144050111280234678) (lf 8560181044298291658772) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 319523) (lf 85767141982236) (lf 319523) (lf 319523)) (node (lf 14295834757) (lf 139646433083456) (lf 14295834757) (lf 14295834757)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 972867685371740196) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 9076861052532334362712) (lf 1543626759)) (node (lf 3154468903) (lf 783720896249823272) (lf 3154468903) (lf 3154468903)) (node (lf 100948774286038799349235726) (lf 1130504670667014152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 8560262102494514708488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 1134992876326379548) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 954857684640202796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 85222083919892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107241) (lf 7305649321597894688782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972877333) (lf 963886874261880899) (lf 5972877333) (lf 5972877333)) (node (lf 2056363) (lf 954862082686713908) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 972878684984377400) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 7969732112650693017622) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682161262724) (lf 116558702215196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 112163608428616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 6051162634893771505672) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 7305739406784581795878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 954862082686615592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 1130538755527983112) (lf 1728595) (lf 1728595)) (node (lf 139104396091565) (lf 7969633027961332547596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1144008871808450604) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1130512368188047382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329300533) (lf 8781478919489890746382) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302683) (lf 16912449603) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 100060793143350) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 1044943975603830854) (lf 6510338127) (lf 6510338127)) (node (lf 9408965512754617893054) (lf 8560181045397803286550) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751782949) (lf 900806791724859422) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 138552156323916) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 666607517010395144) (lf 7449927751) (lf 7449927751)) (node (lf 3178801) (lf 8707908129171172032550) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1044943972181082182) (lf 1138823)) (node (lf 89464347826474012186542088) (lf 100066161770526) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 13758980235) (lf 138552693194836) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 9002749773083725561864) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143932933) (lf 3309943) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282405043) (lf 131948912164904) (lf 12282405043) (lf 12282405043)) (node (lf 14564368595) (lf 1107970729880502284) (lf 14564368595) (lf 14564368595)) (node (lf 140203907735783) (lf 9076536751577721241612) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 810733704834072708) (lf 100066497396790) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 1080959575597252654) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 972867689868099620) (lf 761939) (lf 761939)) (node (lf 13798732086116386390102) (lf 8781388850795878055956) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 86441664369572064459407374) (lf 9297933718055750565916) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 13422362688) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095064) (lf 135250333057104) (lf 123709958095064) (lf 123709958095064)) (node (lf 3293443) (lf 7969822192339821985828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3260753) (lf 1098997064119550032) (lf 1122437)) (node (lf 130303739125925) (lf 8855392005370522796062) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906611405) (lf 85221278965768) (lf 15906611405) (lf 15906611405)) (node (lf 7449976939) (lf 9002839845076273135624) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3277185) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 1144052852273938472) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 1044920335231418382) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211025) (lf 1071933684510752780) (lf 7584211025) (lf 7584211025))) (node (node (lf 100615985488007) (lf 1135017065582231619) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 8855392014166615818286) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1130531060959739942) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 1062930883168305172) (lf 2056315) (lf 2056315))) (node (node (lf 1466531) (lf 10469507100) (lf 1466531) (lf 1466531)) (node (lf 15369609349) (lf 1135023662652096576) (lf 15369609349) (lf 15369609349)) (node (lf 1990887) (lf 1130537662458789992) (lf 1990887) (lf 1990887)) (node (lf 3260687) (lf 1098968476817162276) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 9076897092324469669996) (lf 4764917767)) (node (lf 7449468967) (lf 94563234840616) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 137997836746760) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630434348) (lf 9076770936559321677832) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11745353871) (lf 86866653634590) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 1135001672419377196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1130531059751780372) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175186152) (lf 8781388847497343172622) (lf 16175186152) (lf 16175186152))) (node (node (lf 3825377289) (lf 1135023662652096579) (lf 3825377289) (lf 3825377289)) (node (lf 4362575917) (lf 1144013269854847028) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1062950677531951160) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 6789149499130388987926) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88858040197222780681601030) (lf 117658213859356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118210990497927) (lf 8855401035659521736776) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 8559919828922833928200) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 8781478932684030279718) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3342697) (lf 4899282953) (lf 4899282953)) (node (lf 4362461229) (lf 1080963973643681832) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 698140415009931276) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 6124985642184786214924) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 1144008871808360492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8855401020266358947884) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 972859991139221526) (lf 5973401685) (lf 5973401685)) (node (lf 139104664576213) (lf 1044913185855504398) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 33537050976269) (lf 711654505716105244) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022027194524) (lf 1144014369366474806) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6376054815) (lf 1071965573368102982) (lf 6376054815) (lf 6376054815)) (node (lf 8523751521) (lf 1071939182068891670) (lf 8523751521) (lf 8523751521))) (node (node (lf 3825541159) (lf 6420241643651337650206) (lf 3825541159) (lf 3825541159)) (node (lf 57729796874249) (lf 14227767374) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8781316786604770230280) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 7969885253729721565240) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1107994367903793222) (lf 1335443)) (node (lf 15772000427) (lf 963857187447767070) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921869) (lf 9298239994716249522262) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282128667113555558440) (lf 7969741112153366380552) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 14227767336) (lf 16308953267) (lf 16308953267)) (node (lf 14832836821) (lf 738668406630473742) (lf 14832836821) (lf 14832836821)) (node (lf 140203773452463) (lf 7305739392490930634764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248516) (lf 117653516083264) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362543157) (lf 7896107279136445759534) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 1071946881670430756) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 828743700665794580) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 105014031999119) (lf 8855220867485170778140) (lf 105014031999119) (lf 105014031999119)) (node (lf 532537) (lf 1080976068271767616) (lf 532537) (lf 532537)) (node (lf 827459) (lf 1062968269717995608) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 9076626836764408348708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 1099005860212703312) (lf 11074183301)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139655) (lf 698139315229851656) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 8560181037701221892104) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 85766403784732) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 8855220876281263800364) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907527) (lf 1130534357884059662) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129722695761) (lf 8707908114877520871436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 819742003734659206) (lf 1135019264605519939) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 9371909855430677545006) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130534359494672422) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 8781623037976501747732) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 112160655638556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358554284164) (lf 1135024762163740736) (lf 125358554284164) (lf 125358554284164)) (node (lf 1990819) (lf 1099008061853302892) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 8781623046772594769956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 819750793317302312) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 1130531058946473992) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 8781713103371979554824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722761) (lf 1134993975838007326) (lf 9597722761) (lf 9597722761)) (node (lf 65424767508519) (lf 109962706092076) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1130534358286712852) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 7305658328797149446158) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261038683465875464) (lf 14362001475) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4094074909) (lf 12080234548) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 1130534360702631992) (lf 16980353237) (lf 16980353237)) (node (lf 8523800687) (lf 7305739397988488773654) (lf 8523800687) (lf 8523800687))) (node (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457260597382) (lf 138551887888456) (lf 126457260597382) (lf 126457260597382)) (node (lf 2007269) (lf 6789041405042750504968) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 972868784883367974) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109960357789828) (lf 3195245) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834159) (lf 109956397858856) (lf 7583834159) (lf 7583834159)) (node (lf 14430134419) (lf 828747552983023628) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 6051207673089068548108) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946329093) (lf 954858784151855150) (lf 1946329093) (lf 1946329093)) (node (lf 100617327796375) (lf 9298239971626505338924) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 1071941933532561430) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 8781695092272004923406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164998020038606860) (lf 7895918118056491204636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 112162400469046) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1107994370387132486) (lf 15101321431) (lf 15101321431)) (node (lf 8389533761) (lf 8707908120375079010326) (lf 8389533761) (lf 8389533761))) (node (node (lf 57728185999399) (lf 94568603549726) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512009) (lf 16107044942) (lf 13490512009) (lf 13490512009)) (node (lf 15638257831) (lf 675614716265152520) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 1044936275599687736) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 8560262128882793775160) (lf 548869)) (node (lf 31338833158153) (lf 95668115193886) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270217) (lf 8855401042256591503444) (lf 14564270217) (lf 14564270217)) (node (lf 16577781927) (lf 6789140484234552836104) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3309935) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474180087848) (lf 13422362664) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327135158293) (lf 972862741059141644) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856700463) (lf 6125057699778824273932) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7379517380278345973806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 828752501791981604) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513849524) (lf 8707538824106122330132) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8117414155484147122316) (lf 85766202261532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 138004279394384) (lf 17114587295) (lf 17114587295)) (node (lf 1729451533659799616) (lf 747687703466000420) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 8781695123058330501190) (lf 2483101701)) (node (lf 3020251173) (lf 109961766567966) (lf 3020251173) (lf 3020251173)) (node (lf 12249124497688531386380) (lf 131956428636256) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1080992019110461640) (lf 9076545756577952743432) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864341) (lf 1080987063388209192) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482325) (lf 1130494775464869902) (lf 16443482325) (lf 16443482325)) (node (lf 1144045712696983726) (lf 7969885229540465754124) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838921751) (lf 138546787147840) (lf 5838921751) (lf 5838921751)) (node (lf 12416630964) (lf 9371864819434403758126) (lf 12416630964) (lf 12416630964)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 135805189939383) (lf 9002839851673342902292) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1843357) (lf 9297969746852769595420) (lf 1843357) (lf 1843357)) (node (lf 15369609417) (lf 117653516173376) (lf 15369609417) (lf 15369609417)) (node (lf 942115) (lf 1130534362850115672) (lf 942115) (lf 942115)) (node (lf 3293449) (lf 8781541981979301953572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 8707908156658962727000) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 43435743043599) (lf 747682759421771784) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 1062924286098538504) (lf 1941613) (lf 1941613))) (node (node (lf 9961593097067773902854) (lf 1080949679992627228) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 828747553519894548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 925801) (lf 6789077437138304417806) (lf 925801) (lf 925801))) (node (node (lf 7896026205551422750854) (lf 639043) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 139649654702126) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1130512370469748792) (lf 6241820749) (lf 6241820749)) (node (lf 8389566573) (lf 6789140491931134230550) (lf 8389566573) (lf 8389566573))) (node (node (lf 810742502000967812) (lf 1144000075715428380) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834057990151) (lf 1144046255204073536) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258149) (lf 1108016360619688046) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 9076843009546522525732) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 1080959575597105192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078771788) (lf 1098963530357309448) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507057823949) (lf 6789041407241773760524) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 131948911853603) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 963864884029276204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 828747553654112278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 7305739393590442262542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 16107462768) (lf 237595) (lf 237595)) (node (lf 95509714830349899516968988) (lf 138550545711156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976408625308) (lf 138001997496390) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443678910) (lf 9076626829067826954262) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1035923583015338118) (lf 774706000279437342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 117661435084876) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986815079) (lf 6051198663690790535176) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 8560262118987189125158) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 8781695115361749106744) (lf 1138821)) (node (lf 7046897705) (lf 7527091324072197799966) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 8560027915313891016712) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 3162487) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135019264605519912) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1071941932861472780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 7969732107153134878732) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 95662746632238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374647496) (lf 90170356006948) (lf 119311374647496) (lf 119311374647496)) (node (lf 65428660084791) (lf 738671708118220820) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10551960965571011592206) (lf 1144000075715117084) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 139650191573046) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 138004682096720) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 9002758795676143108132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 1044953867785797712) (lf 9463472261)) (node (lf 7315234829) (lf 1080950779504345118) (lf 7315234829) (lf 7315234829)) (node (lf 15906480331) (lf 139654083887216) (lf 15906480331) (lf 15906480331)) (node (lf 131957033582792) (lf 8560117987306438590472) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11611119757) (lf 3506559) (lf 11611119757) (lf 11611119757)) (node (lf 93091568025198314593337364) (lf 1144046255204073512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 85221681266702) (lf 1761367) (lf 1761367)) (node (lf 7584211049) (lf 972854491232206860) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615985488019) (lf 963880277192015939) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007679) (lf 11677581358) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 972868789379727398) (lf 1826971) (lf 1826971)) (node (lf 1112522164304265398) (lf 8707754996888236507156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351843) (lf 954848888547180572) (lf 1351843) (lf 1351843)) (node (lf 15369576581) (lf 963886874261880896) (lf 15369576581) (lf 15369576581)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 1044925280483409956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 8781713156148537688168) (lf 2617368583)) (node (lf 3154468879) (lf 810742494416699432) (lf 3154468879) (lf 3154468879)) (node (lf 100949364644900102929465358) (lf 891797947497889800) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 8707836055084459556872) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222795) (lf 1144000075715338268) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 963864884029161516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 137998642053140) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507124990184) (lf 738668409583337486) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3825393673) (lf 1080980466318344259) (lf 3825393673) (lf 3825393673)) (node (lf 2056347) (lf 963869282075672628) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 1130522266074546232) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 8560027923010472411158) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412526040113556504708) (lf 9298113862040845713436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 963880277192065096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 6124949611188743929864) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 828753596270444582) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 12080021544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 132507057627309) (lf 8559928838321111941132) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 1080958479508570156) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8855392013067104190508) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 85222218137622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 891790796914212878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269907) (lf 17046986878) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 963870381587300406) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1130531063107223622) (lf 8523620447) (lf 8523620447)) (node (lf 8523849841) (lf 972859988790345750) (lf 8523849841) (lf 8523849841))) (node (node (lf 31338833174565) (lf 918821190502776862) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 139651667968076) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 7969660047360073564168) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 9076843010646034153510) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1062958370958999622) (lf 1204359)) (node (lf 3154485291) (lf 918821190502973470) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 139652204838996) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040712) (lf 6789149491433807593480) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 3342711) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 639016) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 1130538755796418572) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192058031) (lf 7305658327697637818380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954848892909928580) (lf 12214362166) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 11677466670) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1044925283906158628) (lf 761931) (lf 761931)) (node (lf 13798732086116386390070) (lf 747678907372978196) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10671546511) (lf 783712101364776988) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 1144024264971190336) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 138005219033168) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 8560118002699601379364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3293521) (lf 1108004263508508752) (lf 10000375941)) (node (lf 130303739125901) (lf 116558836432926) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832738445) (lf 129752774959212) (lf 14832738445) (lf 14832738445)) (node (lf 7315742795) (lf 9076626821371245559816) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093893) (lf 3342721) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 783720897457799212) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 1130531059349127182) (lf 65426915254295) (lf 65426915254295)) (node (lf 925807) (lf 1107962482066587660) (lf 925807) (lf 925807))) (node (node (lf 118208171532423) (lf 1144024264971190339) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 116559910174766) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1062940781927301158) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 1098959680724140052) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1134992876326354972) (lf 1351717) (lf 1351717)) (node (lf 125358554317000) (lf 1144030862041055296) (lf 125358554317000) (lf 125358554317000)) (node (lf 1892515) (lf 1108013062084804712) (lf 1892515) (lf 1892515)) (node (lf 3326223) (lf 1107975676206120996) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 7449468943) (lf 963864884028997672) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 972862740790706184) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623227781164) (lf 8707908112678497615880) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 96217938911371) (lf 954849988058832926) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 1144008871808335916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1062934734143586324) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175169768) (lf 9002749776382260445198) (lf 16175169768) (lf 16175169768))) (node (node (lf 5972860937) (lf 1144030862041055299) (lf 5972860937) (lf 5972860937)) (node (lf 4362575901) (lf 7822338320538517733428) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 1062950675384467512) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 7305658333195195957270) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88859811084653856798556166) (lf 9298122869240100470812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007083520135) (lf 117661166649416) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443613413) (lf 8707493781512778776584) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 891803991053746214) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205152082650513412) (lf 3457387) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583686701) (lf 12214255656) (lf 7583686701) (lf 7583686701)) (node (lf 16309199059) (lf 738675560435449868) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 7305577262904345001996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 900815593925050414) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1044920335768289302) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 1071934784022380558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478020865789331144716) (lf 6641539521041959993372) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 8855337975369133785142) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1130534361642156102) (lf 8523604047) (lf 8523604047)) (node (lf 8523751489) (lf 1107967979624726550) (lf 8523751489) (lf 8523751489))) (node (node (lf 2751782921) (lf 774706001621647390) (lf 2751782921) (lf 2751782921)) (node (lf 57730333745161) (lf 1080981565829988430) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 6124994647185017716744) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 8560181064089500958776) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 729663413244969092) (lf 3375437) (lf 8560262136579375169606) (lf 729663413244969092)) (node (lf 11745452171) (lf 1080950779504230430) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140365) (lf 9372026971011221946454) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282160193960348811304) (lf 8560036922513145774088) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9887797121271134789636) (lf 3375485) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8929043885775664726162) (lf 1135023662652096552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 738675560569667598) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788374758) (lf 828739302619283468) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1237015) (lf 123156241842240) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 109962840309806) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 1098968479434702884) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 7969822183543728963604) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140077751713934) (lf 95667980976156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 13690830912) (lf 581699) (lf 581699)) (node (lf 827427) (lf 1062968267570511960) (lf 827427) (lf 827427)) (node (lf 3383707) (lf 891802891542118436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3424597) (lf 1108013059601662032) (lf 1220741)) (node (lf 846771849111306380) (lf 9371909846634584522782) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232238784583) (lf 1130484879457419272) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906726059) (lf 8707754990291166740488) (lf 15906726059) (lf 15906726059))) (node (node (lf 43433863536651) (lf 900805692213452828) (lf 43433863536651) (lf 43433863536651)) (node (lf 103916265447573) (lf 95669054717996) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1107970730014720014) (lf 52232641372183) (lf 52232641372183)) (node (lf 7584194665) (lf 9076861010750892507148) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 1144026463994478659) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 123156980039726) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130537658029604902) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 8707908119275567382548) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 963856087936253980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358554316932) (lf 1144031961552699456) (lf 125358554316932) (lf 125358554316932)) (node (lf 1089999768121016482) (lf 1130537662727225452) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3490073) (lf 9076770951952484466724) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 105015105872015) (lf 900815587817930792) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 1062934733338279944) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127639757) (lf 9003074032256896827400) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171597) (lf 1144001175226966046) (lf 1171597) (lf 1171597)) (node (lf 30239992635415) (lf 918828887218683948) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 1130538756333289492) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 747675608838094862) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056277933637652) (lf 1135024762163740739) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8389107765) (lf 7896161325630509187124) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 1098979474550980664) (lf 14832803997) (lf 14832803997)) (node (lf 8523800639) (lf 828744800177422358) (lf 8523800639) (lf 8523800639))) (node (node (lf 127005875364007) (lf 9372026939125384740892) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789254) (lf 139651399532616) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443547813) (lf 7969633025762309292040) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1044926379995037734) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 4362444841) (lf 954873077803057192) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 1130504670935449612) (lf 16309182611) (lf 16309182611)) (node (lf 9298226494919463764140) (lf 6789077436038792790028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3557007381) (lf 11678277678) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 1130534358420930582) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 9076861011850404134926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663780156267462668) (lf 8855148809891132719132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 12214452278) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743)) (node (lf 8389402689) (lf 9076843001849941131286) (lf 8389402689) (lf 8389402689))) (node (node (lf 57727112241161) (lf 783713200876404766) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906183) (lf 1135039055815114830) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527)) (node (lf 3277113) (lf 1062950674377605176) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p34608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x451c1e791bd03b2075c25784bf0db21b7416f82e104a6093412a87310b523ed43ad8637089e20ac3a3888b0de21e144038353066147062fa81ad00960e7c26e91c105f605040a180e701d63c3c0128077224e1e8c3d3889d10b21e3c3f3800b03ae02fc0cb8ecea38317d40d6804b1f26470416c81d90fc2226c3d0807702aa00848c38f0f0302128c88451c19f2613740aa814301d63c3a8dfc25303ad46f61cf81ad0bea07641e782d9095e1cba8d8cfad235e46c48ddc1511e9546c68d88f87236a46e617d8328a36f092c06d51b38bea06b41cf87a30f521e9c44e880f10b2219c40e87e7079e075c257824b23661cba8dacf9f0bea06b47d6804b1f6e46a440d881310b2226c3f387a103b201dc16c82e302ae00848c38f4b1e1e060407590a12212050c0cd849b09c946ce2dc86d90d4216a431a8fb2a3633eb47cf81b10bfa46bc87381e91e960be425a84eb154546be7d691ad82b63e4a8d5c181006e44228d4c39f0be212cc1e751a7801a177425083bca34b06048d1c00d002e46862518116a33f003400b84a5058e046a8cec8590fcd1cce2ff8733233716e4353519989ae134c29d5197800a1872003c85910e50016889886a8003019c7c380691f3e17d40308ecf00060004002800704a645dc0eb81890fd2203c40e83cf095e12cc0a082fb1f6d465612a81d6a3273b3c8c8c197028113b61fe911e89d713ac29484eca15301ac854518f88ea13a28c6c6dd0bba16fa8c5c5dd094244828c4c2e322d5461e01380231d1946162f884c1079d460e0cd915ca19b179c389876f0ee6187c8668322a30321643d3430f80b601f2186c30d067a0c3a8bfc5d10c5945f60268081001545ae0d6916a8c231aa444a87e7035a166c308871503ae1d6c8bdc24b0d4545e60d682dd03fa0764896861ea2ef06b412981d7018a45d63f2917391221eca8b8c4db07bd45be008800d027945b6006813ea2d717ac02981d885af01941ee42d385ae0cd4169508f80d6423a8b4c4d907b10516292851f07221da20a0c145002e05028b3c32116a5459607581148e171bbc4e647078e1616bc38351638bd218728b0c49b0a75457e1c68306a2bb03ac09f4231901e21d20dec1ab005608c40de515b8c7619fa396c72d0b6a1cc28acc60703d5455e2a98555077d202e198881110151ff644c87fca2ab0bec273515388ee1b9a8a8c815229f2274446514d856a04528a5c1b30436007a893c04b224d452616e81d8a28f17d48a2c39f0799450e1cf8057079d450614a8350a27f00fc08b513d8362180c2df513b8d4a1e8289cc0f309a6120289bc60300ba079a89ac0770fb71f6c44e87a2a26721bc3f8c8910fe144c630d912f83ae44b6352886a906f216441b512b91361fb2894d113105d449e1cf83cd224b01dc409889b0f41448e1fa83e718a120fe44c883ea243101c88fc035077944762df87410dc614ea88dc4050c4d44662fb8628a22f0e7c1e451158fb2444e44d8812a22306ac0de510f84ce1a82886c7410dbe14ea885c6ff0ea944260758116a20f10442a084248ed7161c1cb876aa20b1cfc2c187250ed1440e84482f904dd44060b483830246064287fc169070e030c0c950fd8df61bd42df442d8c7643da213c4270a2e10b287dc4c721f31e643e847578ac21d5a87bc73d0eaa1d5c36e85d70b7d046608c8011023943d60d780330bbe0b140e650f3807e0ee2878c00b0f231e443c750ef8c821062876c06921d91ef644c87bca1db138c30283e0a1d70e543b650e98ba60eda315c5d50c55439e0d882f703d1439635985e50c3d438e2e381bca1c30e4484444a7894a143224cc499094e14ea86fc7190b36187286ec29d06a1436e2ad843aa1b30a5418450d7807e4356255811aa1a7136c1f050d1803604fa867c0eb02851db639f876ca19b21c444287fea19706bc020801ea19311d429d50c787f642da862c5d9086a0efa861c219047d220644d8880997732f465d853aa18342ec43650bf8bc201041dd50bd8c020f8285dc89d0fb542e636e872ea16f17ec1ee50b581da0d42046c1710119212e442884aa13f180430482688f9b427c3e650b3889a42c63cd87d2a15f1cfc3b550ad8c761a7a855c73f03d6180c303876ca15318241ee50a78c0e07a2852c1b103d5428e37285bea14303ac09e509f9156216a084c10f0212007a84ec21904d9426e30483e08f5b22443d648279156209a43fc89110fd426636e8702a12f224445950958aae424e1b690918e7a1d5a847c60903d1423642d88439156210a423c7c310b91e6e3cd882a8f331e64423508b8fee22643e250898e7e1d9a843c5ff0d3d421610c82688c6317e4313462f8c5e16ac31850838b6a16e434f50818b5616b434f48a58f3a2292395c5ff0e5541fe188834504e141f60d981b506a141ee10c8244a0f302ec1385077882a14ea83ac73d06e219dc3ac47c391461f0a839c369047d1fd645187f4a0e311bc263506f852a41b610c836906a141ae0b3855102f51e7e3cf8843098d41a62ee83bc90cb1f64352c89b0fc11a8e35185b30d491e363c688650b51419e075801ea0cb11d425648a191462282831c8ab0f99418645787d590c61f52454c8ab1151417e1b48240a0bb15b42b88a308f3b1e743e4505b82d215c41be8190a0b341645f4845317f9416622d846117c1415e322834b0a75) (ReplayFast.packedGroup 6 0x7942d786290d323ecc3b5844914211bb63768f9300b63d2c8e281531f59471602e805b08163e1c7c98f4b05b647fa376cf931f3e382c8f08f93008600348e280671f0e055478785f503f606b431b80770dda1e9c7db885909ba1f9c25191cb2212143416c81a3028147168e28f4aa43b173c31d86cd0cf9486e2f68449228948662dc86a0a42f0b6c8e552158362423a8fec71923fa1fa28dec05723790b861708e0b1f5e1024909c03500f948462578140a41f08bc7d8520d8bea015c0d6839f0102094c8be87970f2a1e3c4078859113a20743f387b1079e076c09680c48e2f472c8a482d90e2e3eda905c5f500ae0e7c3f4880f103a0f3c25792098946143a903c0c9240b45cc40b52038b5a1a82900c5f90c5147fe7c38f9301c23b3c0fa825314e2297c8af838d23f70d1413351f581c23b3a8f7c1d7051644ae89587e0a3d30cdc13351e3881247da8efc2db03b1200601d8800a3bb206c8fd8718a3b30afc19551d389ba0bec0a051c9858e129438442b5857e0ad41a851bda35246d688d91488337154c0cd8594a29306b48a451b1895e1cb28b8c5fb22e1127e2c9849f0a2545c61ff9170a35f16dc00f519d873e0b8c8c291cb2237467440d48b78b9e00ec1fd880188720eea3b3c437086214ea38bc4dd028512fe2c8851085c33ebc17084bf23ea12fc2e085fd0c5a08347c990e71e9610148f846ed80920b740ec87e111361e848f180768b3b012c8d444bf8b3e165c25f859d23623eb438b86ed097e16748d88fad0bf61d9c8d647858dc20d42376c597097e16748d88fad0b3e1bb438bcf870092474a376c59d0bf606c48e4859d236247822cec59f0b2e3e7c025859d0bfa17dc2fc8f871f6646d431b80770f4e21643f391948b3b3e7c25f86ed0b3a46d47c38767235d167602584bf0c6e01dc2ce88011f0d16767db804b0b3a18dc03b87a9101e20748c28f4b21ce3e4c0d887a710b21fcc44b8597224e12fc2e0859b22361b348ef8fb304961a340f582d90e2d1bb67cf86ed1f5a1e148ec8f929003167c2cb87a710b21f9c0eb824b04aa3ecc36691da8f0b4784376c04b097e17042cf859d0b2e18dc89380770f521e9c4078859103a22dc3f388010fe60f3c25786ed1f0e075c8f4911a8ddb06c48e481b10b8246f47da911b0d521b341ce91df1f66092c34681eb0f0a0b643768322a37b1b748ee872e897f431c7d885c91f6a17046878f9f237a16d42fe85f91f0e46d420284a1097e0ef487487030e123c3c01d856106da061c4dd810117a546f60258fb10b923ed42ce859723de3eb48ea87a9101e20748d48fb70dba46f28eac07702b605440ab8021230e3e4c7a58f0f03020b1c8b251bd8b3a165c3d487a7101e216440e87e7079e46f425784b523aa3e1a8f7c04b0c6e101425080770f52203c40e83cf095e143a170cfaf23de0b828fec80f112d219e44e88670b5147ee42c8894a3f317ec1fd91f78ba618b2443c81b0d1e216444351ef841a3e4c8f791f583ee3e1a8f9c4ab058e1c228f7c5fd21ce3d2c8f791f182a23eb28f7c1491e1e47b625185d3097d0b867d790c705c1474e8e987a710b21f9c0eb91e9049617ec12a91db1f651d9e7db85cf1a2606c40f4862905e21b343b351498be645228f5c63b0cf947267c9868b85f207a2170c2e11f5e47243458f86a3d31b3412a8fb2a3b718ec350468b9f3e476c7c9868b0c6e3eb48da91d986520bec8dd468b8bea06b4025839f00ee449c3d187a90f4e2274407885910ce20743f383cf2396075c12591d91f6e1c3c2d486330d163ecc8f3c6cd23cb17dc35051d98bea06b40eb824b073e47628edcf9f23b6478e31b91e0a3b717d40d6804b073e01dc89387a30f521e9c44e880f10b2219c40e87e72396075c16e824b23b547267d785fd03620b842e78d1323923e4c0f4862905f20bc43668fb70ecf1d9c7d9875d156547268e491e182b63eb28e4cfaf0bfa06c41708f9f0096173c31b80770f4e21643f991c905b207ac125911b23bf1aa440351c99f3e012c31b80770f52203c40e839f239247742028b78a3bb0c140a78f4aa3b73edc8ecc5f9237a16e436c85a90d163ecc8ebc6cd0d41475639783051e950b867d790c705c1474e2fd8d131a1e01dc0a881570042461c7a58f0f07f6174c1de83bb07be11d4254843109c214ea8e8c7c30f9d473e1108350a39b06b42f982e303b146c62fd83ff07b90b867d88faf1f3e0b848d844bf807e12fa8e5c1ad0bea0762415c5fd21cd0b86025863700ee1ea4407881d073e0b847c3882b23933edc2f89185079e3d2c25785fd21ce3e4c8e3c1551e1e457425181a50a1920ae1708f87009618dc03b87a710b21fcc4158f4b23820be48e2c14f1f25470e451885d0b1d47062fe91b3836207a2415c5fd0362439c1828f9303d6092c3608807873a0a2a170c04b0c6e01dc3d388590fce1ea4407881d073e06b42fa82e11f6e46140ec8f4b05b2201a31bc021004a18da403cfb70bea06b41cf8d130f461ea43d3889d101e2164433881d0fce0f3c0ec81d7095e1c3c12581410b5218cc31a8fb30bee1a9c1cb85870ed10b862fa81ad009647047a587310f4e0b8442c82d90fce0762398c0770292008431bcf0f0946174c25fc40507790b862fc85f5035a0e7c6888d0d0f461ea43d391b3113a203c42c86a910ce223440e88b70fce)) (q (ReplayFast.packedGroup 6 0x52478784a3007e144c1de81a70b56468c1ee52339c16470c1f180071f5a482478781491e9648be03483daa45b000403580651f0e45ac76751f3a1520c328dac049236a06c47c351c39f5a001c705800104220fe454351b58092011c7c38f4b211f0bdc847516b8bd646fa24fc06507c1001e0038fac864f470c41e40079c163e7c025800107de17a41cf8211000e3e1c24f8f9322d612bc1e7881b1026216444d87e710e61e848e582d9064e1a2c7da82c724623c3a8b5cf9f0002382c1f785e9042245ac7878025236a471e363861ea36b012c00083ef245945ae8b58f4b093e3e4c0038f871f3e382c025800107de17a410880eb094600fc08d82c71f6a17148b1886b11361f848e591bf05b23b3c0308142a2d7127c7c980071f0e3e7c705804b00020fbc2f48211233a3edc0a48f0f230e3ed42e286c70c362a8c435812711361f848b551878dba17748f9449f800e3e1c7058f9f009600041f785e9073e08440a78f4b093e13742578fb7236a0f3a24fce0b029e3d2c0aa8f0f01d6128c01f8117034e1432003c49f1f26001c7a58faf85ee0ca2003c0011f3e17a41cf8e0b07de012c00384af079e204c44d87a110362164439849f1f2608440a48f0f1f5e141c01f8077230e060408e82c71f6a1a2e2e2916283d7181c3454007893e3e4c7cf8e0b000e07ac7a54007893e3e4c7cf8e0b009600041f7821102923c3c251803f000d127e0d88f9f1c16012c00083ef0bd20e7c10891c7095e0f3c409889b029e05543d08f4b1e1e019c24f85072356461c03b51c79c16053c7a58067238d489616c81e8a3331b1c00050d38c7a14ea3d7c60921a507ae8cc804b00020fbc17b80670362344c68781430282006c00880eb01e2062478792330f521e840cc8197101e226c767881d0f5e486c7d9860303d6092c12e80c506a202047468325030a41b405c81a5074a14328ccc04b00020fbc2f4839f05ee019c0d8922f095e0f3c409889b0f4248cc787849f81d6012c6898d0f093e46649128021230e021c00f5233809600041f782112463009403b522f8a2206940a0522d842221cc915c8590f4e01da914c06b2135001e00085e9073e14342c985910d8e48a47db91851036001c30f5229800218346898d0f0c0e0be439790b90b5e1b8c7da83bf0a7610bc7d886d70ea2489e3a38c2c9f5f00047cf83ef0bd20e7c1089209095e0f3c40d885910e6489c0109187094643cc1de84390b823ebc7d8522780023e7c2f4839f07de12bc1e7881311361e841088076a44b00042f4839f07de084490484af224a0f3a118c7a90462186a8b8c2310f513ebe35f861a8f671e9c14488590fe51cc603491708ddb156c25644bf80be0f72000c0010ba63eba000c0011f5e17ec376449d80d60f72000c49d00863e7c1cf8faf0002382c02d805d00b23d2c7c38ecf035a17d425f85f70bf23ecc7db8259089213041718730897f000470591e31f5d000624e8043001a3e7c00083e31f5e344c68783ed1f5a174c8f683bb077a3c3c2ad8495244a178c2fe85f71f0e3ecc0d681f704aa05240eb8f4b0fca01844488ecf0f66112406480811d1a10c425f520fa41e3a3243ec89d10f91cc60ed911b07a112767cf800107c61cc424e8fad07da484c705520b91361eba441c8911105127600083e32426127226bc7470cad12767058faf000247b478792250bfa3e1c0fb81491e96178c02581ad0bee3ecc12a81d70fca22443d985d307c6482c01d8e8d093a06240cb8ecf0102031224ec00107c6382c7d785d3244a17f47c385f71f6647b478785f91f6e07dc0a48f4b241600442d98d131a1e45bc09f82f309ae134c3b6849d21d2144c2c984bf085e1adc3ae86d3155d1276007849d0766106425f520b83ee344c68783bb077a156c24a84bf085e3ec4356920aa44b3ebc00083e323ed488e20d809aa41717d40258d131a1e0eec1de855b092a12fc218842f1d1a3ec4117920b1d9e094c8df9221a2560a22905c19724161f8444d87ed0116487e06d920d84960a2225fd199097e14ea905c5f523ff06b48e581d705b2092c09e801b01b547be0d691ee8e631cc47cf51f1806201f2444c68f0fd2203c4444803832e04fa38bc0570e2d1cc63988f871f2607d402b800107c63ebc31785d30d5218b42fb85f91f663edc12a91490fc2226c3f688068e633ebc2e98faf0bfa1bb600083e30c5918de455880306610b862518f0e80033ebc170800100ca3b3c02f8e0b00d23d2c0358f87008647c41ff85fb03ee1cc43d388590fce46fc2f991691f6d00061708faf1f3e1bb4000805d1f0e016476782530086016c7a585f5035a0e7c31b8fad096a0f3c40d88590fce076c1718fb723bb17e48f1463780ba3e1c02c8ecf04a6010c02d8f4b0bea06b420580e31d1a18dc787920b03b60b641944a118b82128c890463781d200a490640019f5e0b847cf8a111f0e17d470586ed23ba0184767804303ee46fc3f0889b0f4201dc31b80011f5946fe0d681f7237d478609383cea3bb382c7a581511f5a18dc5088f9f1f0e010c0fb91c580ee17d41cf87a90f4e203c42c881d0fce0f3c09391caa33f1b743944a119c16019c7a591f100c63b3c0338f4b0dda3e7c021801902923c3c8cf8a1106523ed41cf82d905f23edc2f891850db64772508c5fd1a2612bc09384c1024a3edc17c872f0e5a) (ReplayFast.packedGroup 6 0x71a0cfc16d033d1d6639e8758911b019c853482b80ce20aa409c39122091dae39f876a9003158483a47ff80a2015c76441a3868a0cfc184400180023e7c0d1805110011f860d8814101aa078a1e4c5e9073e465c1e4478788ea1392000c00700020ff43c347918c121ffa000c00707fa3e1c003879100b600041ed83dd09be13842d586011f6607e43f08801a1be3b3a3ffc05b07b91f8600380010bd606b46878d13009e09640eb87e111361fb401a84ed0776156c29d8431085e1acc90782888493033400f41d98bd606b489681d88487090c19b82488f23001c7a58791009a47d23c8c00703460ff43c847c987fa0f723c8c1a3000e1e3e02f92128b4f21b4435889d11361e3c447800b0b4e1c623c3c609097e001a38bc1f922611c5630083dc860718ec33c42e1860606660cc813c834700047cf82e11f5a0fac0d185e90e2e0b847d681a3000207e438a8f4b1f3e0fac0d685e9073e464a38bc89b10d646ea38ac0011f3e0b847d683eb034605340a9870b233a3c3c7c985c51f6e461c7da42e18e2e0b8478743cd8bb22002170c71507c6001c0008f9f006a1e1c0d181f923163ed4170923f035a17a41cf80e301c23a3476780290102094c8bb81d703121f8c8e9889d1f6e1e3c36d800b01f60f323c3c1a3000207e40d68f9f0bd20e7c0038f4b01d203840718ecf1d1a094c01481d722fa1e443f14717834600040fc80071f3e1c5401a83e3247e06b42f4860d09460ef42d585ad0bb23ec435f861910d6226c3f081d7049609547d986d70d411c56003923f034606b40008f9f0bd207e48e191628e1706b42f4839f22c621ac44d87e1102647840ec44e3871a41ba170cf93247e068c0e880011f3e17a4003870b07c600d427191b51f623d2c2ec814b05c20ef2385c1a31f3e001c38b8f0f029646d47a543cd80521eac44686f30906040491183b88347068c1f180071f0e0a9e02e921283d31f2419888631011068e7c382a71e1e068c0f4881b10b221cc44a83cd000e00047cf92391f6e3eb425985e9000e01740d880010d8e1c5430b8fb30b36180c9128718879b07a440d885910e600047cf85e9142248b2191c05d036244dc301825d04c2477a0d1cf0f1f3e3e4c0d18fad02a63d2c07592371036216443991c70001068e7c98f0f1422001c02e80011f3e17a41cf8d131a1e3444686820f22c621ac437887111362244442881311661ffc1e783cd095e15cc8b08fb70c0e46648668f4b0972049c09291690b1216442c9839d0f120c8c3c3835f0eb61ca436e86e31f6a14ec3a4840f0a3a213445587c102f6128c377870b034628da8b4c4a30a1945860008f9f0bd20e7c508820f22c621ac44d8813079e12bc43888850ffe001c018805d230a3d2c075814305b20e7419182a10946046a866c0eb24690a9e0038f8700ba06c40008f9f0bd20a9c91c8fb703d2206c42c8873112a43347d684b3235a45a2866c001247e48b20f4c00724723edc02e81b100023e7c2f4839f079e46142578f4b05ee07a40f1860322c23eca153c00700ba3e4c0a58f4b214e3e4c7db81591f5a48fc0008f9f0bd20e7c003820f22c648ec435886f0b12226c448881311660e7436383cf0f121e1c86682a7247948fe00380010b8a48f68c58fb4a47700047cf85e9073e001c8b1886b1136204c1e784af080e144291cc05d03d51fa640787e8a38f17a410791c6a46f001c02e800107d617a41cf83cf235212bc7db9235860a050a271c0011f0e3e4c0fe80070d7e18648da886b1e96226c3f084e2a467105421d522da332185a8efc1e923ab0bb41a847179422001c00085e903fa1874435889b0fc2138c7a5805b01d61c5a508ca11000d44be0fc81ad21ca095489751c390d6226c3f081d704a647d28ddc1f9238d44c60d682550d6644c28dac035080e0c3a8c9c7e1102607640eb83cf05b2094c2579192a35b0bdc0a68f4aa2d307a43018fb30e2b1abc3ae86170b361c528b0c24b0282062406a8ecf2436112440b9173019545260fe9149225b44b430e50a783620c148535159800a186a86fc0e1000d423e38c859b0c2d382e12581410312032a541c2f90651225e0d882f90c0e079208ec2bf030604720f5c1b103d521d63578618907b18148b447a9914620f23d3c39f24691a2e25491608c2306b40ec44e3835a17ac8ef419b80ce06c41829158800f382c0008211000e0fdc0cd84af0d163e7c8d691b515063e1c2f581511e9601a42718fb70c22055c78787a705b242840c481971d9e45dc00180768f4f17ac0d681d90fd2203c43a889721bd184600085eb04221ea43d3880f10b221d430e861f21ca18447d94a83a11e46ea345c00107ee08441cf85e900960f3c40d881310b2226c43987a10d1647547da4a7f830204520cdc0011c16001c1fb8211033629fc8da81511e96423c7c385eb15061fa4407887502ae3c3c075861d0b8a3ed416390d6a11f06c48474a83800217ac108922d24660f8253fc19b0002382c00383f71f26053c7a58069238601a400090ed1f6e179c84d8f8722f21acc85e8fb283370004705800709e218347cf840d235a000410883f7150212cc7db84b51e960bec278814109f213d4541819b14fd48d625a83cea35b382c8d68006a46718243008f871f6646560d69194a387012484d8f86800f001c7d68e0b23860f8c91984db1e96))) (q (q (ReplayFast.packedGroup 6 0x52c7c491ed1e11032e41c800108860c3c0058d13103a1fa473e80cb179e17d4028812d03b539f6689881722e601442218253019202040718e7c9073000418788a322d63d240718e8b010220e2451c00b061e228c7628ec91da607e48bb8ecd15020f4425a81a50a223b42746c61122360f3a5eac4a30779228e005830f000245dc74680e317aa110c7d18f851d1644c42f58081150204944514bd59d1a013453e91311e263e2c74385e901021b248a2881722e620cc06380c908ca0494139841b08422f5456d80351f1a19a41dd4f13809a47d468980cb103a048c3f481db84a6076a767c4650c36106c8ef4e8d9e92110c82b44678d8a18821e8ca81024a27b216dc25303ad002e00582db054e3b2216dc30f00163b14746800100a60b6c8b58ecd0bea174c83a841b23c2144431791e31db2162435485f709823eb41e8912908cd0b6e3c7910280170a9c746830f00160b6c1958329052a462c2e991ed23c20b543dbc33306210b6e0008e8d22ee002c18780e31e263b3c0008e8d22ee002c18780e31e261edc0008443073e47b40d6804d04a60b6c7448f0b010203a4014919d01910b6e0fa82da8f6f013407180011f0a3a2c12986cb010214442c490a70f6e45f486fc5f723c51ede3db80c8a14f106c83a4f139e923d1473e844300a241d412986cb0102106c064920b105e3c4c2335075806a3f162e983ba9d9f3e0c8f6814b1e110b6e000830f1d9e013416d82530d960e7483a4ecf9e923d1c7a28051214d002e8bb8e8d061e00048a3804d22d206b48fa8fc501c6454c898808104a60e7c22180c922e6205c3f283d103b604ac005802924123b3a7e2d1f500023a348c58fc5061e451c02680e322a6020412990df03ae116422186a51f4621ac89751f58bd617d47d151699f0a0f9c7c54fc59f8a0f9c7d451539d220f9c74550df84a63e7a746c001054e3a3486f8ed122d60f947664fbf80ba01f2746c001061e45dc74691530ba6013407191690102478441c83e508863e247df85f504a61304064920507a120e62e991e1009a3e1412988391f560b8c0ed87e522e603248be91ef8bee18b28f0c5f90c5920e62f1862c8f6f119c3db8838a3bf17041dd51cb8bd21b248a28005800a18828e3c4c11f7d3d4e7a684b31ea5415e7a2804f1e923d3c0fc9056a3872c1c0968b1c96132ca40968b08a37f14a42ca51bb8bf2467a8d6c29b01e93e1e7c38f9703f23e0a8ced1730015466625a84b71f55465e43586218c42165c30f51939cfa12d4747518581d200a404090f083b317140ec517d888a110c7d35179895641a28bbc05f07b545d65138bd7025a2de28b5c05f115545a674583e51d1d458e2c3819ea2c315fc2ca51539e9a0f947a4514d882a02328a4cd091a1614ea8a3cf4f07ce3d2283fc38d20fd44de3ca87e6861f00d418750cd8ffe3b2486688950bea205c40e88330fd2119413d81da9f6b3ed47c840cb80a2344c40b917304a6032a898cfa303f23e12897c5c50c3144b620d8464a217438c44a51078bd24512882c04f04a617ac0eb43df8c020f7a881ced307ce3b3287fc5e90d924514871d12908d1437e76883f11da5433644a90aba2363432853c6cb0bea094c1ce91eea0eb0a2c89581d4a0df110c12980810bea3e7a82bc5f504a63e4e7c988949f6f17641dd4fb5841e3e8a050c0a1003d3ece68985f504a63e4a7d8c5f721593eb622184411da93e7e064917503ad3a367468fa107ce3ee27c9c81d0fd2075a7c3c20f03ea3e2a7a5c60303cd3c4e2c485109e1f1b247d14ecf9e260f9c7864e8d87e20f947d148b58c120f7a455c5fb07bd1f8603387e09147013c8bb489d8bd645e244dc39122051c5e2f58716913317ac89748938bd64522448c1b12155222e3a19056910b01148b5487b809246fa43cc057233921de1cf918490d3015c90b486381da453242cc1ab21c5204639e910a901f114c883417b82ce05ea0c6c1690319064e0b481928e9b1cdc3a641c1835607020ddc1ab037506fe0d581be82fb059c0be417f82ce05fa0bbc16702ed05e60b38178832b05a40ca419182d206420c7c169031d076e0d681da83ab06b40ea43cf873e0f3a0ebc1ad03ad1d8639c876087970e7c1e543d1873e0f423ebc8110fad1f2e40887ca9013218c40447bf90c61efa3cbc80f0f2d1ede40787b68f2b21643ca481b90b2206a428c88b10a1208e44588228fef22643fb4805914620123c9c8a30f2520864518820901b22ac40647f991561fe242bc88511692156442889286cf22441b34833912220ca3d5c89d0f551e2e44d878a8c7321ec31c485390f218e2428c8770c7116a643485a88a3b215c28e484f90a21472426c8530a392036426851c9013215428e4805909e14721b3c80d06cd0cc640483308f272014198400b8f26002a3c5c78b00151e563ca800a8f2f1e5c0054d138bea015c22191449a2318041ec4d0f80a2486a686c057239516761f6859c942306c489b48b38e82454a0dec5cb0379225602b91468eaf1cf43ab488f8af243fa315c5fd0c5503d60b780f48dcf1d0437342238366088a3b2c73f0ec91da639f876883cf06c40f341e5836207920c3c16b030d073e0d781ce839b06bc0e641c9835e07220e5c1af0395078e0d881e28c8b1d0c32247558e7a1d523a9c73d0ea51d4639e8750853f06d414f41c7835e) (ReplayFast.packedGroup 6 0xf26221904481970f241fe80ca9d9f0a24766d1330c413b0628f84e89d2b16ac1ee40cb8792017c0658fc91d2700cc03e47918c021b423c7c36920f50f26071879101963f24019878f039a0da41e4478f819617847e443c98f2241ec826902d1d2641441f583c901963f240198fbf1fe21e3c0fc825314bd3a4e816904d1d260f948224e938f1e41140658fc90baa0f2481680e308863afc040887123de414a3c8c3c9205a032c7e48033209a038477f904500a20f94221879120a2220e2ea81ca8f2317a43649145102e20cc89690be87930f24816478f81c23bfa1e4c3e301963f240198dc31b82178420481cd0396414482283690d9217a40708eff00a2110c8a2881b10e6038c3108ebf041e07e404090111fe221c41919052861f42ec436861a81970384822878f1f023a5477f904d01961e4481683e508860c3c20484f920a2171c1e44791a09a016c1fe85010f223fc43d88e928f230ff43c840cb80b6032c02780511fe240b430487c88197016c76080cb08861114441902c81973b0402d904d0196414485b902d07ca29f2065d04d07e21b2406584689d9721cc3104ec581c610ea3c7c0e30f1d3b061f183fd081240b48288adb888643fa3c7c1b71d7e090c1148ec1208a1e3c08f904d205a13ac25a83e515b53b0675f8229036e090c08f904d07fa102481684eb20a212d41028a569d2b08140f6820120a23fc441590109d2742dc82842398472071a748c4b507ca0f3a743c5fd0baa39f68d981e7039a138c0e54e0b8bc20732651c33f048932762f081ca91071c5482948558bd607fc0eb48098bea015c12a84411f25201e33786d08f4f17a41f39145102e444c419886b1d9d1cce131860321490926075824922b91c661318f4a85273d4c25a91c6818f01543d3400b818e0a4c00583e300023a1c76687191d8a01543998ed1100e48e476c8877102e20cc4048ed51f5a1ae464e48099946327c191814d23b23b02403c0c70e323b143998ed102a63b2a399c40700151c660058409018e0a4c4468ed91d0e3b34000800b080e3b44259805d1da61b2438c8fad0daa2fda38cced30c0646cc17b8ecb041e2a8a063c0c70812002a2cdc6cb08c9031e149800b07c60004399844300a2201c91c80e3018e3f1c74885f10102451440b91730192092c50882571f85031e00087330886014400583e30bd2451440b9173100e0a4c02e8e0b080e000422183e301c61b2402885e9228a444c435881910aa205c44191732472017430b85990b361a3c0638603142246cc12582d90192020474a91930e31031e02891451032215440b91731f963a4c7de8f510966020438c8123018d08de11b863f1011201e0058407100d3286402885c900f1ccc028800108860a4c02e800b07c6201c7dc80e31d2202044388fc30c06079c8d9824b019245cc40b83cb235212d47e383051e9d21c60288d0f04ae481a403c7330016201c000844300a2002c1f18ca0900f0144000844307c63c247ca47eb852a0b323dac60703cd1cce005873309e21faa399c29300ba002c1f180010e6648e403d8e871a12342c7d18fa11e1e3eac2f387b51f66180c19191b305b20bdc7a49199029a3c3408e84ab1f52171436d86170e32215443847b58526038c74580810002002c1f187b51f4e095c73e8c9c8f6b48e47d585e700ba180c50891b304960b6417b8f49009a466406487b524162154435908e8e670a4c02e800b07c600043998fb30c060f847d18f911e1e3ed4310886f0fe2079c12588068e67002c1f180011d0e3e8c7d08f0f1f6a188443788330e6611a284bc2210b7d415e73e84649f67426c8be4e0b85ee382c0f1468f84ae1a3a789c4ab077d3c2610791cb1f713b5e2d986789d0f0a4c02e909a9cfb17944178833110221bc34785990c2d21a63218809810a088a3ffd1991e9110fe0fa8868852720240058293080e3b42149c8091d92000400583fd1d9a1ffc14984091da50a4e1f186cb1cfa10f4220843f03f217d40d6861f10da21ac43786a52226425c30881d70496093412882929cfb16348854bcf83ea46f2404c00b179e20242038f889013002c4048001179e0f8c2048f8b00a2110c650c5e90d92451440b8833193b16342344bcf8016102400583e310120004689881722e601442218253096203240fc808101c63a423a4c41b0e912026005880907fa3e12404c00100160ff42048808972713e460d480987c620220c4c189114716240d44853a102446241cc5f70b9e1b343144809a26220223d8c1f90f6120263d88fa28fd7101c1fe8fa08b0316042ca47e98aaa16523dfc39106a11e0e2ab87508e93120c1df473389f22a4a258c04f1f650a4e16c83cf1daa0e7c64e8ca1235212c476c85ff0e6642e43ad8ed70b8a16343c187470e961d24404833110a60a4c43347b1a20a1b243529196854f060408c42158c764632005c2a70015076e08580f48243171430e40cb906621bc310400b8002228c8b580cb1d9a002c86f8fac8017032c451916b1d9a3b241878ec50016000444a8817106629f485390cd08ca049c1428b928197228c306800b061e01bc0008839073e110c02880cb1e8a29f40718e870102076c10a87eb0f7e1fa406387b122e6205c8a283cb0b4a12d409090f10052058a3f4c08100a2110c09283cb102e45cc41980c904f644b483a41db82a6)) (q (ReplayFast.packedGroup 6 0x216475f82250196398410881810232045400d904501721b241d28a84a3bf12740658e611dfe01147c0811d233a00f4705519da0aa17140658e6104220a848f187a32176477c0df919ca3bf032c8ef8e60a3c7032c730807723bf009c8cecfc71f911276064860301961274730411d9f02032c730811d058e43560a79010823b00fc08e90d4894b00f42ef82cb039904767c080cb1cc203243018dc31b82004400b80ed03ce46cc130825d06160d4408e84a522fb0544826513180760ee25eac3f917a943fe3638620a1df13841f0509b8b8e3c321e4c5e100820efa11cc08721dd061635480cb1cc23bfc06486030472414482283c903ce1a4c84d8fc90406039406485d3227a370c6e091312022180c1e491b305da079c130825d06a2092c8be80cb1cc206c4022803b21fe01dc3d287f110660a241128185233a22cc87e82c106e946762e983bf077a106c1fd8465088640b284dcdc31b82032c7438fb3807203921e4d131202220ac7c080cb1cc20114006806b205a110c1e482031db33ecc7e443c9819639841f4917d00ee1e843d2911310660f2c23484af096a162482684050a2108e635480cb1cc203243018045042208e476c83c91f92009c118902d07ba0f8c82943c98082032430181e704c246cc18980cb1cc20f2419a830b02aa3d0c164c1830592459276cc0cb1cc2019c0a78f808793032430180cb1cc2370c6e0826104ba0d440a78f8100ce0bf48d942398196398410886a90192180c0228dc31b82404411c81e5242a46cc130825d205a005c00682311f920f241a882b3053e16bc0e64239a022032c73082110d52032430180451b86370417882ed1db2092c12e81dd06a208e484d80210196398410885c7046240b41ee83e300ee1e8c85d81bf05420caa11cd011019639841088045079240b41ee83e304723f24013905380ee3b2e8c08eca8473032c7308239057a3afc0e3861f044a1eca787c7f105110f260658e61008a08c47e4823907923afa118c5e907de08c276cc2ed05e2032430180cb1cc201140f38015001a01ac81683ef0bd23b647e48231804e171c1184ed99b86370476c83c91d7e08e478743c98bd2032c73083ef00460f248934ed9838e072c15e85ad04460d42440c643044512761f183ef093a40b2347c5b90b5a1c22187c5c70bca1acc1878f0c8c3f008c02280768193032482890530d661a3c8c088731102414c06490510bca3ea430f468f9db23e040658e610d1e010c024804500963fc477f902d0f5e41340cb80cb1cc2055c0ad8f4320220bdc850468f9102032c730868f1d7e008c7d480769db322040658e610d1e3afc0118fa9008e01dc8c088731102414c06490510bca3ea430f80c91db24142899c041077908c611880769103032482880cb0f4e398226ac4d5099e14ea347c0c920a2032c730868f0f4f0fd4822468f8f4e3ea40658e6101be3bfc022807701be3bfc82980c920a217947d487a12302220443986b30c361664899868ea1bf032c730814921bd3c3e11983508f4f414c82287a7088a037c77f47a78192414401080cb1cc2009c7e480251e863c3c82a85c50f4e40b482985e51f521ac430d886f1066119420d90bf07f241340a8815b1f0240448ccc18101d6454e16181149e1f178425582cb077e02cc0e747a7a0a6032482885e51f52032c73083c1009646648a29127102e0084013802510663f247a185e1208a1ac478784650f4e171420d840d20aa12941df4f0f8bca1ac42208f0e8193032c7309153205a3eac8299153205a3ea40648ff110124112064d05322a640b42f680cb1cc203247d48dc31b82018c8e58fc9004e46728e5c0411d0d471e01f9178a33b449c8ccc441208946562e68f0ca2b3032c73083f323da41328a9c0c900ca431a8a3c5ef232903267d490530196398477f804504ae44c4808917d22b21a94889920b228e3fc42fe9133019201fc0408ebf22a640b4035921503ce0bc413682192332060401b80b90836411435c90ff00ee119441987a4a3333bfc89890110196398482991590d4a451c7f8882b23273e9c7c05159a26240448be80cb1cc201147d487a100ee032c7308fb5205a41bc7a191ed22b241328bec0cb1cc2008401380251f923d0c8b9c5d522d30b0c0e6515987e641128a9cfb51a1d451e2f7887aa25b0a948965133888a4112898c0cb1cc244be0ad8155209a47b47a1512d8b9a06fa852c5ed0046429288dc4130c89440e14a830aa1ff032c73083e923f240b286fc1971f0143362fd83fb22fd42e603b913b03ad429e2f690a58882449a7d4cfa901963984101909b80823f22847c5fb07fe18b2837c0cb1cc205240ab8f810e6241327d9c0cb1cc2370c6e085d5039a3f1c7c08fb31f97019c7434fc7819639840a7814920220b0c7a14fc387f60eea7dec60903cd3ed60658e611f570fa48224fa9819639847d482031f913ea60658e611f5640447d48fb383ee3fc27d5c0cb041a39827d4c0cb1cc2084482885d5105607347c082c31f4f05247a14239857a08e2065c0e301953e4e36483e70c35032e8228ebf01963e4c7d38035080e01f27d3c04300be017402c902d1fe241bc77f4f93819600d4203807d00ba3fc40f681f91f9241442ea862f1ea718b47a4c5f70da53c3e8ac91449e1b00ac11491109e1320fc4274ed98d66414a76ac5df0399) (q (ReplayFast.packedGroup 6 0x14c421d51df8aae1d528ccc411084546462ab904ca2f3180c0f251738d320e54134916b80c609b28acc867102944d62ff90f6a1bf07740698266a1ab1f2c420506f847e419e2ed81cca0ab11d4273444f8822113a828c063003d3a462d78e90a09b19b484850458cde02cc122502da162113a808c5ff0e5122b630283d88977030c2bc87390d1a113c414882d0f3620143eb88ad032a12ec3b04ff181fe05ea7e4cbdb09fe30427e3c35b0a8e025c082817e9f6b03541364fab8bfa07927d4cebf02b93e0641187c69eaf177c0e44f43883214ea75fc7c30f753a462dc86789cc33984748805700aa37da748ce611c32014c6fd4e61808e01240258f569b871754440c0330395100e201916a8e671a842d686268e2b018483344a98bea075a24dd1351e190b261fd81d8833b22041a840cb80c61cca064c027226a426a04dc2c901963984064809b023a3fc40248fa9033a3f2401380770f4642ec24d81d909523afc84d83fb20a11c2e1cb85870ed1126e385902d0e2a126c064809b023a3fc42fa82c9019639840ce8fc9004e01247d480770f461e8485d86a52222075c13b8231080a4142385d02d0192026c08e8ff10bea0b240658e61033a3f2401380491f52413403b87a10d4a444c68683cf018e1c2a38ac49b033a3f242e39051208a101482680c9013604747f885f50592032c730802700923ea403b87a10d4a444c68683cf1d221c2e16c84af1f02464404d44a981be026a24dc19d1f92032424d90510bee12a42e6917f20a912a6064809b023a3fc40658e6100923ea4164819d1f92009c03b87a321763c3406f8ebe893b15fc3b4449b833a3f24064809b023a3fc40658e6100923ea4822849b05923ea43628a8489371aa411842c9813603241f181d91f6a40b20ecc0650e29067606480cb1cc2126c0ce83e30e2a3eac816419d893603240ce902d0e2a0fe40ec4265858604620ecc1d91e86032c730803d209a17840e682c302b640420ecc49b033a40b40648715019639841fc81572099067624d809b03b241442ea849d033a099415e80410396432c8a58083048909960ec90510baa1c2a0cec49d019639842548f4303b241442ea80c90bee026c24d81af1b86370400881cd05660b1415e82c9003603cc37385bf0c860d44132819d01b512760658e61095212747a14e8d880a18b2254c1d920a2032424d809b023a3fc401e9173095203ac2fa80cb1cc201247d4809b032e200c85084af05b23a3277fc03d0586382a0ecc49b01963984064809b023a3fc40248fa91dfe404425481551e8612940cb90a120aa0b640ec4eff8192026c08e8ff10bea126c0658e6100923ea438c8fc705863e047a190df23fe032c73080250192026c08e8ff100923ea43d3d22b0fcd1c662f0870b8082073224dc0cb1cc2032404d811d1fe201247d4800d00ca01848168f81093641441f78fc7039a170438544a99f02032c86a8e60893700342ea809b00c23e047e381cc823b018c38c409ba0de04747f880cb1cc23bfc022803f0936026c82691ed20a212a47e480270f4d12a608e8ff120de00fc24d809b209a47b482884a31dfe17841e48bd5077a106c81683e3208a344c221881710661b14232449ba0de04747f880cb1cc207c40fd81ff1f9240448b99050813741bc24d9051208a456404d449b819639841fb809b8936026c75f906f007e032c7308eff008a01dc0a8815b004e3e0480891991f91126e08e8ff10196398477f87a10d4a126c442905089371e84889906f023a3fc477f80cb1cc241148ac8d13205a0fec85b806902a23e0204dd06f007e04747f88eff0196398424d905103fe17ac254917920aa171404d904d07ee187c8b8861c8137126c828906f007e12a48bc90550b8a04747f885eb019639840ff8eff0102128c1de83b90bc2106c7e4809b0fc621ea04dc0cb1cc2008c3d590bb013606fc0b982a1023112a61f184a89db316d490c44a9823a3fc40658e611dfe126c82885eb03fe187c3d086a510f5126e77f80cb1cc2008c837803f023a3fc48f6904d093640b42fa83ed208a110c89381f11db1126e2e9906f23da03242fb803f07f60ef424d84a90a5642dc1ec806909d112a683785d3007e0fec1de84a91f86023c21d519d8072072a896c2a3037541be7a1906f225a4142899c5e1226544b608e8ff1019639840ff80251dfe01143d3d1050fce46043d38076a0df032c7308025023a3fc477f8045225a3f240f8906f205a17d416d87e723023eac03b512f8b1a11aa896c5d5019217dc0658e61004a04747f88eff008a07dc837902d0bea21ec3168fa78fce0f8c915411d8196398408e9051225a40444158f81225e3e9a8c9c7db037d44be08e9051225a4044415912ea2fb00f48b9512f9f02032c73091ed22f944b60658e61023a44bc82850e78baa446286bc6e1053d0bf62f080411cf904760658e610192180c08e8f4305fa061424ec15520210bf60658e61023a464a164c1491f01061603390e6823b12740658e6104223bfc0648603008a370c6e0811d00ce03ac0f391b304c2097417b82fd06a240440c28fc9004e171c03b87a3217644b40df90550542435a0c2c03d0591047624e80cb1cc23bfc0228f81023a46740c28021004e382c7e441858196398477f8045030a12747c0811d233a084403b87a32176477c7e4803f2136) (ReplayFast.packedGroup 6 0x46ba43fc26901b50ebe19c85270eaa2d4c164cb670ee62da20dec6cd0c4d02f693280bd191a00840208035007e498468d8c5f19ae080c0de82c902ae36740a48cfb075e36ac42c87d90d4a05bc0b6815522de04fc6aa82d909b60bdc6b88d0d1a6d0ebe010814919f61cc46b8804b00ee0fa46c442c984061e8c85d9111037617042e682a11b7a0b240ab8d9c85930ce425083b70eae1c1a0dec03518be010468d8203007e335c01083af075a06f43d187a12176444c88881bb213617341508dab1b7a0fec2028d711b3a167438486dd1b8106f61f1807702ae012c6ce83f91ae102f69328035017a499416481bd25190276040809c837b315c11783390696091429c852f0a4e10ec62984210b2a163457040bd86720d2c1229265017a0b24946822f004214e429380350876314c361842101ca4a242e5803f187a06f456c81d9219a313c3ee83e710fe316c32b90e909421d1c63341bd8b9610141fc8c5b189e08142f48f93218206f2866c5cb036e08bc0de81c124da0814155860318b645fc6334f0d8ba2189a571c3e30c410b260b7817121960b2464286c300de4994010926118ee172c1018ae324c2444463b4d79809605c40b680db04c631e40fb84d78bea49c2164c2c9045e01bc93284d70842361402086bf0422000484d8ae38fba1fc4144824b24ea039226bc4d70a72149c21d82c900de02f4932802106720d2c122817102da03945718d851ac608440ec83e301b6098c69580490bd649c2571c22f15c526461f183f503b235b226bc5390a4e10ec164822f24ca0ce41a5824509ae2644571c6c315871b5c5714991809605bc0b88d850d7e084411887ada196000226bc04b0842361402086bf042208c400042c9845e02f4932802106720d2c122853902d6149c1a390cd036e06ac2e582031e1a1f64941843b05920e7c025849b07d2364401f82d5199a0aac4c88ac3012603e43c542c9a506080c2e58f0d0fba21fc117806f00420b241f180e503b2358c6bc86c30842135a164c2030b963c343ef91810fba1eb4117849b0c3e002404e8421195e0b246b15283a50608bc19c834b048a14e4293843b15c94a1e9438d6307e635a2943c3e907da3602941c2030b960084210803f25060f8c1fd849b0096358a941c421083643a42508ccd02ae3602866d0cd045e01bc19c834b048a14e4293926924da10ec000842114a5433605e888b13f305c40b6826301b5222e03780e4817b49941a58341017a09a44fc888b04060104941488b93f20d2c1a080bd04d209b4293852f0a7214d4445926500260ce41228347250e4a2c61c822f251208141008c5b189617f42e9882b03d616fc6208c6b0dce45fc8668405189e139c62984c108822b9a945c34b068202f4070826ca50f038463149f9817a092c932928713f24a2c946c03518714a2e356822f05121fbc85d81bd2513010401a8c42a50f0d2c1a080bd04d2092c932802124d2498494185cb22221f743f886c105114a0e01f8cc324fb05bc0b681550292341c670927985ee04f205ed26924fa49e494083390696091493280bd24c24a0a942c03f19854a0e0b8816d149a095c06d8c9ea503310c936821103ce17f468b5279a4fa49a493c926d040608140f385fd18b549e693c8339069609149329269017a18d493086ad0b9606f43ee887f0ca610843f88ab902e205b406d8caea4f349f419c834b048a499493480bd24c231dc61c820324f149fe638814918e949e619c834b048a05c40b69279149949f601a92649573095c14440bda4c2347405e89f9806a318a05ecc8f0042080c0de87dd0f5a323c29c85270876363421085390a5e149c29a817102da2ae44fc809d017a036c65d527b8bfa079a895c2550bde0124144912b03ad49e612b80db18dd498693c9261191949e6114822f1a3549de93b825704a634ea93bc5390a5e149c29a8ca504aa32ea93ac17102da036a934c16f02e2432a933c16f02e2499a932d26902de05c4932822b045e49ce8658c76a4e305c40b680db049642e2933c1af003d499619c834b048a49940b781712196007c93388e124df49ac204926da4da07b41018c46a4db340c0fb8c42a4d749ac10281f91a0549ae68b81ed1a65499e0b8816f003e16c429c852724cd49a619c834b048a49940b78171191a34dc00f81af1a3608a40f688e0a4cf10ec1dd526582de05c40d8801ea4c742ec4368618a4c308ac63b525f824a063a408c55d06da204292ec09702f9496e32d86670b7d49662298541012e05f47c0924ea4af1d0c92ac6410a75494e2a28ff0a4a304c409b801ea49f150490c524d8cca19642df524b8dee1bf42df52498b6a16ac38452478bba471c1de80b7816e061a922c5310a5613a2921c3730ea9490623784f5091d486e2b2921aa47f38447e081ff1f1948f628d848c84df160c3b4426b84de0cfc135523b88de203291bc6992459068e0d18268a46b15fc916c395215d48ae30381e4a44b148427441958af60e2c3898194a447018c0f150618bb6072a452c22705590656096876120c206520e4c5db03911fee3c987fb05c905fe91188a502fd488e328854d0e99486e1b99090a433104421451eb8bae47aa8afc1dd22bd485e334920f8cba16fa8c8c3712321481e0559206a41308641ca826ca40f028c00f52058a5610ea8ffc21901b547d62ec83bca3c7))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac93f49c791de294406487af218e02f41a5816f067205c4865823f02e205bc86585390a5e149c29a89c7229208a457549c7883648741a0852f215e05c40b790cb02d60fa45758229012e347493c89c70eba49b484d81eb1a4123be528841b01921ebc86380bd069605bc19c852f068205c40b68c39189e432c11f8c43243a08a4631844101ca42bc06d8aed04d21d744778c6b040207ac6254a5182de05c45288a552196310a52aca5118721ebc62780c9218e02f41a583390a5e14d40db8229047e2954100926d189620ac0f58c4109de31ac260883915ce11046314a5594a223be19c834b036e08fc61c82290f5e313c4778c630882295243fc87f01c923be19c834b036e08fc61c8229017a03243d790c70b9e05bc0b886cd0bee487431383a911de007a570c5cf15c1294605e80c90f5e431c2e78539069605bc19c852f0a4e14d40b88a5107c60fa49438c8123da432c664823f2292080c1148a531ab635d4570c63b0d9a17dc570867a9ab705c40b686b915720a248db8caa94a7008c3f7809f8f5642ec04f80ff0375294606487af218e05bc0b88a511902294c10192729a2711046474a5382de05c4939804b017a173c1a58339036e009c11f80770f421e94889883324c6323c366921d250231e468985f524e231ba528cd5b24fa080c19c834b036e08fc52848ef8d9623ba528c16f02e22384529928d14a149f606487af218e02f429c834b02de0ce429785270a6a05c4934823f229249e493681b124fa4a1400f52798096008c2e790a500ee34743d086cd243a444c9409278a51317f431452638d7211042324d5b804603243d790c702de05c41148d5b0f42444c93190cb0a7214bc29385352292341c0259279105607ac67088771a4149e6025926d2511498e6ad87a1222608a41128023017a03243d790c70b9e083493c9263214a49a468e86cd243a4a04944cd031a2617d49388c9ea50317dc0b781710362007c1d48626a4c708a40b7817124c549e63d7816f02e2012c931d0cb1a11356e11480c90f5e431c6ad804b0092011c6938d0919d6499c415803d1a8a05546644d5b8452008c06487af218e01dc0fb820d1ab6349c6848d45105645f490fcceb029233226adc281045203243d790c7017a05bc0b88d5b08ca20bc88991450bda432c41c8d1c9ab707dc114816f02e2110422190cb1a0634749408263193d336e68e8d5b22fa336a863c16f02e2322493c8c8918b636146b6816f02e2498c863804b07d2008c0b8816d0406429403b849b1b5e1e8c2cb87ab013a32d493880db04c634ca863c04b07d2008c0b7817102da432c68b8203045201dc24d87a50b2e1fc4893844308aa487c65a47af81924a248638c5b02e205bc0d8801f007e334c0a48cf70f5e055c6cc529d8a4e14bc94dc595253305ac0b681a8a52f1fc41ce828ca52b01dc89d9146a52300fc6665289a18e0f04064816f02e2322462d8d851a66008c0fb8049251236bc8658d1701ca264424d859724e14a2602481f702de05c435c8255228e1f943f8828924f308a4931d0cb1a2d46be0b7816b007a454a892c20d1aa143fe63c8d3b1a4e4a4c652509b840608346834ae18672149c57049f9804e008c63b459d809644942ce45e58bee1a7a064c5e501920f8c4fc8c5307ce4a6c62749f9819217941f183f507de4a6c6b145e582de05c486580c90bca05bc0b883f704220fd41f78d81190a36340008d630d6608a484d87dd0fe20a2412a8d2b03621ebc00f8cef007e18860a48ccc8bcb30e46318c430d661794187c5c7040a498c84d40c9a4f2084487f80c9190e3214364929524d231dc2e38027252e4604439861b0bc6179c9489288819305c40b790cb24f2084487f80c9253a188484d830f13f21f7c94c91810d9246bc6c64621a4f2032494e8621042243fc68a80010d920fe4542529b83b20392064c023042205c40b685e90096449c0648001214a4a7a310d279042243fc0b8816d0d521884011929b24d24a742f4804b0462449c0008441253f110c68e8c9f24e2036c1318d02a53b084429c852f0a4e14d48a480c9061e01240228d751a4e0474655529ba4f243fc310816f02e24a6c4fc90cb1a2927e610880c9061e01240228da31a5e27e4659529ba1fe49e4310860d0daa1aa41088ecb235f008c30f80770092011c8d78ce313f2326294cc2110452426c06487dd008a011c3f88289049646bc93a8c988c431aa41088c87252a49a463b8027252e460443986a90422188294bc077008e46bc63a529582de05c48658c77190208c602582308e2f015c38b529381021124438529189b20f82947c205213549e661c816f02e249e2946c3a9003d43fe0b7817121fe30e493cd0cb1886081484d90bb10da05c40b790cb1886081431086c918a543fe108816f02d605c486590ff18ee171c013927910da42ec0df82a102a2055c63a8c71251700fc8b252798c421b2464250ff842249e484d90bb21fd49e60b8816f2196084493c918110e618843648000a4f3008c0b7816d00ee056c0a880491a0e338493c8d02a513084464a8d2101920c3c02480451b8e35044fc8cbea5074a0c30185ff1a814a0e6e386071a7543fe43690fea4cb18ec89e5261806a05bc0b8801ea35f05bc0b684db027d43362f3861c9e1b070c11f4dc182de05ac08b4ae19e1a1d5256cc16f02e2) (ReplayFast.packedGroup 6 0x444c35287a3035a14e4293808f087605ac0b6806500c235c467d839f0bea34341e7812d025627bc4ba809321e1266e09383ce91c734dc03180088bdf1e2c62f808f0bdd1e2e3988cb9011e238a398c08f0e62317c3c584431ae2017c05e478b8f1634dc05d85390a4e023c21d834b067205ac1a0824504ce094c4cd8b23012e2aea3c5c73118be023c02e80bc8e6302ec047888a8bdf14e4293843b07d20fd46b88dab0ba63f0c00680bc8b470fa41fa83f31ae236ac3988d9c825309642f784451f3d03160d6920b0d4a075c0ea80c50b4604a43c54a4d81a600224c8c57b0325238e02c80bc8fbb019493a47c987d226420cac7c911c60024030806306820d1c0ca83e30fb9065647187c90012018c032805902ea018405d81950daa173c3118a4c94ab3634528d1471a55293e67e81511b4529360b5852f0a4e05b40d48e8d0b2928062978341215d27b60fb8d2b0882349a21fc12d14990656297834b068209a41a3853502da1b542e791e1215e0c442778195087e271c4f68a01160e2c748e18a4d8e2634024f6c68d04f22e424e3c1f71a75065652f89ed14fa2a245388a810d1a065247dca7d14be030c4f648f7996a0f9c65548ef91ca23b622284431ae923ae0358fbc91cb14e429785270a6a32bc65d84411955238e00488e300ba0392471c0e50012016c3e48341068e01e43eec6d50b9e478418883288f93002400687dd253a039494c80790f920caa470c44314c11f263a587c923e9202e65a81f919491fce1f38ada8fbb14bc293929b0012018c0308019001a18ec19c8341068e1764195874b25321f241df866f0652072c18888e505a91f262ec8339068e142c25083bb05aa19bc0e5474b82de05ac8d0463983ee0844699443f964209e45cb436780c6039216fc20d1a450aa61f490a4845b053c6aa417586720d2c0ba82451872317c11785390a4e314c21d842115c905d615481750d6e318a0bac17500121f741168c3a855305d400487dd1876019403180611872003416f87c905510b7e2e78c47189e00341a5852f068249b40e5883918c609a412a88e10bf2478431483e30cda314c85784411666442c3b88b30855305d400487dd1876018c623804304a2318c116c5f70459094612a9221228d06f62e785f7037908b6366863b01a61a820bac0090fba30ec0328c4f00c6311c2fa81ad073e01846208c35187200640b28c5b03f21fcc1288255049a318c62983e710f231ac2ff88e30c8e18ec2ec918d0b7e319c36c85c51f2621b4435886f2176219c3529113251e10fc68688951886312c16f843d235e18e461e880b045a05d4154839b0e960d9a471cc5b18a61b2461c853906960ce4293824518be10ec117842115851fce61d8063188e316c0fc8065189e17d403080430032075c3f286a50fe221ac3f98c5f01a623844718c5303f217d47c988090b8a318c633863b11cb17fc8c648e3989e0f9c62948e19882311c627852f06820d1c29a8c6b062213bc26082e316151fce11786bf05111f2611287c88fbb02ec07247c98452418462144d782de05ac01289f922a631c2004c00909ae06c493047afa51e1eb678787dc89af1ebc26b45bb8a7214bc2938535190208a48a444d786720d2c934823f001202f41a082670f5a16ec93b87c924d61fcc114803509ad21fe65a82531a651fce6818253193d1f2631d91e68b771eb41a0834b04ce16ec19c9269047e00243f985b711d608a43e48d088fe7498400447ad86820d2c1339269001231e46378c7703da094c0b78171006a238c00f45bba4d21eb41a583410f5e099c2dd8c7918de31dc0f6844304a629822ddc34b0f5e0ce4934823f0f5a002405e83410696099c3f9816f02e200d456c801f0b7621fc93b91d724d6238447282290886327a43fc8f724de238a3f9c16f02e200d456c801f0b761fcc8eb927711d623ec1148fac8fe70ce41a383e307ce0f948fa8d171b32128425182291b66334c16a82ab11d91ebe07080088f5b00240b781710f5a06bc019801e8f5b34ac642800906960ce41a0823f000208a40f680e104ce32bc1298a4c89af05bc0b888e1003d0a96019926680130d2c1a0817102da135c004887e8193036c07240098012314c3d78a55190a0324863834b067249a411f80010452358c3d685fd036205bc297853502e2007c152882b03d613bc6778d950982295a152c0010452358c0258339068e35243f983e322fe364416782a5149d1fce11480770f4642ec89692908f5b05bc0b882030f59135e0048c53017a03243d790c70b9e1b3426b81f7251234aa26bc7f3017a18ec06487af218e1b342fb86a10012314c6b1804b14aa0d2c1a088ef04ce135c69548ef817a18ec06487af218e1b342fb86a104c603923f9c7af0192431c05e834b02de0ce40b883e315c2432c11f47b383ee17d4893400994a223bc52a89c708aa114420d80c90f5e431c05e8539069605bc19c852f0682149c29a817102da432c11f921d15ce1ecc8a48d75040608a46ad84450fde1fcc65587ab2176460406d81bb00ee09a400481b10132007c07f803f19911ece29c852f0a4e14d40b8816d009611042218d1d1976080c11480db00ee092c3d94ae79a26320252ac16f02e2432c4fc49c791de1ebc4e38c8107d203248638a550bda323c6bc80e494ab449c0fb8203041a31e463b8c7d22fa)) (q (ReplayFast.packedGroup 6 0x324a3a5c00900860b7c03b87a10d4a215412a800900860b7c2f580770f421a9430882d922260d04030852f1aea33f443c83cf1b8e12bc857872c89af00240218c891a6636bc0119294818f135c05e863b0012222c030806310160b7c3e48a4d018e35b46998cf710f208b46db40c79016222c3e4800900c2010c00682df112e1f9c8c0881b00ee008c0128c8118ea31c43a585e9018e321a44bc2df1016222c26b87c9149a02f431d800900c2018c11688971a4e33ac8c48d7c912f0024445806100c6010c16f88970d9234ac67788791b291f263e48d8507de358a44bc2df12ea008c4cc88971a6633dc43c8db692eb322463a8c79192a0fbc43c44d78012222c030800d12ea008c63a814f09ae31f24bac2df0012010c405888b00c601843548975138e225c69991c519ed266e4cd8d0c938f1aa4004804305be26661f7905292eb35b46408d6300460fd482948ed8672149c471d0f70a5e0d043b44215842a36ca432c86507de225e1f48d8490cb35b41fa8d6290170024037861f80ca03920b2ccaf19de3214695861f0046020412981648c3f01dc30f84d68c7334ac1298cae85bf02f416f88970c72238c0ea800900d60a9616f889711c60754004878b0c72018c033834b0a5e0d0429a82111ada33dc65a88ed10ca202c1368daf09de36dc12b82a491db35b42218d8491c708441018d16912f0b7c018817518b607541028c4290cb0b7c31c86030f160614108820319ee345c2ed81d5001200340e682c30292334a3c5c21122490b7e3c581d5001200c40ba886506ce0b7a432c8650b9e1e2c0ea819524012196471878b03aa002400688830b9e07340188175035e0d1c29a8897041a07dc6b08d41058a17f4373886491c700c43c581d502ea0024033806900c220e403a81f721fd21962e78864912f1e2c0ea803102ea0d041a388970bfa0c4419482de912f225c94e42df83ee0b7a44bc78b03aa002400688830b9e073401881750a5e0d041a388970616238c41c862d215e271c1ff875d13da3012471c34b0682018c0f2883904d9225e0d785cf068e14d416286e710cb483c31441d5807207523c5c5cf006214bc1a0853524da225c6218201189620ac620883918c6202c8578c5318d61d743c5908f189e13bc432478b98d63104297853509d21e2c62b4897806249b4101909b105633842e7852f068214d441c880b1a3a42bc690875d112e423c274878b1a29225e69080011a3a338429c852f0a4e14d4277914910cb13042208bfa90170d2c1a0889722d607aa3c5c4b70eba308a398c75d17f5168e60b8bf50d0630421d7c5a3075e316a2d1c5a31a6607c468b45a383fe082c68143af988e07cc62141d58bb608f40e540318062016c2314031875e168c018874b0062075431b807d00b2017c4058d4d1a9232a46918d4507ca1cc231bc07908c50ebe31b85cf03aa0ce429783470a6a00bc3c5840b00fa016402e805f037a462c16881cd075e477427743af8a5e0d04857800b10ca0c7c1d7486583da348a3c5c1d50f16202e071800900ba202c0a981f519c5202e0fa8d2e8f17339c663814d1a9918de31b81d51aa2168c0fa8d328c6f07542d1820f03f2348a2d1c05d08c5037606e800885172c2450141d58516118c02e805b19c607e40f68cf719c207546e1428b851600be006802f0011118e071800885170a2c231807d24c206c493744638bb2047c1a5852f068214d402c805d00be099c937926b10724784277800b03da49dc6958ca51a4e350447682a589822ca2145c34b0a5e0d042ed90f5039a072c161823d0012016402e826703aa0a2c31d82a50cde1a8c1168768854b149c29a90bf0792101c256428b8012016402e880b054a017c1a0834b04ce149c29a816d11da49dc5018079024a3edc8fa8b290cde12b4282880b24ee0a2c152cd2b03f23612145c8ed165a2cac2318b1a845b17fc35041d5881241d4337862e817b02f46c44165818a1e82095c865222102f609580bd01c63232095cc5f0b4605c405e8c8d007605ac1a5822d0672090405c841b1a36080c0958cb9008a009c61b8165068201dc3d187a10f4a42ec35287f110660a946b886cb08d617bc69b8267220a0b6c1298dab0b2e0754145828907f606fc148835506f2089c4cc86370a8a1f040be45ef82de05c40d8806b003d0a961168d1b004e080c0958cb9008a01dc3d2883302e202f4646803b02d60d2c19c82410172106c221859a845b05bc0b890cb045a1e2c67d422d8bde35c4152822d1a6e047c095873119711e2e2f78d71054a08b469b806100b632e462f81f709611cc61a583410176110c129806d04ce01e458d45ef80d233ec0328cb900be317c152822d1a6e0d2c1a0826704a607dc52f83f902a23672152c2a518be168e1fa83f30b4636ac6ce8cfb23da052466b42a5a4d20f8c05e8c8d0072017c6b883e71b56220c0599074845b08b462f805d054908b6116816f02e20fa46b8806b219508b605e8c8d007249a4031805d00d6019c65c8c5f1ae233ec22185ef0baa07342fe822d0baa33ec6b8852f0a4e14d48be82c51d1a335c6de84ad1b3a139c25a848917e117be62f8dab042235c46d585e918be110c05e8c8d14fa449c2068025234a335a095c0bd01be323205ec08f0e6232e42f788e30f16317c0fb878b18be1cc465c808f017a008c02480770f42) (q (ReplayFast.packedGroup 6 0x99c02f82df003235a46598d2f04a623846c040198032118c02e805b00be14bc29a800709ce0d041a5826707c60b7c05e83cd005e358c31c8cef096a298a017c04307c60b7c05e83e507e232ac6408d271ada02040de81291ae9006600382df08c60d2c29783410a6a05b402f807900ba016c13384e714be0f4467182531931001e00c800700be118a00cc0e907f2001e0038003042a031a003c463005e001c10a82df017a017402c80191a4e358c655910504a61b243f287f1051217641e68225039616ea00cc2df042a001c1a0805d06960164133852f0a72016c00c80bd0a4e14d40b6823d195e329464c83e7101221e465d8cbf0c7617fc35385d90b7e1c6c38e9174847b0b7c10a8007068201741a5805904ce016c021816d11f60e7c16f80bd07ce34ac67785d922420f340d69105094632143f191851999001e0038d6d0006316c16f834b06823614231805d00b208f447b826710fe238210ac637042908f602e80591a6612c465a421587c6001c00182df02ea313c6298215188e12c406f8c3a842b316c62785e903620f8c16f80bd02de05ac0b88c530bb200ec21c801f077e02e402180630946089411e8c3b187a310c221802d10c9001e202800683af037c0ba4007800e18ba074c003018f02f41e68174800f000c16f80bd069614bc1a083470a6a1b3485780070bfa17e413480c7001205d402c805b09de0c4493b816d13d229ac531843f14b9001e05e85cf0c59000e00180e9250e02f400180e907c6001c03783cd23da0024072806102ca0fa490f41658c4233ba074c06f01d2187c00440e980060f8c063c3cd0179000e0018215017a03a40b28d6303ae07546848027018e35d435c81b105be02f40b7816b02e210e400f80b90086018c112807719561e9412b8f0e818f02f400380e903ae17f40d885cf0c761b3421c85bf018e19e20ebc00302ca03a410a80bd03ae06dc3f341d782ca000c693804901d202f400382df1a12009c03b87a10d4a451c6ba863b0d9a17dc06f834b0682443a0b2c0e9000e22dc05e40e980de002430f82df042a000c004816501d2010c00c80bd000e173c0378c81004601dc3d086a501ca018c69391471aea18ec36685f7093505960218d630bde01a40328cef02ca053c6a440e98836002403781d70c3e00240218003000e0b7c05e8c81037a008c03b87a10f4a1a9441980e883af106c00480430006001c16f83fb080a32046b4802300ee1e9441986cb225d03a60218d750d72451c2328d2700c623ba001c00701d2008c012800313f231c48f6917d190e056c63e4003817a001c10a80e9004e000c2e782df03ae000421c80df0f9212c422188711a0634740d885fd0c761b3424dc69f093619e20ebc0bd042a05ac0b8874a81d3165c074804b0782085416f80bd03aa037c03b87a12226075c47288ef1a1e36320ebc04b05be01dc05e816b02e2075c11284d68b2f03a405e80070b9e18ec36685970cf202cc33d4597800e17dc05e86cd0c7603a42e7834b0682031c35080df227a099a063c5f70d9a18ec2de80c6893718ec47640e9817a001c41c87dd00960b7c03b87a10d4a1e8c004839f000e14e429785270a6a1e9c3d880671016165c2d285ed191e32ec67e849b010243c4074814f19b5202e29c852f0a4e14d4893880b1976110c6c6480b8882112465747a7809601dc3d086a50012018c3d3880b08822942405c00900c2101452747dd80960b7c03b87a10d4a0024003806f017a06f4072806300c2295485391130d4a012c69d8cfd0bea266a3d8c3c121fe49dc25447a78f66449c2f68d3a842b003401d800883af1e8c3d090bb222645142cb85ed22223472063c3390a4e238c34f4007817a031c00383e30799001e063800705be02f40b7816b02e2176401d8439079a0efc05c8225047a345c01381d71a6606c42f7801f1ada010c031806700ee32d467b87a30f4242ec88991111a1e21dc2e68daf1b6e4a0c10a41d7804e01bc02480770f461e8485d86a52222165c2e6887b03ae36cc65a824b09421f742064007818e01bc05e816b02e21ec43d38021004e10e400347a78f62202c06387a710aa00ec2f747a785be010c03580650f4e34aa42acd2b00920b7c2f592710f4f32bc3d388848f63031c01d80c7017a10e440585ef0f62031c16f816b02e202e4112885510b21f7c8c080770092011406f8ca490ab02f40b8816b017208f42f782df1a06012403b87a10d4a221444b88548f63202c06382df017a05ac0b88021004e17bc36484390172089411e8d030f623b3c44bc7c904961f72405c0c700de02f44058021004e009421c816b02e202e411e8cc30bb20f341df84a30819001e05c823d000d202e44b803b05be02f40b581711ac6012c03b87a3217610e405c822510b2202a44bc03b05be225c3d180770096011406f8caa912f42ec03782df017a14e40b5852f0a4e14d40b885d908720f341df80b9081a1284112823d10b2452468f804b0bd2171403b91711f25219642c91152289202e21c816b02e202e411e80008fcf14e40b5852f0a4e14d40b8874b22911f260b58171193e1d2e21c823d0171135e21c80b8818f0b7c004880b1116018c063886509ae31e46938d3b214a34aa26bc2df0012222c03180c71016219426b80610e96008c0128c8118ea25d46478c710e2e053c2e28c7d230e) (ReplayFast.packedGroup 6 0x14ea0e4cf5703921d42087c16d0e7e41f464c40f181e21b9414f40b58abe0dbc05a810e9aeb061c252823e9ae307cc7224d6d8b0a463a1c2c3850af6048c643cc87032133ee1488cfa855f1f3c07b82ae9ad311ec29d42e5849a0b926b0c6052239356e08192409aab1f443fe8b1d85220c5c58e4d4d80de05826a2c5b523350abe3fa82ae9a830dc41a84d3b882608b269bc5dd0e1134ce11f863b0bb619e267dc35d19f6340a697c08b0831316e1cb873f02da41f462d90909a570c5c1734c5b8cc2316a156c35d01fe0ab43ee4d2799ee1d4a691c29d061134861c6908485d30dc41744cfb820a33ea68fc66b0ea1346e1cf8d1a96130e445844d1d8bf616fa63ec38f18f9346e02b91370951323e64787c49a27176c6894d1783ba099a68ac29b06a1344e01981cc9a1f191c36b4d0981fe2e5a4cdc5fd1335340e1ae854b020a05ea432c38310c9340691591790ed90ab63e287f7055933f62e8870499f7422c1574cf7848a0904677c0391da933ae01c8037059930ae6158713183121fe34d887e99cf04d40eb4ce3801a045a670c2d1007a0b3a66dc57b0716064266bc36d0dfe15743ac499187162642669c6a507c6465a666c5b50c5133266ee84431c51330e1e9840c997f16e42d9872e8cf7175c33d4cbb80ce09aa65cc1b3036209a265ac1dd22be01841354cb3859a32340e54caf8e86473a655c135025e007a4ccc741133132a601b803905a532961368267193f180c8d948b5916a2f02644c55b219130a66448c28993b41f42b2921b18b618ec3b54c998ac21d5c32f8c5a816f158c1b580b6991332246154c9588fa14ea649c7d1191f1ef40af4c8d859a177c1684c898ee62f02438c29510e111962ba84f508c9321e3e887bd02b922be457876093f327e41a84c858ac219ac3ac413d80c204f2640c585033d31de63b8bc08f3f1f04093879e98fb161409c819e98f3385c70282091c3d2bb63488aec83d3085c0f44c77960e30aa61ac5f7186931d675f816298d7152c6354c718c461b42637c54b06ae31ae080817a98cf016402e826698c70d1415c824098bf08d41674c5b8e1644d43b546578cae2f02627c1012481312e1df83c9007608fa623c3690dfa19cc3a94c43841a08440fb8fd2987330e43e84c4186ca41aa232c46f08c930f62c1922c8f171e2c62d820f189530ee14a830698731ef40b04c37989a083c62e4c358bf21db2607c345047d2f56240853a972f0d947d4906a97231fe43e0414380b6050a599c05d0f692cc602e91b296570f8c30e4ae7872a2b9a590c4f520e12c7609182e6910b157c4424b0b8af6440245ac8b51851032e2c3839701952c26392876c8caf0c84554465586da2b6a2ccc6570b321952583c777184d2bb632d911a95cf1a7434d8a1495c319bc121419b8cda486a065c19b0196225a56dc66b0ead2b0e0da8a4c9577191c3c74a898a3e4812086c743043a0d4206cc16f052e41b206bc0d901ad02de08680b69503019c0f34a7189ea303a535c70305a1041e083810d003d298638182d294bf15e488048918c7609020cdc19b1122018c0eb4a578b56480a065c0cb1122019c0cf4a55868a0cdc1a589ec81af035c00f4a5185321b9a527c2cf05a200f40e54a4d852e007a50ac36920da41f414c85be90f71c8c43d49ef86d605ac14a89ee93f3104c20a822293df0e5439f87230e3a27b683e909706a1271e01c888283d7018c0f5499b80c646ca4ccc29906a125d62d785ab0e5d23ee1a8907d043a16fa47bc1c5048523be01d83be91db006c0a148e58dc616fa471c05d03c50226044822291c3070c12148b785660d4245ac77d184d225e2c383970ed92216088818690ff1a742df487b8e3a16fa43cc37d032521de34d911a90e30e3c1a84865825a15d40c842b7856e091a375c6eb10cd21660e98fd090ab086412048518d261a5c2df45178a2e48f241cc36124b116761f6859c89af177426b443f8ad610fa405c5c52199200e229924e8fcf15d492f47e58ba63a323eec35d1fe108c610582308f93018440142db809e0b6a39dc73b10a117be1b085ee87a30d941e844a980ae12a23d8c60121dd1e9e02d915c8f4b00fc5ea474b8baa073215dc1f9220903a615d80e881bb177406e46398082327231bc5652485188620490748c3f01ac45a41c78082071a2f7c54f24b916ee85f83cd047d043e08781868b4b1524080836502f5165e2bf83910ed1135e1db8563248d12c6091905a89371a643b54465a1f60642231c575024a064221fc4f320e110d620885470a39020e134826d010641421e8c55102f90cb6337824485d700fc34591f485d319dc3ab423d872a1a6484442158af21da43b283770d0240b40c941d7872e458a0dec42f086a14ea0c7c5d724c905d6175832d05d104a62bc90b3031d03a607690d681bb00fc78940c780b6433a017c125024e285200cc00d07b9001e03080da800702f4001801902ea031c00388b7189d001e00c800318a600bc61d800718ae05d416f816f0a5e14d40b883c108860f942588c47036200ec00f80671882139c25a8a92818f0064001800702ea02f4063840d0799031e001801918a6316c364802f187605d416f80bd02d605c406385ef188e094c88287e508721fc405c82250511031e01d8174805f000c0eb80198032016406e401986820d2c003846300ba)))) (q (q (ReplayFast.packedGroup 6 0xd0c0cf828b196232f435c825508822cb2145c73f0d4614b41a183490a66094c68d8db11b1e17e4221831109de0a2a68dc2530a5a14cc2248a03165a049435c8b291b0e4784277404f87ce32c4696804f1b1d21d61f18e928c2706b468d460f87c6184c864860e8d63095453346138c26186685381af0bc2326469a863903ee480a309c3e307ea0fdc3098211035e17848cd8c990c0234b46c7919b0bc621d4024886b0d4a1862355c6350d56194a30cc3c12479184e1f187430a6e0d3c2968525035e17043098c991ac234b41a183490e3244cc8e182c509420c246a78da905ba29da307d0a707c6317431c90bf0c32184c2e1860f18c219bc5554619835e178464c8c4923361804632852d0a4a1d0c29b834f1ac231b48538c5d18aa0f8c89984832336178c38c82a107e21ac462c84a118d21b6c379914f10da07e430c4a5d98ca31241a6834304d207e452e404f8d6607e40278250a193017c74950a7835e175468e4a5d84aa297264cc7430e82429a0b9c4a321910266303872880ff14b40d785e10a4a1d0c29b834f1ac2350c1fa807f1a6232641fc91dd1a7e3314405802510e646040a4807719ca010c927407f87ea466c3008d3d0082439443687ab02a2055c6728cc501d601a416181152196071c0b9818100fe089463d80230131493e26d83daa48f1b2462a4467a336490c8e183f508cd490e92183f50d92186a921cd670c0221d46c7523d8576451c6c78d6703b232c290fc7cb02f132663a0873d193145c630d9171228546c63d09113236244da64cc2c51931483e6b783e91b0d482e3568250a407466c3008db1044a012412886b91b0d47ae5bc8319172934763a187411a3931ce011802518e5479e2f087410e7a47aa6c5d19b0bc21d0c29b834f0a5a14940d78d610c02362c6e486ab0135362e8cd86011b1636ec69e85c30092224c1fb91e723ba055466e4d8b8d561ac46c551f1a19244ca8f5c4a10e05479e6b58da70c02466a8eec5e10f49475e18c8bc2a39f136c91751c595f62d0413a8bc2a38717146c951b785121fb43f886a510de12a430c85c51a7d46be0708cac9983038466051a59a5a015c6b351a18c021a9a8cdc7430e8206bc2f085bea22308ac8884e8f84563a3a8cbc5dd20c9463e2f5861ca31304046478c6aa30f19bc3694ae78e7e2b9a8c2c12322020c5c6494cef858a33ba8bac36920da0434350516b80b647c28b1c6b904a1454e209843aa2930b643528d0ca28701240fb8076a26f17d48a150038002400c1558f1ca0ab15f482a4ce3802e338a89ac0b30485394e72787471ca544be0bc912d908e163a193c53f0ad60c9c92051278ab2061a832c5530a0a4192892cc4123a2064288ec7dd23a2118a88dc395211144562fd83d8a21f197c88d510b818640b2882c35d02f543fe031927a960f1de458347f380a21fca56ac35715a921de1108876a1f717449444cb986ba494a3d8c0690f610d2e1a580030c8e0ce412240c5804e0002041ccb90105013602680c489770e2c25d424980c20922867d0cf0f9d3b8610281ed1fbd36666cc8ee104aa3bea877c36102f9435e107820d0402383a867c7c31fd50c2e199830a95ab0d8456a50cd802a003405c4ff18ba63fc2864c4a105a1431e1be8462a14f18242df50a580760eea84dc50117bd23be21c88eea12f2234272508f841607c47ef4fa99f5239340fc8e1ca11714c429184aca0fb0db43ac5075867a0ccc167507180922272835c0ef022d41860f682031c353f0e0d78fc2a0b70e9c2df4ad586ca2b52442c36b1109076e23c81da828f11e40a34db3853236ca438c16d10e141463368cd6986f30dc10682111aa53fc601d83bc9fd70d5c0be4fc3836609027dec22b04523aca7d6d0bf076e43cc2ee82d29f5307dc1088fe69f3f174c1de4f938a8614fc5da4c6386d2318a7abcc2309e6305a789c36d24961d62621cc431e2607e41078e169e27310c70f81f51c5d3afe08b8cb2852f0a5c75f4f0f8cca19ac1df4ebf86920a645ea4e8d9d1a38740f68e0c9d1b080c0fb8f889b8f08c40004dc3a17e0b4a6dec0ad003d076e14b81da9b6f00d41dd4db38df222ca5ebc4f90a022f5a63cc2d305a20da40e548fb86d223ea4f5cb9f15a617bc4da49e7a02640bc1f78e42932b17641db48ef8bb223ba45bc33d06660b523dfc9e713d5084e1ab835506b22652103c7cd032107f615e88b683f71cfc14a87be83df07bc0fe81fb03e6082c63c41fd83de084c0fe8c7883f7381c0ff8f8283df07ec6d981ef040e31e26d9cfd303e238ba0fdcf971f1607ec7074daf9b5e36cc0f9820b1c3936ce70681ff1f1136be7dc8e4d03e23f9a6d5c5dd0e05368e1a2833705a927a64f48bba987701840318c3a9743150c2a08ba09b3b418c8804a4da0fa29341a84d9984ae094c7f54d958b6a16ac3814d9189fa28da4f5c9eb13fe09cc4fb49f589fa2eca4f4c4f31765279e4fa89e904ea279a4fac27904fe27d26c6c2d10dba29ae6468a6a9b1313e427e8c08898715ac2614d8589f22eea476c01511d9043e1cb810e81e305b4078819e9afb18dc8f5921a9af3157487e87549873049461c4d558aca43da64ec3831aa932662ef8704839f176c0e740f181e20d420cec01b05360672472c39702d61cfc1b98c9c86030bec19240f1860203c214fc1cd002e16bc14f455f91ca) (ReplayFast.packedGroup 6 0x94403f86192336178c0278d6f199617dc2fe80251aee4234694407f84a21784126860f0e320b140d6919b0bc618e4112804f0e861d0403f8d7b1996171401282110d9217ac9218d2910de44f43f88d7705122ae40a4824b195a33b417b922280ff06bc2f08c9904a20934108807f23361b2438c8251035e178464c82110a5a14943a18537069e358412682c5035a1ac42f1804f009212f403b918110e6119a128c1ad0c7208948cd85e1009e06bc62890a71932180462e8c490d9231940fc8ecd1d9d09360d6919b0bc21d0c29b834f0a5a0d0c2928349035e09346288c4d214e32646b0860118ba31241848c6d05ba2972126c1ad0c7208948cd85e1009e1d0c3a0824d0bfa182489e8c371ade351c6bb86c915224392126c1ad0c7208948cd824d0c3235bc6a38d290bee083402491631aed09360d686b12336178c027860d186e0aa40ea824d1906351c69480230d923a4c024889d04aa35fc2ff8d76849b18348cd85e30c7208942f08041009e1d0c29b834f0a5a14940d78d610c021b2412682511aba4234692425184a234f47678257194e053c0aa815b19ca331469884db04910946024889d04a23722154c639044a466c6b98d591a7218046c5804904a236ea0d6c2a90e861d042f081ad227a466c30385fd0e7e1b542438db11b721ae489144878c720894027873d0e7e1b241088aaf0f1a2ab2154c7430e8217840d6913d2336181c2fe8c5d18ca31b436484410daa1cfc88341ada33606b415492470d7231742fb8c64855306b435486b12336013c36486b9055236c46dd8d3d151617e40ea84871b92008c3d9859d08b6369c2028cb122650aa68cd85e3009e1cfc2fb8dad1a6a0754645802322f63a4a0d6c04f233606b4305804b0d621cfc15485f70bfe36b469a8db903aa07dc12680770f421a948898d0d226e1c4c55942a98096466c2f1804f0d7a34d469e82a9088208348a28d25102e45f44198cc524c6055c20d8d31080a42fa35ec6b10bc218e402787430e8206bc0fb88091b7636c467f90bf0cde2a12305c34d0686312462e85f704d2319422082551636188c59641ad809e06b43058c4918ca07e4404460b8c1a0f048cd860b0d62013c39f804b04220aa435e80770046121c0ea8c9a8d7b1e848a491b0890f202464842a98d6234e469e81d5055231ea0d6c60d0d62466c02785ff035a012c10884871a7207541269052890f0844025919b0bfe1ac425e804f090e450a25ec60d0bc2013c012824d03aa026c66c889d0c1e3562243c04f1d9509362f0804f004631cc3078c7e835b466c2ff8681073e1ac42f18719054218e411285e1009e1cd46198c4918da06b40fc8057113a3134162860f18d230fc36d880b0b8a46dc436886b049a453c43391130de21bcc89b88950a92121c25e843d0e762132358d19b0bc206bc323894520e2328462e86bd0d621c3c62846b198ba0d341a18c990c0231243688c6504d207e4358470f8c72191c1a6833b048a013c8cd894520e2328462e86bd0b86178c39e873f07824564624888703f217fc30d8c6d10d602cc3875159a0e225146508c5d0d7a191c8cd85e10e861d0439f913d0c0e1b446328c6d22471104883c75d1801328631c8647069a0cec65050cb89122fca677ccef0c7141c631c8647069a0cec12289452336178c02790a70bee17f436188870166188265ec443088232f2443cc5118ca312431a844104aa221c44a49458c8e432c4a24c7f991631ec64b907118fd432e31c834d067609148cd86d70c4633be05990be951707dc69e4945928a01bc3238639044a466c54586190d86432c2068ceea19717dc2fc85fd2196441c296853309ca34a469884410dd62fda883c04903ee482a865c52d0a6613946bb8dc91b4e34f40fb90b989662a82545c9450a5a14942ca8a8a99df178402785370a4a14cc85f9133150a10ec61b8cef154f183c3764a8b8d7a18e485c8211154e2a5422980b3151542e632390cb0c71343e30784ac928b251468786390c8e0d3419d824501be36a2687d0b9080a343a865c34d067609124a2d0b907f2101403786472336178c31c804f069a0cec12286d10d86432c10881f71a6a181c61b8cef1289432e31c8a9501660f24545850b08a62a9a4a2cd6f1b6a36c46dc839f0096172422086350db645144a29158a173191c31c85370a4a42fc059843a8bd707fc2f586c922e1423612a8e929a9f083c6a74ecd849609544758c489d2707dc02490b89b531d0c1a683430e7e1a7c351860304cd350e30186a68fc30bdc3f04ab580a2110c8834a91a52e21ba3c6c7731d9a0a32387d1130d4a0e7c0d68d0d226e1c3c389878d156a19245484cff9556188c2df4cb1950e142c5544ca181c6091264dc8091b75239e2378f0924811bae2598d428d131a2434188e70dd62a6a449d08d0b1d21d602b88928c1f00f48b4432d88223282027c3e3217e013c1f1862f065a271c19d834d20890cb631c834d06760cb2027c875009e183c9078c5c90eb183c027912318aa0fbc6b3404f90ea183c1f186390bc2466c85f822506860d3402c805d04ce016c19d873f208a1a8c0278d67195a34a46bb84451961013e1a1834d04ce1cfc35183e3009e0a2c6728cf1193633fc2218cb18d72094c596428b86860d34133873f0d460a2c6968ca71a7a110c35c825716590a2e296873f0d46)) (q (ReplayFast.packedGroup 6 0x121e411842288cf1f1441f848c869f15fc3f443499d5e08a400042dd85e24752145c5ab0b6619f2128c2db0b42194a126c10301fe2622090ca6d02022612063c8ef01ba061a03fc22f241501660598638809f14cc29687410e86013c31c85e12336016403f8d8304a2352c0638483079204846c3820f049a182489e86071ace363c4038d9709ca1acc85c424d849a13b40ad8c54849b34b41078d67234a46f444c8d970bfe363a090c05904a2352c03f8d832336013c85385f90bfa359c6cb8bcf1a59031e02c82511a9601fc6c1919b0a5a0d0c1a485330242361c85385f90bfa1394184815302b233c40ad8ccf018e3152090c05904a2352c03f8d83024212940ac8cce824301641288d4b2336178c0278d93049a083c090424d80b2013c8cd8719054201fc6c18d930b8a09346c7886d229e1bcc36d8d970c0a181c6b387171a59094603f80591b061c64150919b0bc218e402785250a660b143078d93095a333c1e4848904a2361c2e2824d100e0a2a126c6010c0617fc6b391a5049a365a145cc11153a1acc0fc8d8f0c0634b2128c07f00b2360c38c82c51b2617843078ccf0912149429984ad2266466c39f85f70c46168c6c741ad8d76489a03fc07f00b206b46c3407f80fe1c6419d8349080a47b48f841ad80b2479c6c985c50c1a01fc02c8d4b2336178c38c85e10c72013c19d873d0e7e0d2437482d123ba128c6b383c922420e7c62a8c3700961874436886b222645140d68d8f0c0617fc69688751b2d06b630686810d66201c5568689155d01fe02c8719058a364c0d6919b00fe181c6cb85c50db61d0c3a085e1227a363c2fe85e3054218e4027873f0d5e1d7430b886d229e1bcc24183c92242201c62a8211155d06b68cd807f0bfa01646c3407f80b2466c31c807f1b0e17dc20290bf230e18ba03fc07f00b2365c38c82c51b261b6c69685e10c1e333c150804f0b8a07e48c7886d10e6453c8c086f3090644cc89083f918aa4694918407f8e320b148cd85ff0bf2181402c804f1ace364c6968d871b1e171438b40598c72013c1a6833b00fe01640d68407217e41143648bda835b01648cd834f04a2181c15481ac84a3466c027852d0a6609441458aa3150e0f4c272428b84a201641a7919b0516183429685330d920aa430484e50daa306a145c34f00b2121c8cd4251869e01648cd81ad090e09440d6834f00b217840d7828a84a3119c25782dd04a10a2e1458c990551121e30182a8835b06b4027852d0a4a2a1c1d28a8d0b2a2a5c2298aa888cf01641a78639044a013c39e873f1a9e1b24559878d15610d3e0d6807f0bc2149429990f51a1d0b7603f83fd22ed094603f86b1009e094416e81d5069e0384340834d068609b46568257165d0d3e2598c972526330216ecd730966026a128c34f00fd06b602c860d00fe18e4112919b0bc2013c3a187410a5a1cfc29984ed079244840d6913d0c0e1b2440384e504a22abc54a8aa105161a3476742518a5a178403f84ed224214cc8cd81ad0c0e139431c80590c1a0f243a18741227a201c364825105ba301c2338da7041e357487a860f1b8a122466e44678bc201fc2768251069f110422291ae85bb14b429984e5041e0a2c22084451a8e35ac6bf8cad096e1f8467642518a5a178403f84ed224214cc8cd81ad0c0e139431c80590c1a0f243a18741227a201c3648bf704a20a2e6bb8dc90966369a128c0590bc20f240d687430e8244f436486390c1a201c20d804f04a2092c82b4251965a09e45d441ad879201643068639035a1b244038aab0c72016430683c9035a201c36485e100fe13b489081f9055234a46988d3d21ea183c2208d3f219633120d6c3c90bc201fc89080590d6218e40d68da11a6219bc36481f9155506b629685e100fe13b48908533233617fc27283c900b21ac431c83430e7e0d240d6828b04a2183c18486c905522aac5518a77156619bc389809a835b14b42f0807f09da4484299919b0bfe13941e480590d62178c31c804f0e821cf438181ac851714b42f0807f09da448429984e50792016435886390e821cf4244870305150aa60fc820f1a4909466658cd919be0944662428b9af636fc6e58d3f04a319bc36484b303f22a820d6c2511b7e19bc0d642518b8a1b240d686170cde21ac6b98d390136444c02b91a8849b1b6c8d491510de506b63648a9b180e07e43758d2880b301fc358919b0bc218e42928533035a016420484071b5a366c12690f50c1e36d42568cd5079212243378251051603846d4428b9a6a0d341a182691b621ae412a8b3484a3366c6b787430e8214b4299913d0c0e36c46dc84e5088212cc5f8424d80fe016420484071b3606b46b7919b0bc2013c3a187410a5a14cc6a982511a6a44f43038db11b72139422084b317f1016603f81ad0d62466c38c85e10c7201040278343069242fc12680591ae635bc6a3866f0bee17e42fe8d771afe0c2469486b905ba2dda02cc34d06760aa48b5807d00b20174822828b1b5232f46728ce903ea29f2154c33b06920b448c582a90c5e19bc6ac8cd902b23682154cd5319aa05646cd425183ea46f44048db90bfe36c2126d133217e01fc0d685e10c7201041a6833b0a5a0d0c29990f50c1e1bb48da807d00b201748228267033e36a43178d351ade33e465b8d1b1b6106b61fe90c880ff17840d6824d0c1e) (q (ReplayFast.packedGroup 6 0xcd43a786e68063010469a4013924623c400988e90b6e16c40d881b3035e18a44c2832b06521cd4460836d03f6155c848803124d923c6009890711e223a413f89229ae707d41008e049adf15642ca49098afa0f82009c9090026248a6b5d23f1ad63fb40f88e569ad7082c0f98e2092c70db43844013834e004a460c8c112c534f62a98d3c9a1711d428284e8923f0e4c4ad49099a16242448f4d61a42a425a6acd17924561d92561c6d50c761b5a3ecc1c315851eb62d1822b0f59013602687d89a9f1534208851c9a8715746a0c5d10b9e1d4269fc57f0aa618b469ec50b0b2934d61628ed4954f43d45534d3182de481c1a54d1995662ac43b98a7a9a2b2ac453d877d155532f61c6821904ce077439e8371197a481c0b78d14997b0dc439e838d04320d2c86e8cbc98e73c7c0a48e2c853b0e341a2829d19c931262798c728477013c11d4c338a9630ca0bfc54f02fd1aae0278c488b87170c3554d05809e472a662c04f1f95325e0278e869917012464541b5836a325a3c3c5050f0d31962c28cc494ff00dc53f4ab587ce2ad21a6c33f069910ce2198c6490db0cec4364c5b809e3412622c04f188931460278d1883070afc0c18118833b05bc0ce4b1d86de35d225dc16909750a5e1a3829685fb466c17e41fd809e07f2570c383163929561b88c5a869b0d3452a4a6d8b0643ac6658cc094c3160c660876892df0a74373496b86d6158a483c371120d259e0598ae092b71cf46a04951872a0d4248ac36f14d9225644a81ed0406385a483c66d1f851ac61b886b091ff125489c48bb871a0c4239ac96f0eee259a382c1231ebd16f670c81f31c7900761ab854f02f5004e39a88ff0e0a24542d88013003a16f40d7811714c11c1647f87350e0a241c4098d348e0b16c4009801d0b7a1c1408a906512a222ea48acd311a692436912859491ff1cd469a88d990260ca2464c44318a11cd64648d3512d6069448a8d0f0aa206cc0d7895b11b223fc86387350f9e24343e183d1011e09d483988f0917722ec7934d3988de123a69ac96f0ee625aa698c5530a0a4582696c70d08c9347e09191889a37158468f4cff8a0a346a48ac96b0efa259a485c36b224d242667f896291831e044b348bb9176230448546af8aca1aba483c909120e0c7448a4d25892a1d9a4a8c96b12a22432344cd250d1134ae7c481f91f7134a67cc82291d45254637789509a4b080c0f68e24918303fc4604d1b8aa614ca45dc101020622ea68bc31d0dd91ffe2ab87e90cd64812149c2930ffe3e82484c31706322422687c57f246d342e4918cff8efe25aa67dc2911a55148e32c8523215e147c2959091066e1912291c333067e4244291864499f321ec8704cf18e4232da676c31519f533ae22a844e99d333a46fe8f5f02aa3c0a674cce91bda053c78e4ce9829605247154ce584da49941334cdf991e310266ec29522bd336639b8549100933563e787c318dd333e65387c0999708848874cc588fa04c42744cc18e421c6c2df4ab984322ae265ec219213a2ae6133907b157208fa65bc5830ec932c61be8c9399260642656c36d0ea9329e831888e994315fc2ab8769085a42ba64dd10b111d123e2a58105091d1196092846491c70bdc471412b804e07c4024812b0c2108ee11a823b06a132662a985950a524a2c2564c978bf2428a648c57f0d45322e0fb9146800b0fac00291a8885b17fc2169090831f063c31d86f50cfd31fe03283da98f718ec30085be98e711bc2b584c48f0f15f43c342078ae2081c2c74c6d8e5e07ec3944c69807623bc1df85dd0eb1319631e8087083131561ee85b3083131461f390e3156931366268efb0886408a626c441088a3bc2624c03d1d0d30fe3a1873f1a8530ee01a83b88413013c6a382091a1529fe0758a7e97f7013c102821118892cf60f6820318912ca65948bfb16721a0c59e4bfb8d1a1a1c60f4b2997f62ca43428bf6986f17e43944c33820205e25e7c38d04320a5427180d902e20d2c675801f1876345a0bfc365012e05fa5bbc0410c721e3c70547af840a08a43d740a9814a36f2050c0a901412c6e537831d14f5048612681209573176c9324aaf802245b2556cbef0ef22e7a548c3931f692a2e2bf8764950b20442864a7d872242ba536c0af047d297652e8f99041a384252ec201040638c24c4c38b08c526167c38201040a07b47e9494584020002436c34d10d9227683080009133080c0f682051c3d22567c181f71c0d222623781010a2e2032443c11b030d187627e861c90eb0494404486f8176023c072486d809e09020bec361045e05f2433c64d107121560aa8f04901715143c6480986ae46223f8c29519650cb6237832c8fc331ac0808c748e7713e439d90c68d770e5435d47cd8f3621842c747b3820646123c6c58f108e32e239dc7cd0b1d1cd61c3911c8e2f0a441564713809e39f2387c66b24351c0e1b8866d0ea51bce1b8904c891f340c86a848e8ddb431c0928c928dd7115490c46bd8162221235dc69904d91ac633688548ac7158c05881868d5f0dcc0c346899f1e07dc70a46538ca220e230ec101225d186630c844908823b7a30ccfe308863b92305c57d09c917ae2ab91608b8b08140f68fe689cf15f427345a38b9644422d0c5570a6715f42ca44898bda1222276c2291d7512f643e87ee8913015c12a8889228d) (ReplayFast.packedGroup 6 0xec83444d78fd224ea211c1a70845121e1ec83db0b5600341dd442389ae121c21184351262253c27f88c6884706940d384230afe48dc468855919fe15dc2a384ff1b79151e47e89410a8e235a2bbc435125a234c49588f9117e333c6374559886a135c0d285810ab215dc49684f5125d156648e84230bd61d6c4a1855912bd1606211891d0afe35ba2bbc4ff09f625322a3c4511279135e211857f123a154c2ca442392e2135c211891d108a236a26bc4d70aa624742c04423834a10d41d183a111aa151c49b88df12e6252c0b4837d117a069c39b8451127a353c42688cf120a1f2c41185ef0fba0f442118abb11e9151e21a85470aee11443b989488aef21242bb881f0f8223541d08423084a191c04781a7119a059c0b488b8909315ec42448cd8e720e8c1d088050f9e23343b988dc919b26443b988cd129217bc3ee80c311e624443c789028aef1ce446a83a3074238142bb48d58a9e15340d388cc8aef1ce41d183a111ba23542a68577034e20340b388b8921713ec4ae48c58c0a0b5a461c3b9076e003474a45478ee624d226bc1a5118a1ce41bf84d70a8e235c2bd816907460e840d388c30a9e203449387c1029a00722a3c1a7086a242c2bd854709fe22fa485c4ff11a5151e1ab81670a8e1ce41d183a1101a1f0463544d7918a36f426b877312d923164ab88df1216233c462843509fe24da485c957086a24dc27f816912ae151c21a893707460e8426b89730e6e252c45e8451101a207c41d84250916123404786ef01ee242c48944d7886a0dcc26b863691a30dec1be88d0923b2474278895d092625524a1c9431171257e4af849311b9247648e81a71195247628284f1123936f648e88ca918f36f44634e0582d215ec4064dc9876e26542ee87509b8b3c242464dbd918a253a243c1a7090d124e2ba849321f2431a243c95508361df449d877712e2232c4b68dbd1b8a121c487836d12c22402243c54f07421f743e386c1090d37161be8947127b030c49e4dbd886a117c22a892a9577023c55d891292c30e546504435886a25560d288da9287231446b493f82721c946b649298aae165248ec953118b0e8c233c54b0202119c63748498aee235221ac91d118a10d442485eb1251247621a88490bd6247249ec39f074215e48598192923b0df446284350aae212448e84630a66258248ec8c5034e233c21a87cf0f8631bc4ab8811074a244c49f80ff0039231642484350aae16542be857b0716069c48e893d0a96231423184f51b7924f649e893b12730e944a9491d9092069c21a85570b2a15f449e857b07161ce40b483a3074214743eb8939123a118c1d2894c923b1ce40b483a3074215ec28e87d7101a1f041c585570b2a15f4231891d18de231249cc463127124f64248435108b155c2ca857d0af60e2c39c81a71196153c493812512b910d621a8849127a25542ac85530b2a15fc422854d074a24fa422c93d12aa212421a85590aa616542bf8961024a15a439b892706fa24a22acc73702d20e8c1d08559108a253446285490b4a1f044068579128521164a9857502d20e8c1d084f519b221122acc7370ab216542b4857f12ae25844948549024a0df44934db198f61b524aac4350ee6249249ec8490afa16542ac853d19fe10d449e8579128d24f60b489530e6e0e8c1d0880d0f821694465492782d20e8c1d0851d12331f5c0c84435909205a41d18db112be15f42ca8cff0aaa15644aa893d119a0404493801d0f821f2c83189490af210d488087391232204c4b94dbf8af61d826d8cdb112e615fc4248595124e069c2a990c7119a33544aa4db18aea05a439c838b08c61f3c3e88db10f32124c27a8955034e23342a783a5127936f63e88799092521164228492923733643e748bd8af215ec4a548498a1213c41d18dbd0f5225742ba849310921f5c8638dbf123637144b88dc9117a152c6e5c101091937262ba849310921f5c1b98ca106ee118a6e2c575092621243eb898892371424285895d09e215d424988490fae431c48d4dbf8a12142c6de895d09e215d424988490fae431c48d816907460e8466c89269b7b14246de85790aea250a6dec84509e2124c4ae4c2987223282249c3a3073e0494262449189221454249412b85c604aa3b8cc290ee236ee3bf877918611dc66148771179134ae2e28d2a9b7308cc0fe40d781ae067a3b8c771179536d614a919d05a92e463ee8b9119f536c61d083a31009369e32f85b09b430c5c18c8b529b2f155c3ac4d93936626dc3b789b89b1f12dc2598f5c9b173fd40ab8f1a9b0f38a40fa8e189aff0e548424d7b81662a226bccf5d1ece12cc7b045318dce22cc290853108760f2265ec205037d004e0098cbc9a63004c6984a6180262982536c01314d933e60098cf898f7004c63d4cc180263302216c013085932860098ca0979f004c5e740a180260282054c01301511c5600987149a3b004c68e4d7780263c4a6bac01320b5157e009855e9aab004c6bc41078026041a655c0131aa9248e0098caa90ff004c43f40d78026035a43dc01310f5241e009921690a3004c42848f180264942474c01324992306009925a8f0b004c9254109802604223a7c013240d092600982488e6b004c8c645bf802643f22dbc01321ed16c600985be803f004c00f41b38476072a029c053239906c63c28754835f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3438880bf01820f042728c3308e2144c04a891107c624e2772c77518333b9460c8baa9de30db437e875298330e5c4658a610cca1c2c39087cd13ea15042b6858f10ba1f0c4da89eb0fba30645a94b4d82022d32772c70b0ed61c848ed8423175627d43b586810a8215b42c7885b10be209c3de844f0176075c08f8813136a2dcc4fa8bb30202057c76bc31b14f53b561b687850ea53b3e32e82429d9b1a145d44ecb84aa05d2760c255089d3aee08386ae991b041c646429f853e3292443c8870d4d3a8e77080009d2b00d41df45bba17e16ec120412b8be604aa436c21903be21b416e41b18e7a486c2b281b09d271a442d841e583ca45e42fe86ce993b30144f18c9d182d224670f8628836306c4496444f8ada113a443c21d112109be351822d04dd13ae27584e522de11d44434e87939a2e045b08b371cfb0e045c84e2d8a8214fc5f24e25829e3dba70fc3d30bf213aa475cc4311d6103270ac34501ea452a4b2d1db12c92c262c18b089c1710342e991189c0b11ec0de4dd5843602324b2c9650d41373e38f85b092df11ec4b7406d87aa01b2685c24519e219e24b7c71f12dd257e4af820d1a1521b63a0866310d936f62d58ed69adf35b481c86b3208135b635686bf207535960b790b49a871b5456186a697f72fec62e4d2f9baa07e46e74d0b83ea386a681cf311c8605247b74cf1848a176c11f49b7919633042d88695196d0d7e1af835d136d085620880c304291dee3bd8ceb8f021dfc6164c9d8ada18723bdcbc30ef62f223bacbcb0eea2f0a64ac035081931b62c19236986b160c330867315ce33048754c198e06232c45e878495db08745764b5f8c0a17e42064b49998232da55dc5611aed28fe43f8a6c93b3150c2a289b692e7151429f89ae92e32da460b8d0313c5247e10c891e92db00d47db494782de3252053c947014e007a4b4c40d0ba60efa4b2c21d0489254639f821912a1257e71581f71f9d2576573808292af1904697495392a636845b949539b42254a4aac13b0266007a4a9c31d1691253e18c8b8c929b047433a494b96a62f243778bb28cbb0e5c32e866914c125262908ec0856f0d1415b4675852a0c42331c6750cc616c24a3c947003d221e290847d110d035e1c980d6928f452c8a64943803611f47a1411b801e046c35749418cda41ea49ec4fd182d24ee27e8bf4927320541e74433886614ea49bc87b047924d600b800d023524ce6c48c189263214436948bb83be22ea382c3250e090a6e14d801e925f1ddc611492d8ce619842d8492b8ee6308a493c7950b5124963bb89d8923b1d0486e49178eee28fa489c77718191e5e43d870a825b04b43cb45a9825a16a23cac12d0f29244609690f08b4f04b42d3490f86322e12485c77d0ee6307a482c77d1835240e2bc88f892032cec4478bf891fb03fc0808b5e91f30e0c09188f582024492479c3a50a22422a46fc99918d923768e88cb891b7048c5c248d78bf21b52172c7cf0fa21e4c3fe82e4912715e444948d586e23282466c8c10dad22e627e878c91271a1c061888f216233aa422c56f08a6104444780c30d1a40b240fcc9d220115de2ff873d045a45d414a8cbe8a47181446a44c39982141a249c58306660ce4857925714c1108e2c184750aba1cf43a890910df60ccc19c8a6124aa42ba1d1c5dd076d0e862e886d6873f189436b412d924a207c2118845092615140b383a3073e0e843bf877912da25c44a3856d0986163409686810d2a1a64348844b120220a42bb880511b6148c5308665119a1f362ae85bf0ea1148e3858695084616341cf88d51ac904b621184c3103e21143bc89710efe25b4857876b2112148c2c188db0e1a257445c812d122e21ec6a186d48987108c40f877912e2251c2b684930a8a224c3e68681215e42242c1870d09862572449c423108a251c3bf896d09260e8c2298457127624cc56d8d1b06da1ba4487848f1271207e21188450d520ccc492877f0ef225b44b8881f072e0e5449d88db1202224c2298946912715dc4a344c38926108c2a283a3073e224c26148d587c243b403281d6825b108c2b583a3073e04b2469c55d0eaa1d4419a86710cbe21ec67c88b310fd23461c8871d0ed9233e23d8a5091971a4429148c781aa075a249c493084503c6078870a909303dc357418786de02bc0c344cd8b0a23c40cf44938926232a096c12d10ca43e4266449389262124466484d9982298465b83950c021a82424c493109a212427c896d12e2231c4ae48cd89fa254a45cc95d09e6254a249c493084621263bc89248223044466b83cd1109124e21188cb1172124c4b6897106e6160c49288cd12a614fc47288db0ae21e044b4881f1276486c32c866519821d944a386811091233646588c7908a22fe90d86370cb216fc45ec69519e1141e2c18475072e23c444b819f1ada13bc28381d88223159423a86ff0222141c25644938926257245cc423109b1dfc492442388462592424c4530f99033606880cd003d2116492878112d11f361cf83a10f9a112a40fcadb12d1124e24988cb0342236a249c493124916062c083f907fa0fec72645818b0238ec2028e3c8b03101c204901e83a7074c0ba4577870e24f2211c4231249156620985b089af30d431344358afa342a211c91d084610d449981a511b615642be84d68ab3257448584928a8f) (ReplayFast.packedGroup 6 0xa2c24940b5871a05ac10c801312b602d406780d30535257639e816b06e60e3414a8351043e32bc2b281df03ba35dc3c28ebb020e19946da4943815e1c42084c1090df61bd406981dd10a209aa4a0c78117562b4c43389b4927f17bc57d4759872a160c91687690e361a7439e821906e21d644968d268eeb16243ba8b070f0230ba3acc371072a086406c893f0a4e000c1a586470156417c3ac8083038a1bdc43f493f872a086461a878f20be02ac0e2895c927329243bc8a20910b1504442881111ee278c49f85ef15ae31bc57948f78ef22b4c4da8bab11ee2eca442c5411272278c442893f8f86217449dc79b0b1d24e63bc89b516a61ecc5d5431f96360c7c8b344fd8ae213f247bc453017d22fe42d906322022e2245cc7dd0bde2b1a45ac01301be1c42442c7dd0bde2b22430c947003d21262f7845d2259211e229912c8f67114c405479b88a6301227ec4fd0f65074e18d81d28cd319a447b42578f36095c12a8ede908b180c54048298c461b5240ec78514a1203e4e0899d0d1a277a3e9ca030d0628223cdcfe304a63bda3c6c6531755176e39b8d4e8367176c0d9444f88a6113a39dc6c31ad90ade1b482b68e43171c65e47178ef622d21afc35306bd1c461b88940864f13e4193418f8bae063a32ec369179d16162ba873a89630dcc655426f8f022fa2088c3791711021e0888087164a09e4546424791961972043c111010e114c329808708a609bc088858b0b1a1de482c8a31165e30144098b7f0632048c2588cb10f9e1f0c2c289c30336091a2c2c357231203fc2f7858517e919761b684930f0a14843a9866511d23304528426f8cba09bc088868f8efe2fb232ec26f02222ab40f48b2504ea2b92137c26f010e114c08886538efe300a137c08708a60444137861d8ef230122c2caeb20a22d72137c08708a609bc0884513848e2cba096c12d1039124e1b687850ea9057e2298baa8223021c5d58453173d025604a8b9d08a62ea204ac45b08c22e62043c08702221dfc5a281110ef2021c5a3881302221e040438095140e2c945a08b0d06fa15040918b2f040e13f459b855d084622fc3798647133e20e455f4111962e021e04a80870222057c10ac5890ee1057e088877f148e204c2c1877f17da2e344a78c030ae244043e887fd0fa61e6c09180c3042a113c3868eca82231e043bc811114921e043bc8aad185e057c2ae86f308e1057e2a087790ae224f42c7885b20c6223c60241118222057c23a855d0846204428988cb0cca124c4db85b51aa9144e2b888130b062fa45c48b65103e1c3410a8bfc82bf0444409858306f638b40af84fd12762f945c0888f0186085418c81230fa61f44386879b0ffa3b040ba415f8ae2081c2c7812310b6329c5bf4111948228b42a0905d02be36442ae86f30221057e2c7815f146e22fc40889810f1a282a0afc85d0f8631bc4c0819b022309d44fe4087810e2e8404a858914421dc45cf83871026057c5b98123040e27d45d585710b121dc44098b7322021f443fe87cf1042160c10a870d15c22d4c442808f101d021e2c2808717962ab44228baa810f2e7c2c18585070e1cf404a85410a2605ac2b286372436175c08885df1786232c4db88bf1286443420c80870235177e4498baa8223204c08889f5040e048c5b94513902615c428989f516e626d4408910111ba2d4a289c54110260e1c2b882070b1e048c42d90630a25161604a8a2082bf025445140a1823e04cc0af80a11091144e506888f16d90d763c08b40817f150405f40cb8bde1f745604095812a032c3bf8b45019616243b880950f021dfc06588130e161dac4a78b8d185a1a44660835d098709d457f435d97da15041ae81a10cba090c4f081b7038a1c5c5b340cb812a032c3bc8b4701962ab404a80cb03421de415c847184ea2c0215cc7810ef20ae4236c56d18090ae62a089e3185e1bcc2ae893d182e163c4238c6e81970254065826f965e07a4123c27515d5032e47280950ada032c3c0870b137a2fa4390871b0a8a26dc47484231de22f9445c8b588197239404a87810e161c6c39085410ada07a40658b41133e2afc47480970846187459b40cb8ed61a04385871b0e42204c2a0856d238a26dc4748ef10846254c19280cb089e20a43cd87c310c2163c27e8b610fba2732065c70d019602ec0eb811f09ba3a1c27e82531fa107a6385871b0e421dac1cb816d06e20d740f48a55125a1d4c137855d0c861a3c08682b9048d07a61ae839711963b3c38185df14c102560d08bab173e02540f489b51792194c56943898b1e21743e189ea83d302542c48771012a2e843bd835d1d9e06dc0f484f113ea24fc4da8b73043a368438b8b5283d302545d0877b0ada163c42e87c303d226d45d087dd16a507a61ae821d03d10d761cb80ab0146037c266421d86d2197476782450386071410d821d098507a604a8bb3174226d41b4865d072e18740478ecf048a0714060c21d14c102560d08095173d02fe04b861c812b2c5c60c85410b0a3b944da8bab179615b4346809516e631f405d844f10521e6c3e1886113d61f742c7866d16a6335c4fa409587121ce44da8167012a27d42ae88110de62d4c56989eb06ba0a440f440958a820e243468739082215b40b38921095e16242c7878d10b621745a988a9104e20343e188110ec2113c225846d1766)) (q (ReplayFast.packedGroup 6 0x32e8e890c6818f031c0d08094818f021c3ac81b1018e26d423085410ace15ac27c858f10ba1f0c3d480cb0bde04dc4088acc818f06c40638541010e26cc5dc8ad10ad613e40af41b18eb202540638087036211844da85410eea29542ae89e9177615ac2c7885d0f5204dc5d941b1818e2f0a05ac0b5186610746e2415f8bde1f0c42e858a81d3210c59040b58f8221043e240959442031c0af88a30eb2486c31b85d70c8e0dcc0b5873f0a82021c2b880b50cfa18fc31d809508c22eec27c81250b1e081c42d885d06ee0e1c8318843104242241a887e70e1a02ec263851b0852023c35780e905fe09c458b40959772025409284f90ae21cfc2a0858f040e216c45f8377070e418c8708351162a1f9c17f9078816b057c45187590a82021c05a84612436198431b85d706e605ac6c28bbb024a081c1bb838707062c5c5b9821919f21a740d840b5818e228c3ac8087177218dc3748541012a02bc35780f7024a13e41038327070e0e0c5d88b15016a2dc23acc0c70ef5162e04a858e8acf2b3c4338ba687132044578415f818e1dd209ac0ff191d031e09a815f018e0674043815f018e361409a88e50e161c343b586950d22126c2a083890e5e02241b685670ad61d64229858f10ba1f0c065858b13451d6658789ad1696239c5b643899b0a150438e887b11d23bc42b3856b1756114c1c44567974e15b43d9419d8ed61a54348870b0cda1c0c40187cd0dba0e84384413582be031c043870b0e1a1dac34a86910d02126c2c3816d0e7e15042c48d850f1a15b4229858f10b6217441387f90f86113c05d81d7023e06844f5813511da25d43978b7308321b7437287590abe2d4c2b3836923721a2c16841358ed61a44385887b026a04bc3a786690b162d4a044c76b0d22126c385839702da1cfc36e86e50e060d44111808911bd031e451819d06d6226c2b2921b0c6e2044063489b810e057c451819d177624e434c823d09f215ac1b5816b0e7e1504510878d024a114c2c7820710b60e0c8318b730fce0a7414a89ef0176087c44d8cb5191924e6043893917750676043815f11462eec0ce856b127624e411e870d16a62dcc40f8a20927724dc48ec14109f21624434c3731196254c1928f610a1a14446aa8695105106765dd84f90ad615040ce8699047a2224386878d1442114c092858f10b6418c42187e7099602ec224826b060a3dd20cec39102d61cfc49c819b11960dcc90d8665023733e434a819d1aaa23a448e88690236088a49cc4f90a822c5c3c6893b144124de09381251419239e0938e7c9113232c34c9237126e147c3328d410d9d1ece4d88b4f0f662e9a442cb030fba267a420c83f02ce22220afc84103422f2c0438541127236145dd81250716057c1034841810e210410a8bbb0ad613e44424197832e0392420c08717760854379855d0e061ba4336921b108226e45db810102be0c9a420c56b0a821ce44da8bb302ce040447383272482107490f8840927704941c38453040d05d618c817491fb232c49b8665212123de65f911a91bf23b40eb489791fa269408189c88e031a4c38048038e06232c385876b0bfe1e1235dc73f072a036410c83690d7645cc0678d310e9e3c345264759997233ec1c089968e031cfc1b4887104360e4414a816d021a1d6416a86f90e0223ec43d8695112d1d66089810b124603340eb46938e7e0da4438821b07220a540b6810d038a070c43d8923112e25340eb458b997226d22b7c5ff11bd12c610f829c88db0d541a98ac885730d1419b82d084df10846e9413788de372a050c07901c9021e0508087155a160c91b813184de2e7a088c9bd0fba2d62050c1110142114c2308bfc8143021c088858d0b1602841c980d5190204c409b82b9100606846368884857331b410a41118142021c15c839301aa320408f81a118fa15042c487750e2e1c2c3b587590e3621fc4a08afb02223bc43238bfd1072276a088c7750e161c345e181111712276c5c88b6485730284043839301aa320409b81a118fa31b415c84b1042a11b463689e318da15042f787c310ba163c04b8541180a426c64e88390c8e1b4c08486930f9912c63bc89b518da08542b78779044a2eac47b88390aba3294323833721210ae61c980d5190204dc09881a118da12c449d865918da162415c8770927731b42c48ad710061dc2258c39301aa320409b8c7d09620864652481d92ae207420c488b8ada15bc5d648038e9e1c4232ccb0109631de4569429d871a4502050c0870b12228c0508583072a31b461e87690e2e1a6c34e84b081431dd405088a31272021c2b8829d0ef215042c4877106e6486c32c893b127a064c84d429d810e15c42a085890ee20dcc90d8659053a057c2c7429d8a0227d45ca81939aaa042634b882881431dd4451893910b6418c04385712202280c1be819301761de442f87bd10ba20840b585890ee22e3c39e8373128618dc90d838d0c8e19946028803053a023c1a886af043e03dc084893d01422da418e888b02c5280e5d584530b121dc490d864710ba20842a0919917550dbe1b780af20f626dc33c41e183c209aa4dbc36f043202bc678495d8432245240ec22104d102861b98565071a05ac14a895d195e02846bb88e908f61c7c40e40a1852a0e3434b872704d619d418480d3062602824cec0cf01a6007a14dc5652436) (q (ReplayFast.packedGroup 6 0x93e3bf8b42831b05a409182e5031a094c12787fa8cdb1c644b3465789361dc22c5c70b0ab31c8c38e88c1071d0d6e148873916160d6c3e744a59a5e07dc1088e9a872707fc764438fa1b60ec42ac42ff866a1eda14fc06121a2001a0f4ce4513ce0fac71c41e5807e0eea0cec069027d064e0078192828b01ec03c801e81af035c0a2815902b637d20a2cf3d02aa394206bd00b1e4a055c71940af81d644fa01cc75906e21cf401c80af02da051410c8a9101aa0e4c48f89991572099c06c80ab0e9e180c033892d01ae0bfc28f907c828b1d6405781a100720dc439e8657188e20440f4866d033a1c0c3798c630a42147c358829f065207940a284a5071e0cfc12280a311e203d43a780cd01c61b4c36b806d23dd0e3e0b6895b071e086c47844a58b162e1a1c7c0f5019a067a0a2c4a522120904121833f02890a7e358887104360a7c1c746b1815623821c7c21b071e147c29089231c2a03440cf429f871e129412180ab12460a7a2c5c72d185614342c5900c853f0a54163811722060a7c18341e980721d6405781e918ed051606f819e815f1d640a28219015e06a2326cc470cda200c38140af815e159458e8636828b05140d440c1867e03020a2c7590aca1bcc0a245678bfe16c214fc0170f6903c6293852f0c9a280201ec00d022900e63ac8567007a250c0d487110d6200e445a821902da03541c9829f123d00f663b803d0ace0e543ac821906e21cf40d480d50b0e03c201ec5670eb202bc3578219122a00f44db81cc9053037c122458b94e224ca2b3c58b178105165e08567184d02260a2836d0ed6091c34a808890071b4c37b88508a3b19ac4658adb0f9a0ccc34a851d21111bee2ae87510da61bec37a88508feb251c05447b395121cd43b44793a3a2336a1adc35b0fea22943c942718d3209c446b823c8eb32f0457c827f15511d4e00b800d1d7d1c0638088d30cbe19c437a887f19f1088611090868e0b0db4087442d86da10b4848926521b11c0643b88d30f9a1bec34e8cf88d9f1b3c32f8671147e330437b88ce8d9f158483e887715761bf434e8a6c8d1f197c338887a86230d4412e83108ccb19c455d465389ea4622326c42d0ed118768fd83108b172cfc13c8aa88b0b0cf4193c34505323392138c8cb047a48dc28f85b6848f22f4123414591960c9c0a2872304e1020e1b88219048241ec1ca873f01b20714041869d0d362b9c2938d768aef11548cc4567850a09f45324541879a12843a844d18ae648ea116d0af0ed23b642ff822d0e5e134492b452386da328228ec5f90d9d146e2a984ac8a2721ec2cb44c78dee23a20cdc19b07b112e64ca90e90dad11866a086d688bb333c2f744538a9e193404b85ef1f021baa0f4c3970ed61c2c0b68c4715ce07a42bb444f90f61db221fc29505a910762a78fea85ff318c67b429d86560a7419440c9801e0034064419b8c02187c13580d307b5064e00680da8237044406380bf010e16241e288e5023605045f384f9065a064c5428b7d173e0c641948f60832702fc0638111078a046c472808717ce0cb448e411ba43619940cd856511960dcc0b5873f07220c9c47e811a822302fc09880bf137a031c05f808711461dac34a83c50222064c1b68088832715145f384f916fa049c18b8b5882230f1404388a3018e1c2c291870d0ed61a4434a854502ce02fc2c482ff0e3a2f9c088819d11d215ac27c87c10f861f2c3e6884310ba143408c81930b1e3cac79d841d087e2f9220eccd1023e12e40eb851d01be10f473d822f15bd0f1605f868f173d022638580890e5d0c5e18b8135826a1f72196c127024a283a193c8cb0926057e2d5815e85ff232c3b5870b0d2a09c638e887b11d23bc20c9c0ff02022d5a0afc69519f104de1e283c7124d03a607487c0818f2ab405fc1370342021c06380bf0f02306c3c08541148241642c24137818e02fc3c08541026e057c27c856b0f02162438b89db1022304463787c310ba41642c7415f89f215ac4ed8b6520b2202a09bc087018e02fc3c08c1a817f021c063813702be02fc13884f92436199431b88e5119616240c98811150a1e1434a8cf9028200bc67a8cf305fe1174229882917a10bfe27c856b0a8216142c78a31065a28da0c9c27109f215ac1b988e50336232c17f845d08a62f445188b5d15d60df4092831d1926040c13a8bf503262cba17fc27109f223940cd85410b1216144fe8275140e22240a0802f10d109c690d866506e623944658541147a0df45fc845304e236246aa869519f205045c28811121e1c12138c571040e163c091885b03632e148318889120102fe0af8137018e021c46588a30ed61c2c24d8695017e15ac27c819d03620db43c287530cca23a443d8088836315040d8858f08a6144a0d8c85d0f8622e44428275132502fe3b58695119627545fc819d0ada114c57b8839017e191c3e68c0882bf06c40d0815e836304dc06387790a82021c4f18c230ad613e43cd858f101621745b487c3102231bc60b415f818e057c229861c82bf021c06387790a82308c2c28a48826f04dc0d08087018e1dfc0af84530ca5057e2a08c210b0a291a09bc0c70efe021c6dd88a3184213e42b5876b0d021dfc2a089e10f1a114c2c7880b10b6217442f8b67104e1f0c3de844f1fd631bc2f780bb011e305457f81d70e02047c072894f1a99) (ReplayFast.packedGroup 6 0x1c34127811b016e2d4c369881f0bb2196c67c8b72818f16243b880c70b121c3c35e417b82f61a8450242158e46085227bc66f12ce1bf4059878e81071cfc1ca820701b2020c4ce86470ce61614001906c819b13dc06641a3871a068a32bc6570e2d15062ae85408e231c444da47258af2326a382c54b189d0e7e333839e88c3195423046fd8cda18e235ec77518ed19961be8664840f02ac103415f8b66057a0e1c2a10385030615080c0817f106c05f46af9f7a0002350c17b0fa513b6276822f1d1d13b62768fba8d2715ac2b88a1c8d1b08141018e4489e713cc608466984fe299a332c38b070e2c62322c26d03be0d3231fcb45111e300a066c4570199177e302849e8b4b3ddc81b84b52039162e1a686448b0f00ec54445378a7214da2b6c647000606f20c5c18b088e13122a1c495037914c60308cba896305c42584327894214c214dc5430a8a278210fc20f041a391205bc0b706d20a840e182190b12041c17490450e2d041e08d835c81ab1cfc1ca80d906d202cc06a834b12a103561b482190166033c103824519e20c9c00f40b781e2046c06a86bd01aa02dc07886550542070c2c4877112d61a6491b80cf0162041c54486d501a647d420480e483c3077c33a40f183c20f140f082a103860db4063821f052a0e540788caf0536044210fc1e1018e021c15081c302220a6c6be88f683c3162438b82a103860db43ab85610cbe124c06780d501621dd475d869d01a6078206ac0d51145033e10f80cf082a0294046432781a60c9a2b2c5ab0b5a19922adc64b0dd514c631c84a305a50ade1e482b68a1b48a4621450787d2407a216ce551bfe130471d436b8a42478a165cbf30202270215bc03f05a908de08488c1073e24c2019c0331f65043e7b784c120250356087811b0542070c08780d50b12195c1b6866b190a1bf437b8851199609ac36885fd0f09043e2c4810f0e2d081e10c83691e19043e0d0810f022107ee42a8dfe838707ec06081130112070c2c481a9046e046c27c896b01ee0e7437641c3840e070c08d4207846e0e1c08d8655056e2ecc27c81251f26081c23187d10f321f3c0b4856b08de312466c843d17550ade32a8bc8846f0adc08d41fb8ef607ec174835c83f71dec3ba80890b1206a41b680c1022602240b5856503a618dc90d86fd0dee0b2c1c881fb046e18fc3578cf9058e10b2165c4af102218dc1b68141070e0b2c1aec0bf02610b2e2b180b101ee0b2c25785890a1a36242b5812519263a147a6839d04522b4a0e9ca410f02288204ac41b012905ee0bd868d0d0e29120bdca330d0a28ba060c0c1017e05ec0608be682f7021c060c0c102f6074c3bf86551841074e5dd80c186ba05ec08981d30caa16243b880c10eb219543c68571111e1f3c83187c310b60daa060c369208a02cc33480c086d719544ec85a5074a2e5422b85010b1d074e32a85890ee2074c40986bd0eb22dcc4fa836b070e15c42b180f702463b5c649435d82f6022415bc655049f28843bf8a46838716240e1421d8d4e17dc36b41d38b061cfc1b58563016205ac576866f208a259c33482b719820cfc165853111f61a543b641c38d7a06a20bdc113011205ec60d819f8f022eea0bdc17b010e162438b819785d247120bdc5890e2e1e04510817b0bbe04c20bdc2e904ee2b4a0a1c3910d424222089c113160504be0ac81532249044e089835d162d044e08d865501a320e458b40898112093c58b40898112093c5a940cd8786404a044c19f049e068408880cd0f6e068408880b30b0e0e5c0448967043a1a4c0e181431b0a065c3c68b730e1615b4386879e819b06840888589019a044c06881a1022205ec09780a90b1505ee0d0811101121c946c289730f1a1dac385856d0d2221ec2d287c310ba163c22b83a7172903360d081110b120334089c7050e2d03360d081110b0e1cfc0b6858901121e344da8b730ed61c2c2a28ad50d221a5438688410ab6141c4ba872f0abe1b7447980f7022605ec06687c1023e1fe40e98a7a90831c2c386876b0d2215b40d08111072e27d44208a610f3f2ecc2d28bbb08de1e7a420c1a1136a1514333856d0b4a1f0c42e858f08ae0e7c5ca40e981d231aa066c1d703b603322d2cbb3179216944da47238d1a3b3210ac6871759067e0cf82148a6f14dc4fc424f849e21043bf8723017e2d6a420c841049e211c3c08b6508c31c2c2b08d1b0a3a19ac36e84610e11211e127874e9083093c3bc8b688f6b44cc4b340d181a2339a127c24f03420442127c7b51082211c3828781049d211e4208089107121063bc8b4690731dfc5a247b781660da4385876b0bfe25923dac7b503421edc088480384fa09e455547b78f6e043e1b6810e8ff71df44ed47b799d61d643bf876b0d2a161c1cb83c5016619bc4b3821d0cd21b5c3498c211a020ca4558862d080a2e344a784f910b11d663bf84c2899b023c1c74197802e0e940ed807d032d08761b49045043619bc35880b30cd22bb44b38587072e087466084cd22661d6406683f918c904be09781da8e4b0e5c63e8b090e4a04e44a645078b0e1cfc0b68c89082a104c1d88cc10766141a3dacdbb033f1dd41b68adb0e45050e06680e50286067a3acc4cd11e213bc23e80cc8e9f1dfc5b3472382222394063410f821e2b6c3ba453f8a8a14fc4e647118efe2782172c8470bdd)))) (q (q (ReplayFast.packedGroup 6 0x41ea11ec00f001a081c06d422d811a051205ac1010a9613d4237857502d202d2113c851069a09b210bc7d50af622ba0e9c5cf060506e6511876f143d06c65de876f177106be3a087430b61067e0928652832f285c3be8a2a83170e5424e416d8baa18a20b5c3331945059e694822b045e3a220afc08700721dc2063c0c7147104c60438b3e8237046c098877d0ee630ba098cbc30ede2f2a08dcc2d18621ddc5e44113810e2f02083c773182d03463be87731489030639180c0819b304c1418af2818f1ddc51a40c1962a1a0c58740bf918210ea05bc5fd061902564ab853a8113038400540878b12021c35e877101121de4083865505d21c3c68d8b690cb211b44f186e9063a32e407f87c50fee0ac40dc8ab28113022404385890d7a1dc405f888b0e1e26d411e83a50a022e52044c0870b121af43b880bf0e1e26d432a8b5319721f1441f80ff1a361ba45d989f50921021e0448589010e1c5c04a8781183602dc06380c116c9031e04a80870f02162438b80b705d22bec1aa80891836204c5c483790b060a841488315018e276c0b38545064a065c65c82ad072a1e7411582270ed20cc40668d56818f021c04a87810112306c4098b89062a0a442c48717016e0ba457d835503420dcc31b81d30ac61ba42b882af220102562c480870e2e022404a80c7016e2d4c060c6cf0181031e0448087012a204c06380d103a615c45b989b511ba4402068c0c70b12021c38b80b70ac20a8404480951026160c0b6870b072e0c944a980cd084604644fa80f11e3e08b426e88c6819b19c432f8cc0818f02dc2c480870e2e0ba41508089012a204c2c181a106e6486c05881d30ac619c432f857101ee21346608a6109d60e5427880c6816f021c1ae4095833e2ee2043c089010e1dfc05b8095023619541748b63158e31b413a8112812b033404a8c20816f021c04482a1016e232c08d851d15b6346c23082e90e1e19ac29f83330dd249243d9808f02be302451e8af713aa43bc67681b10f8102de04380890efe308463680d105420f1433684c2810f022404380b70262091c5a94131969e030424d864d0caa20441388693159e2e6c4f48ba705ca26c2043c0890262232c5dd808715b6346c335833302bf0e845304131854202245dd8c6d102603445b98291070202fc09889d906be1c440b38953055a32e40db879d12ce2b4c10b83310e6e2f22098c0bf01122eec4098b7318da03442c1873f02d60684127857109fa207c5d9870d191232dc3b4878d081e1a0419987250ac6163407b9184817f022404340b7819a2eec04acc6d0181021e04380bf173502262c480890d7a04c43c08095016e2d4a098c095011202dc5b2411186ca1cdc092816708de040463591250f82418c42184d103161f9a04ac111011202542b584f902621e045d5829b136904c62c4871706ba0ba44ed8afb02be2e243808bfd0b121c5c1ca856b09e60b940988561182234e437487510eaa19c434790e10ed221fc29481ae85cb151417241c39432114c4fb415f8a8a057a088c09502221e044da81c30ad613e45a9880b08b62eaa14dc45b101504460888089032f065c1ae415f89f2057a0a1c33506150446044877a820b3d140fc8f4e811302540a180890caa0442044c143011202540828779053615743798659022219ac13a86fb168d0a6e082809501121de44f1854516d2050c2b584af182e3d5c4b88d390f861ba442e858f1a361de43cd8aac820b050c04480950ad613e44da8105022208f611e83a5172909de0788b4c847b15743798659047a2ab413b8457175509de2ae866b0ea21bd42a286f30cb2163c42e87c30da61b5c87785f7099908f62a28848831307dc7c241058286025425781050ac219ac3a886e913d22ecc4da846f031104160a18089012a12bc4f48bb308de26d408286590e061ba40c4c48f16a5041604a8089136a059c5d9846f095e27a455689730ad62f2c39c8b53020a3f1c3e087c5101a20fc28b41438b1202243b840f181fe040c4d740cd8e9e2d4a044c089012a0622044c09501121624088846103510226066877f012a15ac388824f053613e4088849b0ed60224348878d1016057c22b80f11719033604a8143019a04420a1c095028615142b584f9049e044424d876b01121a443c6880b02be115c5b980f181e20e7c3cb415f824e0c5a0a1c9790222118438840cd88c2288204ac15f0b121af406688e5012a070c0af921b0c6e0dcc2578589047a158c32f81d3094e13e409284650d1e050c2559248818f031c1c39185158209dc5a84387971209dc565423d86ba057e066870f023503363bd85890ee202541e281a101a203340e1866d0eb2093c1c384630f9e1ea41d28b5312963e4c6ad8bb2819b06841278095095e16240e1851117ae0494232815f0f1a0f6406680f1972a1dfc5ee40c7822646145824095895e0684063823d06e609c404a87810ab20ba42b180f103a62e4c07b8d1716c91566138835c812b031c11e8271243618dc2eb8373072a1cfc0d0816b095e162404a82e90ac6197c07881d309f2129c09284650e0221ec67c8709126a1da43709183062111960a08953064a3d8204ac27103420254098427186e609c211ec77b0b0a1dfc06381a10ad608f4386824f06fa046c05b846501622d9c60a881f0ab22e322c2c77b018e06842b5823d0d32) (ReplayFast.packedGroup 6 0x276a3b6c03923221db40928c1a8edb00e48c88a408ed7287c0928bb882a71a14555414b8296054c0a78dee8eb32d943a7c31d17851d0e5f484f9003a2f0a39dce4302a637f2288cfb70a220eea18ad21b06291c8e2ec91208de748a424f826687870f0c10a465781fe040456245458a8a0f6a2b0c4f51765157638381210aba3c9a28cc6670a3223022a2d0bd18e20f8228ece291eba052478d4519835e35a2265c4cb1d1608ac75544cb845208bc7d244c99c0a2302253c7dd01fe31d222ecb77048510362b0854480eb01d410a41e9881a07a410a442b834a00e432b435380d242f2148c4cb0a3213220c6c29106fa0c741a9818c862b424c08c429b8cde1b5a13ac1a70071085613a8bdf042a2e5213ac29b062a2e5413a8bdb1a1e2c7c13c8a8684eb2e5425383150aae09d456e86f311aa2f6c1ca827d163d09d65138275179a0c542158bdb1a1e069c58f89bb08ba2f42215c315085609d45e6845317a109d618a8723172a09d417485eb15ba143c28e828317b509d639d8add17ba0c5413a8b1f1a1e1df45ed473b862a2e542538bdb230e1ed44b3866f0dae1a542ea8d3e8e472e5418a85550afa08540d28cff0b2a2f7c5138bd3034e13c440989bb16f247ac1ab8d1e8537069418a4215862a1d6c10a829b23222b7413f8a868b0f0edc1de85870fd11bbe29091be8dd715f448646bb9c4e12dc6fb469d824a048c539464d834a00e22c7ce691cc612d47364507a32200e2215c1a7137510963c1803886df3b1c7ae8f63070e3d7a123c3bb232e0ee2120d0690bba1cd424c84130775075e8f984ee82d741bc0b541c580ca42f206ac107182902365b28c2d0dde3042041c6bb01aa020c1ca82070e7e03644ce909d0d360dbc046819784e226d2046c08d01061aec0cb8bc915320a145ff4197811a1aec5fe877d17550236103873f072a03644ce8219010603541b486bb011a108c3888c67213a091c047869d032e15e40eb8551084a10441e887c10f8e418c411855b0856191c12081c50c522b9c19491010f1629d2215c55107a21f1c411842a884b035410c873f072a020c1b486bb040e03644ce808d08461c4484e8247011e065c0eb842516d615e41e88d9d0f8110963be8be883af020c06a86bb1792075c547828517d5075e0cb8083179215e41ca8219040e1cfc06c899d01aa0da435d808d08461c4484e8247011e153c20e87c10f8e418c41181d722022e2a0ebc41101060e54103873f01b2267406a83690d764274123808f08aa10920cbc2070e7e0e5406c899d0432099c04180d506d21aec046842300ce075c52382070e7e0e5406c899d0432099c04180d506d21aec046842300ce075c0cb86bb01aa0da40418395040e1cfc06c899d213a091c047821904ce0234211806703ae29042a8864b0dd620943e583d0884734c421141e983d2163c283864d1c7515763918ab0865b15741968b7a8443099c110826a8e7306bc4f6472f98b607dc62247258aae00e2391ca9d0dde29ba38bcaaf00f91c461c690de8c3b0e3430e43ed8e7a0fb213bc711077503c613b80f113451c4601f906489a32d9407f84d08e1f0ca44c247038e063dac7fa814f1c751c0e3818f5d02a238a2381c15302b637ea380c6711b4d1bf608981a7136907c637e81f11eb6052478c46fd9ea2052478a46e182320cac79046cf984233fc60a46bd8efa260a350c9870eee263a349c77715651a3e3bb8a4a8d0f1df45f6468586422f0a1c9c12522490c0e7af8e2b02a23fea105c303156107ce0f98de11dc607c476941f38416376c0f98dd88417082c1c941ff83fe3f6c0f88fa283ff082c0ff8f848cb3190421d464d8b1e0f9c726463794fa35622ebc001211e35c470d458f83d2141c1f883e51c79141e1fa83f30a0d0fde1c8811a87db1cfc08d41e983d2279c1fb83ed2029140e3bb89e28937140c5f4421589362f6a060c21501822f1a2a2c54514f510fe1b4843e8b1b0b5414a83288b131ddc4f24585894602ba2c1cd8f1ff115c6202862e889f0e44227456b896612d47bf4563824a26c22b0c32106362dca2aec32d024628a22acc2ab16c91516190831914ed14fe4da80871775145e0688a428a2317746cb45038a062c9c3438be28a071a143418b228a0329043be8a46882f20f46888a8a842b030410a8b1881472a344f98a971556224c534408d8436028c04684171a1513f666a90c689f313ac279c0390e2d13ae0d389da89a32d9408189ca899b155c65644a78efa2f7224dc77717bd123e27a848e892315e440f448f863a040c376446d88da3c1c7b281551c0511b62368f23029238c2236c14f029637ca0fdc46d03f6056c0ac8de488db37e47b081571e0111ae0928127142511a62e985d90dad11960898131826209e4198442386d20d4452687d90156108a230cd9522fd116e39d8d6f0d721b2482744579f1607dc7074423866a303a1e2d133226906462bc81908743102488f41e1871a1c9c0f040878aea049447a4039810e00e21cbc08711910e1e04387f28703021c2354379810e11a21b9c0870f110d7e043850286bb021c57c4331810e2aa218bc087184d0c560438bd8861708141018c5c86071df453d42ad855a1032172c4f50fc10ac613689b4855f1dcc4f142ad8a160f2214dcbdd0ee62f7a138c7fb13c109b64f1824f8ee62782123c2191a66)) (q (ReplayFast.packedGroup 6 0x160e34b81ae833333fc377857d037a2652075c0131b79021685583ce803f03ac01b8a7f003e021415a858303310f2e02884430ad60f2a3a1c57d19111cd637784e686f30de42af471780a60b8c8fe456ba25215aa1bcc81710660de20c0c18119c51c1600683bc8b070bcc15a434b9cb640f41f49028860735e41818ff509824032181c4b50b0506c61a581b10eee0c0a1a5cc2512162efa11fc4fb0859081e14a836906960864103878f071a06cc11f46ff88d2420237ac141155e45743f842d19b660b448358a508de705d403a87e08b4314242d046b5894207a21b1c36506c6264a328d15722c110a604b865108511ace359851a8acf1b742b346b38bfe1cd2351c9db17862d9460d80ff0dd91a861d28be08ce7306c10a8aa28c2f185c4f9456f8ade42ba31bc035048d186e7528eaf096a3a0a276c6af09da0f94265424586d2091230bc215148105ae19f833302d50f8e7ed81ed1f4501de1f180768c2b0f8c30b459b87c6186a2b5c3e30b350e061f1838086f30f8c1bc435f87c60d7a1e7c3e3079d157e1f191448ab70f8c88b43cb87c60f2a10ac6150429116622c821488a3114410a407380e608521f9c3f3042913ee27d821487df0fbc10a43eb87d608521f4c3e904290f9e1f3821487cb0f9410a43f587ea08521f8c3f1042913862b584e08a9b427c37945338a9a156a266d22d0c6d052e0a5853283a71b340e9416d8bfa05b2249c72509250e862e983a08073133401c45238a4600e2288c72520f90c461c6831089ff022c40e44eb835e157a261c1af142912465f7877317d90d6e1ad8471968e1dcc5a24383980a1dcc601435b88e21dcc26143178f12306a181c90b18390b9e2e981e4807b005c01e4291955e4592147c193022a045a0c6c511060505f60808b9682eb13fc10a409181222d044018bc281230d6c616849113b615445e1873709d606345b283170afe1cfc18c81230706092c1ca818b17fa1c342bc910111f244943e787d1182203dc07e80f90f8622843fe87991fd60b9c0ba808f051e02441a5906c81232f0c2a88feb062e154c1ac8afb02fa09fc048874d0c261ba48328595183613c41484491834e0c5a0c6c18d09222d02275c11b06b72f0c1ad8673185e13ac0098afa89d72c2c3e787c3062e0d544088c1118d613aa339c35b06da0c5c4b0867286b72d941ad8c2f092219ce00991c489230c5c0c5870d09222ff21adcb6517860c6418b838302d2004c0d38afb13b603fc1ad4661a122258c3a845cb844a071c0b3456b8ad63de4260904a84a308ac2e5825305121fbc3f6887d0d4a09422abc555087513867b6901f096e40aa20ac96f0e3e4434922841512a9137e1b58a89087613a42098dce8937137c27081bc83f707ec330406b8c1201ac48441fb829607ea24bc5f70aae35042c8850b0c4e1b343a887cd092e495a1b8c001040638aa10dc279050a2cd202dc05b0e2d07364ce826a82c701848a5415d8022005c03e40c7881a138c18f40aba4920f72009c01301560dc4392918b0ea902d6194840d0f05028e35986b4802700e40d381a50bd6464405582e906e21c943aa86e90b2a15f40e6821b018e0384206801302ba1a8c051832117662e7c5dd879b144203048198da50169057635083210df9031e01c9191034e17ac17483710e4a1d5437485950afa073410d877b007246440d380ab00de06942f582e906e21c943aa86e90b2a15f40e6821b018e040437f8bb2818f057406384f50dea1582063c1630f721eec83187a90e0a031c50d8989176d031e37680c682bb05743dd87c3177631bc3ce415d82ba1e3451e421b89f22fa4608821b0a9e126c3a141cd80721c942ca857d06e2424433982e90bd602ac07181a500de464401a881106560c7c0e6823f04321d3c27c8be916ca153c07f91050f8a1ef43b6815c8e9f1a8c35986210f011cee0808bb28dff1bd4080874e8deb1e74608466183f614ce639814d02a237a2288c73b02b63892255cd030f6a05340ab8dfc89371f1441f92411835109e3928533007105ee0bd81251651086e608810109f1045600d801701b502ae01c837101560ba43d985dd0942312c3e9879f077d035e7188f2302ae4022055c6ff022a03943e98371007202ac05985110756023c39281a50bd6069c8c890910eaa33fc32386610dea12ac2df80d703d248a463d8c4304d6028a06bc5fd0bee09ac06b80c109362ca40bd90c70f9e1f0c410841d084e1ae4407411584361edc08a87d38e4a0dc40598c688f6f086c01c8725034a0dc411e82e9077e0f2463486730485086e40880df022b0dc401c81a50e321edc37f85eb034e4644121823f0cee19cc7db821904361a8c06d8007063e005c0328303022a07a406b81fb11221ae43b647b781561eda37fc72506e21bfc3aa47b7a186064a3d9c72506e21d5237fc72506e21ecc05986ff18d11ece1b887b3006208fa3dacf311e0605446f647b3807203940d282190326177417483bf0dff1bfc195479f834a003c00691ff01c91e763bb8c168f3715845dd479794421ddc524478d824a1e264978bba8f0b134407882850241117e22f82148d671b2435990008f071b1c3c0c6cb1ff911fe23f801e8e9f1dec27c413597d213e45b2854f0e9e04d235acffd0d6a403a3bfc89d1a6a257a3bdc5030df91de65a987758eee2da23b8cc110202) (q (ReplayFast.packedGroup 6 0x18ac1458fdd044a40c421d82a300fe104c06991e5206508962c383e903d20a340f5862b1fba44cc02090bf1b02360c2178743044a06f4175847910cd08962bf8fb120661adc895822511050a8e3158fdd217e0a2c75790310876044c03f841301b640cc1c185e4851b360410181f700023f740318d0483d7161c1f480df03d207ac146889b217d0a361f48eaf20621aa4011804b0ba600043d6824b21fe3f7403f91ef206507ae3548eaf00461f74366903300ea228c1a4912b1fba0a340f5882b206e20cc087875d15490a360008ffb073a0a343f790bb232a06ec81a91c70545228e85f80410cde220a2c3c1e901be404c75385870d1e228c03a86cd204622bc11282290c723e82457c5d3114a3f64456c5fd0c5922ae2fb863b1f6216c42bf85eb0eca3a42452c6b92255228e31781e88b0f037c753901303d2191c36184210b0e2fa444dc28b112b2a242c94587a0261b0c32380df1d4e008c2e981a50b0e154c2c98a89217e1bb47d0819300ea092c3d64891a2120e543d3488b8bfa13ca3d7c1070d9d07ce6e98e0d0f5e3932061c279018607ca334cb150cd22af2444c811023522166cc8b4090f73f2427d878718351cce399811a831720cc0c58ed88ea3049c091897c8ddb11a41dd467d983a290c3768bc88a830e5433e80130a8119f624381e88a830fb41ca85530b22150463f86b5092a1d543a883390bb219f243bc7251b9115062a080e490e31c9418a486988f2143a33ed0d30cf9219e3e484aa90bb13ec626885c90bf0ee41ca8486877343a41db8c3b077216ac00c81e890bb13ec1e1901280b7069402d43838afe0e0a2c5c5b110a2162a151c0011e620a8c7fd485b90e6185242cc42502351e5e3cb8a4082bf057c10181ed1c4113962be86ef09c92156145817120ed21362808a20909315f43b247dd8afa0e543b284b887e3387c66143eb8fba0fc481983eb20310fc61f883e720451f76824902707ca40ea089c7dd02251e363c681128f731ee40894847a12a044a359c6b3022506660cc81128c6f18dc0894845a0aa044a39ac73502251a5e34b81128b43168408946518ca2044a273c4e702251d0e3a18112828f051c089406b80d6044a2abc5570225125e24b81128a37146c0894841a3be044a289c51302251bbe37781128b0f161c0894247848e044a13bc27702251bae37581128d9f1b3c0894417882e044a41cc92902250ab615681128317062c08948339516044a412cc29022520868b08112886b10d4089481f9a7a044a24ec49d0225207691a8112902f343c089434f869e044a3c3c78702251ffe64881128fef326408947e98ffe044a2f5c5eb02251d963f481128b2f165c0894595a2ae044a2bec57d0225141628281128a17142c08945098a12044a2a9c553022515fe2bf81128b27165408945558b26044a145c555022503ae075828a8d57044c53e863b0a251a6665f87648b231644089444f822615fc1d3844e8cb3038c305c1130c06155493286590b61150e08989550fed135e1f682a8814309ac059909d01420e348d9439599fe044a1c1c39509ad0aa62a191f484cf182c08941a5834a044a104c73d0e7e0aa48548209078606e61c18baa834f069c08940d181a206e20e2c269038a099a313c5c71655147e0708c4289e7174c31343318b9a464a089c11309e5087644a820d1ae506a67858f1102b6379a0a1c3350286211418441a1930a344c62141879ebe3d8c1f88f6082bf38440fb8f8c826308743694113822604c40d081a902be1a6436a922d0a3e28041988d7f241225740c380630d55203e2348db6901722ac0068fc49007038c1c747fda0ce1d2c36b456b9dd6055c761455f8ad6157a3fdc76f159a004c5da47f98bb23a52233c46f09ea119a3fbc47d09cd02de31691e1016d1fd680383e71fe91fce2e986308e67135c2e983950c621ccc3b244d78ba6135a18cc31916fd16de46585b68fe313ec37647ed845e37323d4c4f50a96040423789890f9e1ea424644658716021a1aec39d1ec10cc61ae8330820b226408241a183421192399c5f70e650ade15b83be8fbb155491947d9857607e46694437886e1fd2024c1f700923e9c64547d5804e080c03b40c39752030c50f47d3971a2dcc3be8b888f9b2ecc3e2cc150efa304238bc5f30e2d1eee2f986db0e2d17462e785d108491ee6545818b14ad1a2e13889b2883328740918b6e83cb011403b401583ca1a2c2d58419002a0f722c6c58d06551ede7998f37035a3cd23dacdf107ce37aa10ac075042a3912379cad114f22ec44d9815306c21bca0b0c07502c11a3e3478e4e8f673dac7b783e91bfd1a3e1f490208a2f474463540d181a21a3c28b41b9837228921c4c389158d1e7e48b8a3a8f3b22b4688922f20fd1e362be92151ac2139a3c4c3751ac91e062da85ab051619823bdd24922fd1db6078811912963c9a3b4c3210de516b68028e3707d23fe220cc5ad076210622b7c56f0ed1195e32b899284df390c1378e4e892312445cf41e183c2036a290c51f0a42455427244658eda11921aec27f06b91db621581a88853153c2f78f8108511cbe59e872e8e9f1b7469b45ed866647a22d2c44108863bb22aec5ed08821ae41bc44b782321572087c5a5021e12dc2598f688d7711a4852442d8d7610b20a3d065028e146a263c4c700711a5e289869114f9) (ReplayFast.packedGroup 6 0x3fb40fb90a91fda02f400891cf107a3df404d80530fc642ec0f5857d099e14140a4876722663cfc75e8fc10f4a008c2e085ab037e0f74150893483d700448e78f7d03d6128c0a48f3e802b01d40f780bd090e15f400a8247001e00341ee8c550b560edc24c827683df36b42e98d1c815701d472b80198ba617ec0558019077502ae14585d3222a42dc2be800d077a14142c9407580ea00440f78505118607bc28291331c22171c26d8e0309b2026c267857d095e318430680bd0ece375c854802b1c4235ac02987e3217606fc15087bb1cbe469c05541ef8c3e38847238c7f1bc6473c41e8d111c06026c72e82e304b211145bf879d165d01d61fa801100ea07ac2518f350292473c7b9407580ea0fd425784d909b6026c7b9814921523cd47f091c70e2e1b6c8214015802a43ca0f5c3db07b216ac38241e186560c7c3708f1d07ce3c6a0ecc7b51bd9059e072823d001a002400790a903b231fc16b91cf0daa133c0f083ed0652103405a81bd03de059c52c417b82f60ef20c3c407006a0e840c3417ba3ea05ea0e6c4410371066e0c98a532419061e8fa912102f71b5c3dc805a81170fbc1f38dec80b7177442c4011802200d4045812b22ee016c85f83b9077625b42a980e309da090c36b85930afe1bfc22d8afa82bb3a8c8ca903c80b7004401a80e10116038c3b28a8923ea1764294805b154e002c7df857f06562044089812b09f6171468c40c197962624510405b8022038c3b28a890afe14a40d28011006a47d40d3808b22ee04ac037815d00fa016c02e80c102f61cb4206819b030e0c0c0a68a3d18460e145c2417b83d60c32060c011011645dc095803507d61b540e680c1165205ec27d835c83d718ec2ff86b30d4e337401e41db86322eaa085c10b0d65066e3fa8ffa83331d444d5416b865619d4194414789c21b24087412b802204ac2fb8621028e0a2c41090ad0742420c401414785161b340a385928257004401a8fbf01c209ac04584030332004401a8fbf0c4205ac070808b04d6461c095416b8022038400880351f7e022c201826b02d6066627d885d1b322cba0b5c011006a3efc13587f30116100c0b58d9904ae21ec22c8bf882d7022c59d414781c62a22076cb3916260a14531408b802215f40458395002200d40d38147077a02bc2d580ec828f11d483540ed897e139a045c7650c6d01fe5508065977209e459c40118022039401d807f00ca0ef47cf85ab03d221241ec407f90be3f140f44065872a004407283cd00ca07a48548d110336116c3688c1b002213ec442406580ca18bc00880e500763f143b2857f0ba60f3409885b30c59019600880e50ba60f348f7806480e7069451040658da6222c13540118022217c4248c7e802307a42e9806501be0694039801100fe0ef401f8aaf0326022c3f4881702ea13ec5d78c0d0ee6302a045c06502ea13ec2558bf108b2301a03fc1a500ca01cc0088553011601fc009866f01d901fe032807300fe13ec095caa315ee09cc59d40ed89f620840d8408b834a0194039801101be154c44a407f8116069406f806503d201cc008807f223604ac0d380df03d2174c0d2806500e600441d9899d00fe022c0a381db01a6066407691c7116607ac0b5908482570694032801101be04aa0f5c5fd04b6097c0d7838f0cc61c043c4419988f207a407a91ad067a0d148e08268828f174c0a0829f115a446c690812b89f62bdc5dd831704fe1fa468c411398462eec3b98c20813f24ac610408b83d2174c8f0401183d2174c1dd82e700222abc43383f307ca37ac0a68dfa80e707a42e980df034a15f403985530f0e211423a85f900c206bc004853b0116001c04f8011076645bc170830509fd027e2be855308ea14ec045806112aa090438a814680e707a42be876521d1019606f81a700e6390c03281e91c76174c04f811321d20ef403f803f1ca237bc35c84410fba0b2a089c395013f01940f4809f05ce06942e983bb155e0edc0398e430d96008485f8e0d0326092c08985f704c613cc74686cd0f5a1a3a089ce3b1c863944220855303d21bbc40e84ad2376395411f8730813f01940f480731c86037c03f8e510d7238ec7218e5108822ff41a787e9037101fe03f86cd113501fe2fb828b0ba622ac410843b08261a7a032c06507b601cc72181d91ca21ae403280df1ba6069403f809f083604ac0898e4f215242dc06d822f1f52393412585c3097a0a22095c57d01be01cc72181d91ca21ae403f809f00ca316462b81a5037a11d489991f5216e064c12581f2813f316462b8be9033209ba03fc06503b201cc06f885f0afa390c72886b918b2315c85b86d1099206f430484751c3a44cc12a81f280e7027c039807502560fd40f58c7f01be01940ec80092152217c85b90491d723f9c6cd807f0936411a0f5c12b07ea01d406f809f00ca076463f81eb226642a485b90491d723f9c7dc8229114907ae4628434825701d403980df013e0764757903321523f7403f90311b06037c0328009033231fa04fc1e90b0e0fa414681eb013e222c7ee409f81be161c1f48225069200040f4828d03d63abc011804b0ba6069c0d285f50c6240dc095806105463cc42728aaf02823f1416c841b0c22027c3f142a3815e1e1c8ae412b8f6612ac09591c70b9a40d2112c1e90b0e0fa414681eb01be3abc02581a5217e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac25a8ee684170f0c5d541ff83fe082a12acf9f069609541f783e71c91095672083f52035092e3bd865508c108961128c36848f1dcc52442458dae1b4c3128e92848306fc860859a847f1cb42ff8729071a351211ec333093908be2638846842b0854817422588ee1b7428d4215a02a12d47b8420b8b7a382209dc899027638241f38e0e82770fa40ff40bd817a04ea104c46b1706048c51d41ef83de06c209dc13b1bf502f605e8f6d07ea3da20cdc6cb0d82066a0f9c4810ecd07be09280d083d71d1c2e486c106e61bc48a788b083c3338416841d98bee221a075c0eb0c5107362be85090b2506b60de867e80a7014c0d68ff307ea3fda0d6c3ef07d23ff209dce0107ce37f2045c1d901163cb41f48f328117076404583f51e5104ce0108133034a45bc0a084dd02f504ce01091cf236a143c2be84d309ba04ec09981a5039a039400481a70b0a165c0d681a7004205ec1da819303c21b5c36a8583037907861f6811b037a004c423832b063e172c32b81e0839b02a489841ad90ee12e408d41958e7a346205ec3e907de3dc2029ce2b1c520f9c71740218a16164401080bd0942128c1d98053035a18bc3f285f70da6461c0ca41c9845e2bea0d6c1ad0042014c1d984a3094202f42c8850b0dae0a6c0cac1950c720aa419d858c835b0084029832b10220ca41d883b3017a164428581ad0c8e000c26b41ada1b6104c0ccc513023505ce27c8283132502f601085910a0a142c05980bd0942128c31c91f900a604d42c683ed0672349209acd110da902f605e850b0c5e008421c8f490fc902f628580e3004233bc2c886b50946014c2c6833906763492010c50b017a203c05e85910a16154c2508495094642fc01086bb08d20cac194858d01ca204421f8339067614ec4ab86d30c7a19fa05ec50b0a0a05cc27880bd178618bc360819b12da04d20b0c013179104d63178541042a082a05ec19902a618bc0d281351ffa0cac1948811023621342cb91b9017a3dc209ac1530ce6185c09290c7026a1f4440887bd02c234520ccc285050634540098a5a82e7142c0b98199035a117c34341ad8a162fa42288bfc8333142c5e1845f173d05ce408832b004102f609280b7920a3072010c50b217e128c25084f11b860c7c010862f0f0613e45f48b650a9e03fc80184a707ea3c82010c50b094612846e1831f034a1414376800d155e00d4674802110160722029c5910946128405b8053063e0c9c15c80b30cde091205bc0bd0a160fb41d9849509ae1d9c05b831f00a502f625184a10a160d1c19c800302e61c6418f80bd1a0e331c2ac8d5e80a712842a9859100a607bc3c184f90332073419c80031abe1d540d641cd8a16014c0f781a50b221e0c0d3850509f2066430b83ed0766125427884d70ece1a8c05bc4a3094202da0ccc3b309461254250850b1e42354c6a884d70ece03fc5b280b7864e0ae412240538b220ec424a84a10a16154c31791e10c5a47e468d85f710661b4c323842f000614ec6a58d5d039a351a010c4a30942141428590bf034a069c35d84690dda008455780350a3a0f9c1f48e2f1bf237a471a8e071ba202dc0f5805509821734155819900a60cb20f7c3b30942141428585910dae346c323800305521cfc6a98113041234620f5c5d323f247842d641c987be1b520cdc6c7207102f6354862f06560c7c35f86c31ff901d603a850909e202f40d281a70d821d643518a4082b3080c013c0270b461f6c3ea40bd880a1b5a03ac50b00ea069c08c409b81e6046c39f8a7d0a76495c4ab83a70a2501d6285809b0e0e101c0ac819b034e0724236831300ea02f426881490d963dca0e4c159034a066c04d850902820fdc0ac81a70336142c0e4831f0f0a3c8a0e4c1590336026c18081c1893a046a0cdc09b080e142c0d387fd06560c7c52e84b682b3101c28481a5155e0cac23640bd9e6a3d04365808c815726040808a368137004c39284070a160cac18f81a710e207247918a5d024101d600a85091c8e1b2c2858c1109f2069427881010fc237cc1b288710cf9006600a84050032026c03a85d31c9e384472380150d9606940a681591c0638c44158e210bea015c1bc84431bc6037c6eb82290382092c0c9829f072a0efa00cc019002a026c72780ab0836391c03a81591c6220ac71085f500ae157c2218de301be226a055c09b002a380c0a684051c9d001e00380e4813701d400c8157029205540258025002a40247bd81a510563fa42fa81f700ee1e8435291131a1a0f3c16c921080eb38fc00c8157204100662028015802a006403a809b226643a47cf841b007600fc05583e91f4a3aac79781a5099603943658203033502ae00c809b1f3e00fc79a803b1d6644cc00090e9083601d41e281a5034e1abc07282031326294c0c9824b05120a1c354877707060404066409b803204ac25085d3084a164404d4075802a38fc72383e50d1e164405e80150032318471f8e4707ca1a3c03a81a7034a03946eb86cb23da37cc05591331f3e38440c98229049607041318e5d0da6110416541c19c42057c91084a88157005400c8e3f1c8e0f9434785d30942109404dcf530e6501d601d8fc51a4a3e7a029c1ab01f2025c04987950fbe070200cc015003238fc72383e71cad006600c83f507d2409200cd03907de405a00ac01500ea07bc05590a90032) (ReplayFast.packedGroup 6 0x3dc20edcbe90d0e2e7a0ecc28b035e0f842d8801708262f520cec57f023505d68fa815f884a211c3a7412b8d2629ea091c5af199903fe5d580ff034a28c207fc0ff180a205c597837b0066057c5fa8175033a2dfc0ed8123101204aa0cec8130b2e34b45fc415f81fe30140a1c57f0263154c097c0210b2503fe1bf877318061934518812f17ea0e54408827517f22d744e1831d223a03fc3f8854f0d4104be3b98c030c9a28c42838aeb06aa1c940d389c30f522fe40e68769152d04ae0d389c2821b11ec23b850e81bb291c1238a20812b11f4434403d8a1e0042006c5f7007a174c0d785910a16154c3108fc50d7612540068009012a0392033c2c901fe09b201ec5530bee04ac37785930c4a14b4297803d00ce0ca414a80dd23720bcc6d985b10c860d4415a82c10a35037601e812b00ce0ca42a985930ad214bc296862500660374204810d01ee183c16382bf07f6044c0d280dd03a6346414a8313054217dc09782f90e5208fc0af86890b721b646a28747098607ac13f8afe825f0c4414981d904061efc3328125190d04362a985930a5e14b4377812b0bee089428d8db307f600c41608d19022616c41498643040607b416e842c80cf04ac03381430aa6164c2b4812b0066069c0d280dd0d0203dc0868113073a2f244da8bcb1442085c3af8392821b019c095803301ba074c24881b9022604341fd85f706061cb4394823f0dca0c1c204811d031a1c0c2218256821b04ac7b28f5f084239fc07180df07f61c0c2218ec680cf00f42a985930ad214bc296812b0066069c0d280dd03a617dc08f8aaf02821ec414a812f01ee09243d3915d01ca019c86683690cba04c40868377033a06e468c895f03f6110c76d81f71bb907ee7e681f71c51067668c81a7034a0c8451089b5224a2f22097c1a502820a5455785530b2615a4295812b0c4a00cc37781a7044a146c6d984090b162a0414f81b91a320c243bf8377033a0e740fa820d17923874510812f136906760ce84430ad637720cecd8b1b0d00f609580330aa6164c0d381a501ba1c64195831f007a05043d882910fee089467e84091a8a0e340dc81131a32348c0e58371023a080c664403d82560cac01e8143881207ea01ec12b063e0cac38c8033034e03740e9803d0a8a10240c687030372044c68c8443043a047412b8ec681bb17dc3928013243a08b4326842521220cd41998337067208f4122825f0df616fc24b88cb0c8204ac377919f0286050406e819c84bf091411e8013243a1c941169091066e0cd421285f7045e17443268661062a1b7c128812b107214ac0ce8aaf077d06760fd80f50339094603a850e848b1c940e6839521d108f611685f7045e0caa00cc6c10d96006479a423b927e2fa211ccbad15ae26e45e38453174508b6009921d108e08b2119c3fb12d108b6009921d0bee13cc03a85eb10a507565e483d11b25073e20885790896246441641cb9f2a3e742598f90833b038c070822c827b1c9411e9090817323bc28583cc813700840a0850f017203942c885550f921b5c423816f013502e62878aaf017204f415640b9809e050414a8aaf00d206740d3915d003604f405c80130466108c1798c791b2a0f8209ec0b3039504862848075155e08ec0e740379e363c7479083871d8500ce09e80330afe207c0d380370c461b34195831f106642bc26683330242075433786390812087425b41e18882112477441218e4a16da01bc57f103e04f40d38119034a00cc40b80370a1207842cb8141064a254c6ac81a1096e141c090825f1e01078636a8695158600cc32380030afe069c09e88170ec6075414586670cde19ac46084eb06ea1b9429b41d5806e0694019857f103e205c20385d911de03241df413d834a11a409e41ad8b2e12741949074827b00cc32380030afe069c01b881f102e1cfc34b8329027a1a4434a85b1053206b424e833303c21b7c8c581d501ca155421941d58c8e000c0c981b5837a0efa0d6c13d0d221a542d882990066131c2bf8697065200dc284864700061cfc3b185670dc606d41b481ac836b15fc2b78c5f149d04f62bf86970652069c01b8033103e205c41990af0daa0cf419986230816131c84c8d8d059e0a3c0ea80e4805f00bc46d8a3c806f15fc2c9834f0066207c40b81a5006d02b631f8a46806f1fe486288ef019100ce019857f1072211c03a4033827a06942bf86d70c4a1a5c20683290da6188c12281a7102e3eac40f81b500f600cc8b780e5043a02b401b823903f612dc2848555052e32a41668339221906d62bf86d70c4a1a5c0da81410b2a07320dac6d708121b5c3128623048a16e40da8a61027a15fc34b840d0652205c7d5881f01ca0efc3548250836b04f42bf86d70c4a1a5c20683290da6188c12281a7102e3eac39f86a9067a0ccc1a08763036a142403a840b03c2039436f85550a7608e4128c41b0166072c10e825f1eca3d547a382511d8d097e34e87be836b15fc36b8625103e0d3c1df413d8afe1b5c31286970652069c311881f102e06d424e870b067a0ccc19f828f0326045409e826304be1bac24f426380ea20a465941b5902e06d40d28192836b1b5c31182450e36177c36986250b7206d42b3857f034e207c40b825f00ea31e40d2828e84bf15fc40f834f01c225a210bc38b042e262212dd0c718490966460858a84af)) (q (ReplayFast.packedGroup 6 0xdb41748757077a0b74380865f001e22ec1114053881a0ca40294099800e0084899804f00361b5403286031199019609d889c800f101400380178bee47da003c571080a47dc2fc85fd00423e7c00791ed1fe205ec1258017009e0874194832b0b1a368c45b82ff04d204e400340439c1207b470c40178042101489940098086013c00b809900ca077c0ee800900fa0e9c9444099809e006c051860303ba002403e84051c1501f617e822480cb0e34621821d034609a42ea85f90699005e0278117002e026400d820d03f601f40324117822e174c94441178086013c1d282250e3218e414a805901db0da40d380e5002606941478a6a802f013c00d83a51c16028c52b87ff0a123d2c61f91190c16005c3c581f28133013c0768685022e026452b911903b50266076831f009e010c08b80a3023a36a41c6825d052a0774004835106da02642cb811a813303b4027801b022e382c28480a30c06026434d8d74822f1a1408b86b912be087c0b68944822f080410781f51c2639640b68e2281db013c00d8e2b1c5203b471984410d722ff2076ce291c56382c051811d1bba0e1c2028e2e8147310c873821c80871034027801b0146010c71481fb0422080c7fb816d1f21028e027801b1c16101402dc04f044a310c1d386390166182a021c05b00ca01f402180a317f901f64af855d00e2015c70b404382da47041b880430ab901967198211040607dc8078f9b02da3f5202dc05b1c66400410881f70b4a403c4cd8fd480b711040f08e2b12be08444cd8ffc809f0694027805b045a0194019806b01c60e9403e80ed0daa0e7c14d8a1111020d6c2b084071a5503b602d8065045a038c1d28033022601f632a87e90cd60942032c04f00b608b41d281a700ca0a14140827b16222c3c07689ff156e265c27a854b0ae6004c0888bc880cb0384027805b045a01f400d806b074a01940378181028e13d408b88e30d0a3bac8038ff5072e3fea0c0c07900120e9c64a806f03022ccc0f184e1040a083c00583030c72183c17882ed0166029c07a81b306d506061d28116828f086c5d84117811234ac31c80131822054c27c84670fc203661b28bc4811313d4608407d80b6101c116405b80d6016a02ec6650321016e02788490042142402e8723224244cc0c3805b14ae2ccc584870e80bb008439186d6809f01ac02784070111013e02e804f00220e9c428832901c2036202ec04f09ee18e401a806b130a017411b807c809f033c215801b00d603840448407074e0514027826b01b22cc408b8607028e11f43c641478282051c104836f06420c6c5b84147828e028c190831b16dd045e070806b0112013c1d3832901b309ac1c686448113069c0708035002201f401091a72346017489985ed0b1a2612027c3a7051621fc0c08117019e05141c6804f003600d420383a710fe03640358659083634ac75180e1011208140f683e31dc63fbc25983ca83030e9c03c887f00d6327c194898502cf18e4009811a81b311f42a1872b04cd013e027871901b218e208bc5ff0b6242b42098ec4820b0a2c0e640ef926e1062052c36304262f22035c4090742017e01080108037059c1d380a507f6006c07785b108260e941fc83a7035e0ea4035828b0876191c16f805f1b5e03940d38899093e15f424d8947020a045c0a681511bcd03be30286011066059c05280ef07f6017c00d86090bae106c0c08745039219dc0548381106a215c1b9827f15f5030e0618480839335ac89a80a9039212920c0c11b01df059c1fd80a502ce0e9c05f83d30c1203ba05fc28b0b62104c05f40ef82ce017c00d83af074a0e9c05280ef15121e440ec40ef82ce0e9c6d840c3865203cc07782ff0b190296052824508721b5a052c167003602cc12280e3014a142491480a9075e0894194832b052a08f401090d7034a037c061866904d617b41c68601217a0a7439c8caf092606046d1867b048d02960b3801b01660914071828b00760e9c21881a5014a08d491480a901be030c334826b0c020d4c85e834d020a1c44104424587f6059a035c06b0ec908d62be8cc307aa06bc430401b8c7202cc31c8167074e036c1e983d70035036e14585b10cc6454a00dc16707f609141d483f900be0f8456c889b0c7200c44008719057a0e9402782350cde036c00d8481033a215206dc1a501ca0a7406d42478a1213c41cf884d033613e46088ad50202462433e8125120a1daa122c167048a18e412383fd11d5091e0b380b308ba0e9c3318c7b0c12147c135424582ce1004284850c847f473c41e802121520a2c4c28ea3065205ac11f81a706820d0c1c884d50826468436a811b05d21b2c33482790de508fe1c6816a845b00440bdc0210a1d059e8fc805f21520a2c008872f1886008441e822d226614ac218817b034a059c195422d80be00842879133075e135202fc05f045902a62eb88990d92115a004c16f0152002211ec30b17f60844628422d87fa484a112d0d7044a381c1088f96844b080c1028e2e842f2e7c006801315ca09fc54641db8d961b1c722400d8922076c019822d092215fc0ed8217006600f400685d3215e29f441986d306660cfc65f85bb0cfd085e0ed8491042e15fc01980110dae069411e822508d21a5a11ec49103b600cc116c3950971089620b832d12da02f210bc033026600420f5c6cb0d8e) (q (ReplayFast.packedGroup 6 0x2c0fc87131db9017636581270022045c07081a700f6017400986390016042c04b8be88217004c0d381a5000e1b5436b807d1e1e2044195822915ee296c09281a1040a3d8c0c787f680bb049c0918011022e038407181a7034a01ec377800700de003420f8421025e00cc23486d50dae2b0c03e81131a32165474a915b0b2614ac6ea8145056201741be911d059209e40858db310a211c202ec12517922e5c684836501ee146c374874d113e418c432898900ba2dd41038b54825f003407181a7012e04bc2a98133833a164a097c3c90ff2090a04bc12f012e2bea097c9b3131609fc4c941278022045c07181a700f6001c03781cd072a1cd4392859507921fe408f800d08d2066c121868b012e2bbc0be8afc8247004408b80e3034e03fc09181cd072a1c941e487f9001a066c12189c1012e2ba2091c0ff034e069436580c71752270454a8a2f17d20e6413c854f012e44745968ae916ca004c04181b8823b03fc36580c7175227045178be9218e153c86741178812004208ac5f50be23f92063c0ff018e2fda074c011039a148419440d381a6184206dc1e90ba601042ca801122fa1c6431c82c5095a35ec4b440d3824e0f3a063ca93050a2e9a060d1d7171102c625083a2809f30e43f3403d9c9637f41718e1a800f001c2a9803d0afe04ba01ec03d000e069c0d283950f2e046c40880130eb20c5c02780b1063a1dd2058c4fb0aea04940d381a5179626d40608b5307161f4488e87990a2a082c262404f8ef20c741d2800e807b001c0d38553034a0e5418f802110220044377859300fa00cc296852f0ad203fc0898d19024a0c845e48bcb136a03041c583650aa244943e780f70f8622841d2851b07a2003400786e90822031c3a680a9084212ea007ca21024a013a003c007001e034c189803d01621b543268507081a0c7c14a81a7045e0db42ff86030ea61bd418640d3801e001c01e8033022634641908bb3179200cc5e581a5034e288423289b4801f001c007811b0f9a069c0cb80c3034a016442640c397762414610405989fa04942ba8bc90a7e0d941bb80e90e1a1272007c013081a0c7c0a9836d104a04ac190828115a5001e189857d0186003c02c87250b26073418f8153007204ac37b80071f59016600780c30235003e0618313081a016428484b901a6003c1908d1881a7195418f400f834a15f40d38bcb136a2ecc5108bc9071615ec0809125023e003c23d871f03ad003e0078d1880b315f43b28427081a069406181a7062611a41e483bf1d2a00fc18f8d190fd6052c1b480588187204c20640bf936a2dcc5d98a2112062f22058c623045e0c7a054c471162d028e2a9853b0bb206f431e896d0a8219e2050c56312f102667ac81491e2d005600a86af07d208ac3f6407f8ada1b5a038c07d00e200cc0bd407d802200cc510807194921dcc5238069834a141c4fe827f13e50166190804f93d62f2c3c98a20808700cc00485b50b221b5c6a182a50872033c3a080e501a60ea423f81bc8037002409185b50036010c1d486390e32013c0f3805906cd013e004829906d216e42da85af009e1e2c03e84c300c60984050404f865234d4541886d0a6a1b9a021c01b0012048c112832b06520be4027818b0235006e004812318860cac194801b1db2010c08d804f8dee00e2021c57f11a1006e00d85090012048c621832906560e34021816b031600240918c4306520e3419585b90b6a1a7c08d8d2104d214c437b863922ba368a021c0090dba1c7401c811a803700240918c43065207a41d280430c72006c7d480a90e3e1c7417a80890bbe088403f4043801216bc1d4812318860ca419587410b7216d414580431db2113c08d86771da9010e195836903d20ca410c829d071a12c429c82350a99006e00483a50752048c0f48c43065216d431c8fa924de02a4044801b093e0f8403f80690c39006e145857d08290026007809902ce013c003801b001207a42e9800f251218a42f18e0b074a106c44e8e8d00861b2c0448381105e444c1e780a300e2015c71140438086080c0c440a38882156a04cc007069d016e7258e43096638e2007c00700220a2c0e68007069e013c00d81e90c461ca42e980bf0862096446083a5001e19546d580b1016618e404c8ce324f6016a04cc1e905a6016c415835b02262f242b082930406394a02dce8d06b61e6a007c04f00360e9400381e90ba61c2418f832b069e188c05f843104b2346c33680b106b61db2004c011000f013c007800700420024019850900360a2c2c882370daa0a6c36b8d430c06016c8088639054a19ac2178d950e5e030c29d4009809e001c0d280090146014a004c099001e002419483a70a12001c010828b0b22036c21c8661033607bc4268a7d10fe049403f40db809e028c2c88099023e003c004832b06520e9c284828b01ca036c0f7859714fa21fc3558d3b0875036e003804f047a0a541d385090042006c1b688410eae47241528701037a197c240811503be22ec0ff8e610ace22642ae81f11c25028e007800906520e9c0514099801e002419483a7000e013c04c80a38c7202cc00980db0b66066204cc313004213c403280a905ee07aa032cc1109f220245e140538d1a0002007c0070036013c04c80212266089411e8065026605ec010805306562a0c2be84ef0a6a0bb4409811b0aca) (ReplayFast.packedGroup 6 0x6940028e390022055c0aa8149004a404c7f98f690a12474c0a082f7203a3f5c2f981f705b644ec0f24021800a039401080071fe600442858e391d4a008c0d38405202a084401d8047029201dc79487a3023242ec15082c30e42000201dc0210022101480a86c7000e1644285850909e206946b38d631ed201943e48aaf08d21b5c01ac0f30369002e08c8183058e21040058d148043069c0d280051c72404c0ad815102ae3fcc7b48f2900c2428417d82a2802f001407240158ee62e32008c021002e005400880b107da00d442c4021802a004401084b8802f005400b8817000a1aec37681a50191005e00a90bf002e0044010817b009a30ec46c8224806b005400b804f0022191c4ca8003092a028a00ac04f00be00d400b8011034a069c002806b02f6141489980790ada066c00a803b0ece151c12a83470672370421282d5011900561e280e5002a2ba405d89fb15de2b444c9857918de474443c40798022141400b8005021a23fc04a80bd227e022c0a481db0ee101ae0088005034a017c00b804f0daa11a436b8647017215b400180e5021a0aa4428819280bf1cfc3a080090329013e2c88010806b004401a84950ada1414250804f18fe001421280e50ece0d0441e81c0806b013c00b80110a1e44cc26c84cf0ada08fc01a813d1a29013e00b8011009e143c267807e809f005c00885050269005e02f862f009e005c369405d8f5e145c43c404f802218bc28786cd009d005600a84ca80a3026470d404f872a00442c885550da6191c2e7800321d210bc335865b0a322d242da80091a3100d60958aaa800b01ac01a86d7000a0084391402b805604940894035805208b40d380050c5e0084003806f006a046c0278813016900d600280210052001401a8050809f13c43458c11009e1f82028c175030d013e1ab80d8809b08b43178aab016a204c09540378b8e0902015c1a501b900a6203800580220ff4002400b80663462002c0e101c6004403d86ef000e045c02780051cd63bbc77a8ee90d8e17a41878028800b013c008811700f61bbc00380051ffa002c014c0010bc23bfc38c863921ea0acc15e8595007212b415b859305360672005c117009e038c0028eb10102001c7fe9015034e0694008807b005608a400588911f5e3ccc7ef8ee10bea094c16d86130fc642ec07d81ba8017045c02780e3000a3ac401581b70102001c7fe9015002201ec7b88735042a031c224903b001600a491c8fdf1dc20574129804c80530cac5dd81ad0072027a005c2290056014481785dd0b2a164c2bf800b207e17c41e7881510321eac425809d0e920d7a005c5ff233d0016027801101c201ec03c86ef000e001400590131ff617a4363830f0fb200047ee85e11dfe1c6431c90f505663ebc2ca80f5057a029c25682b680170014027801101c201ec03c86ef000e002c7f986c70fb23f5c7d79239203a179c18780010bc23bfc87a805d0b2a12b2005c011022e01ec02885e9001612bc0e68395079e1654862881b0b82066c42d400b80a200140278011022e03843778037011200a400584b503d61f647ac400b8bd201ec03c83cf1032206c425887306be120c02e800b1d46189a014c1a7034a004403d8079112204fc0a080e705b20bec2f4805101021b1c3ec8f171fca00a425983cf0b4e205430a859f1221022600387830fb23f3a01bc5e900a20014040804f022e03840d381a5002201ec03c80070112224409f8faf111a00dc0739005005212cc1e78959025902262f48051000a013c008811701c201e494e800701120dbc25a83cf018e205422490bb20024a3c30182fd000102262f4804f0022038403d80790dde48e408783cf102a206485d884b06be120c091805d9dfe1c6431c82b3079203d40534005809e004403c929d01c601ec0038eaf1d3e3a9402886c70fb23a6491c8faf0dd63adc30d8005018e081422480011d6a17843018712809f045c07080e3009e01747538eb9070e39b202ec01100f6038c0708117009e017494e81a7034a1bbc00380891cce39bc08587352372099a085ce690bd21b2c0038e67002201e408e84411ce2042c73281f900ae2b8c43586a5222634341e782d90282163a085d2391f5e180c7398e6305fa0154005820500090226008807b01c6038408b804f00ba4a740d381a5000e02247548c831d3a1b143ec8e9724723ebc3758e81023a05342228e771d5a47641914089802201ec07180e1022e013c02e81a7034a001c028844301fe0e1c75086cb023a0de41ca87350bea0b2c4488faf1ce90176008841b020a1d942bf8a890d960e04417911301123a9c75c8ab51cd9013e008811701c2038c0d381a500f601bc02e841b020a0e943b2857f15121b2c1c08831105e42ec352804f0112042c07f829b088618e42c08123a51e002a085c0110246110c6268581215a0aec3018fd881130e94085808915422ee40d8827f00262bd2085cf0f022613d404bc0d50ac1013e00880e1022e01743b2857f01c62a2436583a5020a4a740d381a500f6001c037804f05363c3c0898639014a002c158822905ca2bc2027c01108360e0441b8873106242ec1d383a500f601e4003806f0246025c00489f115422a6c27a804e812f16d4841810b012d048e6008bf7138228bc3d48bf28217110477e928f15c6002c0fc87130c31025e779928f15c6)))) (q (q (ReplayFast.packedGroup 6 0x441d383a90016069c32880210eee2702010c1a70506277a00fc019034e26b40d38019034a25e40b4800b136600441d2828b0af2009c8318843111e44044cb89a9004226c4050846f09ea007c23187e7098a20fc1978447109d00860678011074e0ea4010895501c6037c1f88022804f069c00c800b136600441d2828b1076007c08289b0804706bc011401f834e11bc27a801f091603c4374851117921dbc41089b880430a2c919843b12aa137c39392448033006444d401f88de13d424640198042152c080801f034a004404780b302f21f04831834f004e00644fb8ad71312041456740278016007c0108101069e152c04781790f82418c00881a5143e2f1c4c4810517710066005801f00420d3c05980e300220e941458027179200440cd8847062a0fec0e38018804f0d840d280110e8a001c3b781cd004b2efc0f7865280430d3c00f8011074a002c5d88bb70ff6007c00883a5004204145d740238afa00440718431086e0774036402186c200441d281a5146e007c5db838b08c61f3c3e1800b0516069c2c98a89011e07540bb884701e1007e00883a500160a2c0d38357039a164c2bf8a89011e02cc00f80210046431c3e780cd0f861ddc08d8177108e1342011c913180d008600881cd0b2615fc2338316803f069451b84670f3d002e00883a50015005e082801080171b5c008841b0d520fec0008381106221f420484050c460a2c0d380ff0016037c0598639000e073400b87450caa0c540af832b01ae166411581a90396225a00bc0070002004401981a7022602940158d190562194c04b8e8d002e110c1e38ddf1df2056476840179fea06147b5400b8dae004454484050ec90026202819a8007030410480648003000c0008005004100060058011000200a40f44001802200a400b800b0006007c0088e430ba600242558dfd007e45f402a84b50b2a00040d581a710c61bbc39a85930afe008c70d90fb0bfa48047248e4b0dce17342f8803b0db616c440d86330b51008e6fe8055002207440f6802305b21cb401e40238bea0212004c00b004e007c001800b1f5e386c02b85f500220b6417d800900b6021200bc00b00060044019800503d2188c00b8021065203a4117802b1a3200246fe4017863e0cac715400b8006005c0028dfd000e008c71580110a16142427881a5034e00940168ded04ca002c163889d00722a0c178849d005500b60d281a7005a302408089d4805b04940554025823237b444b80f1024a0e6c51b81030fc225da011cdfd002214240d2802e802f00440018017005200860038e2a802f00442028003003e005c00080110a1614240d281a70282474c557800505ee04548848e451bda014c0ed802d049a00da00bc0110a12000c00b81a502822abc00282f305de04842f081b30135005e008817102de0514629400985f60bcc7d785d3113a1c64020917d006218e4004853501e600940fe816301c9002628d8a5100120efa001c023002e01bc00f800303d21bbc2e981a5006a0b640218faf05e60bec1778267155e16542c98045018a227401040458a5e06cc06d402180423f742ce8fe480870b640378f6f095645f400080c5040616740108f7705f23d6201ac06f000607a42e98023002e007c0138f6f0e6a12ac8be803f000203142ca82030b3a164c7bb857f0e59009e0d28011028245bc1ca810512d1000e0088405000500860258021002100966dc89c68007008c1898017004a069403780110a161424278859100ca07ac360819b155e050400185d911de1aac072811b0f921cf401a40258022142400b801f0d521b5c23481a5004a2abc0208dc71ee1009603780110a1600cc78783bf00863462011c01700de008c4af8025041a35241b88211008233147fe4025841a3d7a011c007002e3d7c0088027008a00947fd840500463ff2022c011004e00cc00b8f5f0a160eb47fd81571e3a069c8b288111a31009e00b8f5f00de007c00880270a160eb41d283ab03d2382c7fd80eb251218a480081571ffe3f3c5af8f1d0c6a1ab4244878704920782013c0171ebe004455580251ff610143c1402582ae3c740d380ae8047004403781e90a16007c35480330462000438c8639055a0da440380b3208a13dc1a28d4501d9005e0378011023e005c0a7818d19d235246a5850b034e1644202803f1ffa1e0c8358211155611a40da86d680433e9c68640178042080c00080410022008c2858021040600040fb8211023e05240d3832904ca01bc0b280511e66325c3a5888300c6005c1788db8804700841018001023e01bc0224021823e01bc01080c500460094013804583d245f425540278022142c0d382651cf223bc2028075108e1b5c16287b68043004400f804b00ee1e84889803b02a2009c010903715063f72010c011003e012c03b87a1004e0524889803b0f4642ec28581a7008a008408c40459e2e2a0c79c403b898217c41e74027a2261a942fa80d28043004415082c70586000439081bf0b9a101481e401f8022001471c802101be3bbc022803b1e52007c7b4814f02a23fcc809850b054e0a8416382c320360004062820306621f5200fc03b1e52001471c802101be3bbc02281a71ace358c0088a7f2356142c1d281e92026056c7f98faf003e0b0c7eb90cd0002031444e80490026009c80c81d3202d00ee01080df1dde) (ReplayFast.packedGroup 6 0x2c001837d0022000401981a70e8a0d641578773020e31bc04381130f8214240e6906301fe297c44781910af22e3c238811f00ba0e34084894901761c7c2348226800700440008033001600240d381a50dfa001c0018509084e0e540e68bc9001a149429380ff0822003c00b8c41000a1f0466f90631152047c44789490e1a2f2c05f80a9071626442718dbf15a61114214401780060e5439d86fc800b003c00480010022000c2848427001a03fc208800b0af21bf45e483650e6e073429e8395000a05a462087c10f962034453801702fe1d3456986470d6208cc36b401780060e542428bb2801f00440018509084e0e5400381a702321c1c078894b06563c9a001c00317922eec0098011000200cc00481a7034a003a001c005000e1bf400880010066002c0b480090e8a15441b2800d022600ac2ba865300060e2c4c4912512422ecc3e787d701ee03e407e850b0f86228437780ff07a2146c20885db011e024c374847301ca1d3405d864f0c92108409b81288007004400080331795000600081a7136a00040d380030a06000c00081a70032005c13840198002069c00885090bd609c2001c4f90003000c5e1800900062e7c001801900362eac004800b024a12bc0d388930822115400083c1245204a405d801f04722c6410c826b038a1a041bb81ce803f115400083c100160e2c34181ce8037006425780030afe006c00b8bc9003e00840988ba480430d940058125000e194a00fc003003212bc00d80171792154400585750286007c2298021159a13d4088401b80062f0a00cc0030016004400c802300362ea45dc85790a1217ac5e48025176223e44098b70804b050c00c40238032000c0048011173614242f5800c80370064001801b08a62b4c010c45500020f04208800b112615e42bf8013179204c4002802118821f043e388271046113443785328043069c0808b11010603c200dc003175500660018bc30012004400d81cd072a14f43928bc9003200341b28c6b0f8e208c3b7864b0aee2eb200dc00917362e9c5df84530ede058456740198ede2eda001c0030efa004400c8509095e002c00d85eb10261b3c3e98c6f0f82418c52f8c02803f002400640198032006e00187770236004c1418b008033000c00581a70afe005c09880270f89005e2bf8009034a004439280130bd6142c3c080170282006442384930c761a6200cc005034e046419286cb19d1005e00885eb0afe0e4429180750bb21aaa001c00b06fa00245f4854f002e000c5b2911d1835005e0058017102602445c4401780220734392811a8007001c00b83570016000c60f81250ca622246094003834a15fc09880210bd60db427888250005005e3ad800b0012004408d87250026073418b80cb0475002e0058073034a004403e850900e1002e00581a51099002e00581a5148201a4039400b8012069400c8a170d52005c005884c80331aa40d2850100260a0c4fe4017834e06944c0400b8026070a004c019034a288400b801b003200245e4801f0016008c3ad876f036211945d84023803e005c00d801900122f241b281a5000e008c01280170012006c00c81a700b22eea011c0191765007e00c801100662f2c00b801900122f240d3838b0a7e002c5d940098022041400c8bbb003206945108009001600645d981250bd6004c00d80190f5213d456b8361000e4622004c00b003600640d2800917662eec51087a917950026004865f0ce200640d2801f0a260504077801103d60ffc36580008037069c4da8019803200440d380090cd600cc00d826c8033006c00c84f88037006400d80090cd6002c0088105034a29046088c6f0f82418c8638c1a803f0024335800b0ce20694008857f0bd613c428486ab0005006e00d828b002207340038357022600ac32983a501a9006e1458011039a00642bf80330eca142c01040198516069c0d280110d52006400d801f004621340e6802780b2030a011c01b0d52069c138401f8036069c00f801b00320044354828b034a31bc3e090630efa1ddc06881cd04b5007e3be858880370a2c009801b002207341418af68037004c00c8007050613d40d381a5132621d44fe40198032004c005828315e10066354828b00220064285813280331aa43e2400b874a0042004c0110032142c005850900ea211c00f800900421df401180110016069400c8005003601d4423850b153d008e0058019002214242858075108e007c004802106ae069463587c120c6008c863884c80471df4610402186ae06945208c1118d61f0483190c7016d00260058bc300320024008401f834e26d40058019034e004403a884704e1006600c81a700220e9400f89af0016272c14582831326004c4e7876f1042274200fc0190016069c0d2801f0a921bf4010897f13060a0c00989928043006400f8549002e1bf400581a70042275c4ee848f0506269c4c980b30f1e09f44d0402180321bf400581a7002605ca00fc011020a007c00c8011074e0ea400581a70042274c32889248043008400f80230af205a400c800b218e11bc27a81250f9e1f443cc84c50782000421e88051b3e1b0c27c40238032002c0d381a512fe0a0c4c980130d79008600c81a7034a25ec00f8019034e008c0108992804705a400c81a7002602cc2ab89c5137e103c863846f0aea246a010c01f0032)) (q (ReplayFast.packedGroup 3 0x11c408489070f1d002e00a87c1000a120c005800306fa004c00b80190a9e17bc88e83888033002410b4017802a1f040048be70bde2bda00ac01100060004019800b20c6431c04f8013002d001e1ca80058006069c002800713c2003e009899304fe2632003c00306ae0014005837d0022000401981a5000e15ec0078c1518de1ea43e0809f00ba418c454857d0a1202ec88080ad19b61bbc00a838d023e13a468c870d04fe1d8457f86812139003e00580030022004c2d0800f0f82418c863801795ee09fc551400f800600246378af10bde2f92003c00306ae00140038011000200cc0058c31182e16840cf8c22800b) (q (ReplayFast.packedGroup 1 0x142858003000200cc00481a70dde00543e0800b001a007420e85ef01ee019c047851b00262bfc3b98b008027001437c8011000600040198d1904f2) (ReplayFast.packedGroup 0 0x4400180010066069c00289e3001e093a002c0070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34608 : (runProg 6 (evenMask 217) (s34608,get4 s34608 0) p34608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h72 h76 h80 h84 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,(R Z7708 u104 104),(R u1 Z3 1)⟩,⟨(R u24 Z1000 24),Z5225,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1853,(R Z5834 u103 103),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6773,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1214 24),(R Z5376 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2133 u97 97),Z6066,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2787,Z6923,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4411 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1402,(R (R Z5507 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u12 Z2260 12),Z6286,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2992,Z7177,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5070 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),(R Z6602 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3284 64),Z7390,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7777,Z35⟩,⟨(R u93 Z1083 93),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z5860 u60 60) u124 124),Z1940,Z1940⟩,⟨(R Z2654 u60 60),Z6813,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 Z275 72),Z3874,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1307,(R Z5404 u84 84),Z1307,Z1307⟩,⟨(R u98 Z2176 98),Z6115,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2836 u103 103),Z6986,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R Z4541 u60 60) u96 96) u124 124),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1430 12),Z5550,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2314 109),Z6394,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,Z7242,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5113,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5723 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z6636,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3351,Z7532,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3715,(R Z7808 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1143 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1983,Z5966,Z1983,Z1983⟩,⟨(R u113 Z2719 113),Z6853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z319,Z4162,Z319,Z319⟩,⟨Z1346,(R Z5432 u96 96),Z1346,Z1346⟩,⟨Z2209,Z6164,Z2209,Z2209⟩,⟨(R u64 (R u24 Z2855 24) 64),Z7039,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4623 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6442,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7284,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z908,(R Z5168 u103 103),Z908,Z908⟩,⟨Z1765,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1765,Z1765⟩,⟨Z2522,Z6682,Z2522,Z2522⟩,⟨Z3451,Z7552,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,(R (R Z5332 u84 84) u103 103),Z1192,Z1192⟩,⟨Z2044,Z6012,Z2044,Z2044⟩,⟨Z2769,Z6876,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4254 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1377,Z5476,Z1377,Z1377⟩,⟨Z2233,Z6238,Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z7100,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4691,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z6526,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7346,Z3237,Z3237⟩⟩,⟨⟨Z981,(R (R Z5190 u60 60) u124 124),Z981,Z981⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6742,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3498,(R Z7607 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7713,(R u1 Z8 1)⟩,⟨Z1004,Z5234,Z1004,Z1004⟩,⟨(R u98 Z1860 98),(R (R Z5840 u60 60) u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2617 113),Z6797,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5381 u84 84),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,⟨Z2801,Z6948,Z2801,Z2801⟩⟩,⟨⟨Z492,(R Z4426 u96 96),Z492,Z492⟩,⟨Z1408,(R Z5524 u103 103),Z1408,Z1408⟩,⟨Z2273,Z6366,Z2273,Z2273⟩,⟨(R Z2996 u124 124),Z7202,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,(R Z5081 u84 84),Z724,Z724⟩,⟨(R u29 Z1568 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,(R Z6610 u104 104),Z2435,Z2435⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7494,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,Z7784,(R u1 Z40 1)⟩,⟨(R u24 Z1107 24),Z5279,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1948,(R (R Z5866 u60 60) u124 124),Z1948,Z1948⟩,⟨(R (R Z2676 u84 84) u124 124),Z6830,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z284 72),Z3880,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1326,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1326,Z1326⟩,⟨(R u98 Z2180 98),Z6126,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2840,Z7003,Z2840,Z2840⟩⟩,⟨⟨Z524,(R Z4551 u96 96),Z524,Z524⟩,⟨(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R Z5560 u103 103),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1464 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2318 109),Z6416,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u124 124),(R Z7257 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R Z5127 u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u98 Z1751 98),(R (R Z5728 u96 96) u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2505 49),Z6648,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7536,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7819,(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z5311 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,Z5980,Z1996,Z1996⟩,⟨Z2742,(R Z6860 u104 104),Z2742,Z2742⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4178 u60 60) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1350,Z5442,Z1350,Z1350⟩,⟨Z2213,Z6198,Z2213,Z2213⟩,⟨(R u24 Z2859 24),Z7082,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4643 u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R Z6502 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3170 64),Z7311,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R Z931 u84 84),Z5172,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1786,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1786,Z1786⟩,⟨(R u49 Z2527 49),Z6696,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,Z7559,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5337 u60 60) u84 84) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2055 u8 8),Z6020,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2773,Z6892,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,(R Z5484 u103 103),Z1384,Z1384⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨Z2946,(R Z7120 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4711 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6574,Z2382,Z2382⟩,⟨(R Z3260 u128 128),(R Z7362 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R Z5194 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1825,(R (R Z5811 u60 60) u124 124),Z1825,Z1825⟩,⟨(R u49 Z2578 49),Z6753,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7613,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7725,(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),(R Z5250 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1873 45),(R (R Z5847 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2641,Z6801,Z2641,Z2641⟩⟩,⟨⟨Z255,Z3854,Z255,Z255⟩,⟨(R u29 Z1255 29),(R Z5389 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2160 u34 34),Z6088,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2815,Z6953,Z2815,Z2815⟩⟩,⟨⟨Z504,Z4463,Z504,Z504⟩,⟨Z1412,(R Z5535 u96 96),Z1412,Z1412⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6371 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3017,Z7208,Z3017,Z3017⟩⟩,⟨⟨(R Z747 u16 16),Z5089,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5709 u96 96) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2468 80),(R Z6618 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,Z7513,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R Z7798 u104 104),(R u65 Z63 65)⟩,⟨Z1114,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1114,Z1114⟩,⟨(R u98 Z1957 98),(R (R Z5872 u60 60) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6834,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z288 72),Z3888,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1333,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1333,Z1333⟩,⟨Z2191,(R Z6140 u104 104),Z2191,Z2191⟩,⟨Z2846,(R Z7010 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z551,Z4575,Z551,Z551⟩,⟨(R u29 Z1483 29),(R Z5564 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3050 u124 124),(R Z7265 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5142 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1755 98),(R Z5734 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2510 113),Z6660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,(R Z7541 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3737,Z7835,(R u1 Z101 1)⟩,⟨(R u24 Z1153 24),(R Z5317 u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2031,Z5996,Z2031,Z2031⟩,⟨Z2754,Z6865,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z331 72),Z4199,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1356,(R Z5460 u96 96),Z1356,Z1356⟩,⟨Z2218,Z6207,Z2218,Z2218⟩,⟨(R (R Z2889 u88 88) u104 104),Z7088,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4662 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1499 93),(R Z5604 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z6510,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3205 u128 128),Z7316,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z936,Z5177,Z936,Z936⟩,⟨Z1791,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2550 113),Z6720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,Z7581,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3797,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1200,(R Z5353 u84 84),Z1200,Z1200⟩,⟨(R u45 Z2090 45),Z6034,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2777,Z6897,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4358 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1391,(R (R Z5491 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2242,(R Z6264 u104 104),Z2242,Z2242⟩,⟨(R Z2968 u60 60),Z7138,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4727 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5659 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6582,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),(R Z7371 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z992,(R Z5204 u84 84),Z992,Z992⟩,⟨Z1835,(R Z5817 u103 103),Z1835,Z1835⟩,⟨(R u49 Z2589 49),Z6758,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3547,Z7625,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7772 u104 104),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R (R Z5260 u96 96) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5854 u60 60) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2650 u60 60),Z6809,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z268 u8 8),Z3861,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u98 Z2170 98),Z6106,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2822,(R Z6963 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R Z508 u76 76),Z4507,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5541 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2302 45),Z6380,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3023 u60 60),Z7223,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z756 80),Z5105,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u64 (R u24 Z1615 24) 64),(R (R Z5717 u96 96) u103 103),(R u64 (R u24 Z1615 24) 64),(R u64 (R u24 Z1615 24) 64)⟩,⟨(R u49 Z2491 49),Z6630,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,Z7517,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R Z7803 u104 104),(R u65 Z67 65)⟩,⟨Z1138,Z5297,Z1138,Z1138⟩,⟨(R u98 Z1969 98),Z5954,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2705,(R Z6848 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z298,Z4123,Z298,Z298⟩,⟨Z1342,Z5422,Z1342,Z1342⟩,⟨Z2204,Z6150,Z2204,Z2204⟩,⟨(R u24 Z2850 24),Z7016,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z557,Z4599,Z557,Z557⟩,⟨(R u93 Z1487 93),Z5573,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z6432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7270 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z894,(R Z5147 u96 96),Z894,Z894⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5739 u96 96),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z6668,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,Z7546,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R Z5323 u84 84),Z1167,Z1167⟩,⟨Z2036,Z6004,Z2036,Z2036⟩,⟨Z2762,Z6870,Z2762,Z2762⟩⟩,⟨⟨Z343,(R (R Z4242 u60 60) u124 124),Z343,Z343⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨Z2893,Z7093,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4681 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1504 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z6516,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3209,(R Z7324 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z960,Z5182,Z960,Z960⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5780 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6734,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3488,Z7598,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3808,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1206 24),(R (R Z5369 u84 84) u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2116 109),Z6050,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,(R Z6909 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z460 12),Z4383,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1395,(R (R Z5500 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u12 Z2249 12),Z6272,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2982,Z7153,Z2982,Z2982⟩⟩,⟨⟨(R Z693 u16 16),(R Z5062 u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),Z6590,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3274 64),Z7377,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u24 Z996 24),Z5213,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u98 Z1846 98),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2603 113),Z6768,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7709 u104 104),(R u1 Z4 1)⟩,⟨(R u24 Z1001 24),(R Z5227 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1854,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6774,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1216 24),(R Z5377 u84 84),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2136,Z6068,Z2136,Z2136⟩,⟨Z2795,(R Z6924 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u12 Z475 12),Z4415,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1405,(R (R Z5518 u60 60) u124 124),Z1405,Z1405⟩,⟨(R Z2263 u60 60),Z6350,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2993 u124 124),(R Z7180 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z709 80),Z5071,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1565 29),Z5694,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R Z6604 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z7490,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7778,(R u1 Z36 1)⟩,⟨Z1091,(R Z5266 u96 96),Z1091,Z1091⟩,⟨(R Z1945 u34 34),(R (R Z5861 u60 60) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2660,Z6814,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z276 72),Z3875,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1321,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1321,Z1321⟩,⟨(R u98 Z2177 98),Z6116,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R Z2837 u103 103),Z6987,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1435 u60 60),(R Z5551 u103 103),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2315 109),Z6406,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z7243,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z807 80),(R Z5116 u96 96),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5724 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2497 49),Z6638,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3352,Z7533,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R Z7809 u104 104),Z88⟩,⟨(R Z1144 u88 88),Z5308,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨(R u113 Z2720 113),(R Z6856 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z320,Z4163,Z320,Z320⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨(R u24 Z2856 24),Z7042,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4627 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),Z5582,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),Z6444,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7285,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R (R (R Z5169 u60 60) u103 103) u124 124),Z926,Z926⟩,⟨Z1770,(R (R (R Z5747 u60 60) u96 96) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z6684,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,Z7553,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5334 u84 84),Z1193,Z1193⟩,⟨Z2047,Z6014,Z2047,Z2047⟩,⟨Z2770,Z6885,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4258 u84 84),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1380,Z5477,Z1380,Z1380⟩,⟨Z2235,Z6242,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z7101,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4698 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z6570 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3255,Z7347,Z3255,Z3255⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5191 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1818,(R Z5795 u103 103),Z1818,Z1818⟩,⟨Z2575,Z6743,Z2575,Z2575⟩,⟨Z3500,(R Z7608 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,Z7714,(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5244 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1864,Z5841,Z1864,Z1864⟩,⟨Z2626,(R Z6798 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5386 u84 84),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2157 u34 34),Z6080,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2803,Z6950,Z2803,Z2803⟩⟩,⟨⟨Z495,Z4442,Z495,Z495⟩,⟨Z1409,Z5526,Z1409,Z1409⟩,⟨Z2279,Z6368,Z2279,Z2279⟩,⟨(R Z2998 u124 124),Z7204,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z741,(R Z5084 u84 84),Z741,Z741⟩,⟨(R u29 Z1569 29),Z5703,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u64 Z2443 64),(R Z6612 u104 104),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3317,Z7495,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,Z7785,(R u1 Z41 1)⟩,⟨(R u24 Z1108 24),Z5281,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1949 u34 34),(R (R Z5867 u60 60) u124 124),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2677 u84 84),(R Z6831 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z285 72),Z3881,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1327,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1327,Z1327⟩,⟨(R u98 Z2182 98),Z6134,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2841,Z7004,Z2841,Z2841⟩⟩,⟨⟨Z528,(R Z4559 u103 103),Z528,Z528⟩,⟨(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R Z5561 u103 103),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1465 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2319 109),(R Z6418 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u124 124),Z7258,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5132,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1752 98),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2506 113),Z6654,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,Z7537,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,Z7821,(R u1 Z92 1)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨Z1998,Z5986,Z1998,Z1998⟩,⟨Z2748,(R Z6861 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4179 u60 60) u124 124),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1353,(R Z5443 u96 96),Z1353,Z1353⟩,⟨Z2214,Z6200,Z2214,Z2214⟩,⟨(R u64 (R u24 Z2860 24) 64),Z7084,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4647 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1496 93),(R (R Z5600 u96 96) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R Z6504 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3171 64),(R Z7312 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R Z932 u84 84),Z5174,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1787,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2529 49),Z6704,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,Z7562,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R Z5339 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2056 u8 8),Z6022,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2774,(R Z6893 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1385,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1385,Z1385⟩,⟨Z2239,Z6258,Z2239,Z2239⟩,⟨Z2952,Z7121,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4722 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5654 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6576,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u128 128),Z7363,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z988,(R (R Z5197 u84 84) u96 96),Z988,Z988⟩,⟨Z1826,Z5812,Z1826,Z1826⟩,⟨(R u49 Z2579 49),Z6755,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3514,Z7614,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z7769 u104 104),(R u65 Z22 65)⟩,⟨Z1009,Z5254,Z1009,Z1009⟩,⟨(R u109 Z1905 109),Z5849,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2644,Z6802,Z2644,Z2644⟩⟩,⟨⟨Z256,Z3855,Z256,Z256⟩,⟨(R u29 Z1267 29),(R (R Z5391 u84 84) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2162 u34 34),Z6090,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2817,Z6955,Z2817,Z2817⟩⟩,⟨⟨Z505,Z4467,Z505,Z505⟩,⟨Z1413,(R Z5536 u96 96),Z1413,Z1413⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6372 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3018,Z7209,Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5099 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5711 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2474 80),(R Z6620 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3321,(R Z7514 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7799 u104 104),(R u65 Z64 65)⟩,⟨Z1127,(R Z5291 u103 103),Z1127,Z1127⟩,⟨Z1960,Z5874,Z1960,Z1960⟩,⟨Z2681,Z6835,Z2681,Z2681⟩⟩,⟨⟨(R u72 Z289 72),Z3889,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1335,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1335,Z1335⟩,⟨Z2197,Z6142,Z2197,Z2197⟩,⟨(R u24 Z2847 24),(R Z7011 u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z554,(R (R Z4579 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1484 93),(R Z5565 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z6426,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z7266 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5144 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1756 98),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2511 113),Z6662,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R Z7542 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,Z7844,(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),(R Z5318 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2032,(R Z5998 u104 104),Z2032,Z2032⟩,⟨Z2757,Z6866,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z332 72),Z4215,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1357,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1357,Z1357⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7089,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4663 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1501 29),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6512,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3206 u128 128),Z7318,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z941,Z5179,Z941,Z941⟩,⟨Z1799,(R (R Z5771 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6724,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3464,Z7582,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3799,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u24 Z1202 24),(R Z5357 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2095 45),Z6036,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2778,Z6899,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z4363,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,Z5493,Z1392,Z1392⟩,⟨Z2243,Z6265,Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z7139,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z671,Z4731,Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),Z6584,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3268 64),(R Z7372 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z993,(R (R (R Z5205 u60 60) u84 84) u124 124),Z993,Z993⟩,⟨Z1836,(R Z5819 u103 103),Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6759,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3550,(R Z7697 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R Z7773 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R Z5261 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R (R Z5857 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2651,(R Z6810 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z269 u8 8),Z3866,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5399 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u98 Z2171 98),Z6108,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2828,Z6965,Z2828,Z2828⟩⟩,⟨⟨(R Z509 u76 76),(R Z4527 u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5543 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2306 45),Z6382,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3037,Z7239,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z757 80),(R Z5107 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u64 (R u24 Z1621 24) 64),(R Z5719 u96 96),(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R u49 Z2492 49),Z6632,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,Z7518,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3707,(R Z7804 u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1139,Z5299,Z1139,Z1139⟩,⟨(R Z1974 u104 104),Z5958,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1343,(R Z5423 u103 103),Z1343,Z1343⟩,⟨Z2205,Z6154,Z2205,Z2205⟩,⟨(R u64 Z2851 64),Z7017,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z558,(R (R Z4611 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1488 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6434,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7273,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z904,(R (R Z5154 u60 60) u124 124),Z904,Z904⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2517 113),Z6676,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,Z7547,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1186,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1186,Z1186⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨Z2763,Z6871,Z2763,Z2763⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4243 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,Z5467,Z1368,Z1368⟩,⟨Z2224,Z6218,Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z7096,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4682 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1505 29),Z5623,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z6518,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7328,Z3211,Z3211⟩⟩,⟨⟨Z962,(R (R Z5187 u60 60) u124 124),Z962,Z962⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5783 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z6735,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,Z7599,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3809,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 Z1208 24),(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2121 109),Z6052,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,Z6910,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z462 12),(R Z4390 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1396,(R (R Z5503 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z6274,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2989,Z7154,Z2989,Z2989⟩⟩,⟨⟨(R Z694 u16 16),(R Z5065 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5674,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6592,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3278 64),Z7378,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z997,Z5218,Z997,Z997⟩,⟨(R u98 Z1847 98),(R Z5827 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2604 113),Z6770,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3574,(R Z7705 u104 104),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R Z7710 u104 104),(R u1 Z6 1)⟩,⟨(R u24 Z1002 24),Z5231,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u98 Z1858 98),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2615 113),Z6793,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1219 24),(R Z5378 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2139,(R Z6070 u104 104),Z2139,Z2139⟩,⟨Z2796,Z6925,Z2796,Z2796⟩⟩,⟨⟨Z478,Z4419,Z478,Z478⟩,⟨Z1406,(R Z5521 u96 96),Z1406,Z1406⟩,⟨Z2269,Z6352,Z2269,Z2269⟩,⟨(R Z2994 u124 124),Z7181,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z711 80),(R Z5075 u84 84),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1566 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R Z6606 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7492,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3679,Z7782,(R u1 Z37 1)⟩,⟨Z1095,(R Z5267 u96 96),Z1095,Z1095⟩,⟨(R Z1946 u34 34),Z5862,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2666,Z6815,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z277 72),Z3878,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1322,(R Z5407 u84 84),Z1322,Z1322⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨(R Z2838 u103 103),(R Z7001 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5556 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2316 109),Z6408,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,Z7244,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5121,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u98 Z1749 98),(R (R Z5725 u96 96) u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2498 49),Z6639,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3353,Z7534,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R Z7810 u104 104),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z5309,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,Z5976,Z1987,Z1987⟩,⟨Z2731,(R Z6857 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u8 8),Z4167,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1348,Z5436,Z1348,Z1348⟩,⟨Z2211,Z6184,Z2211,Z2211⟩,⟨(R u64 Z2857 64),Z7054,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4633 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6498,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z7307,Z3158,Z3158⟩⟩,⟨⟨Z927,(R Z5170 u103 103),Z927,Z927⟩,⟨Z1782,(R Z5748 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6692,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7554,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R Z5335 u84 84),Z1194,Z1194⟩,⟨(R Z2053 u8 8),Z6016,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2771,Z6888,Z2771,Z2771⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4282 u84 84) u103 103),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1381,(R (R Z5478 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2236,Z6244,Z2236,Z2236⟩,⟨(R u113 Z2934 113),Z7103,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4699 u60 60) u124 124),Z618,Z618⟩,⟨(R u29 Z1510 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R Z6571 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3258 u128 128),Z7348,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z5192,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1823,(R (R Z5799 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2576 49),Z6748,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R Z7610 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,Z7716,(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),(R Z5247 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1869 u104 104),Z5842,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2628,Z6799,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3843,Z244,Z244⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2158 u34 34),Z6082,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2807,(R Z6951 u104 104),Z2807,Z2807⟩⟩,⟨⟨Z502,(R (R Z4458 u60 60) u124 124),Z502,Z502⟩,⟨Z1410,(R (R Z5529 u60 60) u124 124),Z1410,Z1410⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6369 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2999,Z7206,Z2999,Z2999⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2452 64),(R Z6614 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,Z7789,(R u1 Z43 1)⟩,⟨(R u24 Z1109 24),(R (R Z5282 u60 60) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1950 u34 34),(R (R Z5869 u60 60) u124 124),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6832,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z286 72),Z3884,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1328,(R Z5413 u84 84),Z1328,Z1328⟩,⟨Z2185,Z6136,Z2185,Z2185⟩,⟨(R u24 Z2844 24),Z7005,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z531,Z4563,Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5562 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R Z6420 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u124 124),Z7259,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5140 u96 96) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1753 98),(R (R Z5731 u96 96) u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z7539 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,Z7825,(R u1 Z99 1)⟩,⟨(R u24 Z1149 24),(R Z5313 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1999,Z5988,Z1999,Z1999⟩,⟨Z2750,Z6863,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z328 72),Z4183,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1354,(R Z5457 u96 96),Z1354,Z1354⟩,⟨Z2215,(R Z6202 u104 104),Z2215,Z2215⟩,⟨Z2867,Z7086,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z569 12),Z4651,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),(R Z5601 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6506,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,Z7313,Z3183,Z3183⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5175 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1788,(R (R Z5758 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2531 49),Z6717,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,Z7579,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨(R Z1198 u88 88),(R Z5345 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z6024,Z2083,Z2083⟩,⟨Z2775,Z6894,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z5487 u103 103),Z1388,Z1388⟩,⟨Z2240,Z6260,Z2240,Z2240⟩,⟨Z2964,Z7124,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4723 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5655 u96 96) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),Z6578,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3263,Z7364,Z3263,Z3263⟩⟩,⟨⟨(R u24 Z990 24),(R Z5198 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,(R (R Z5814 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z6756 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3545,Z7618,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7770 u104 104),(R u65 Z24 65)⟩,⟨Z1013,(R (R Z5255 u60 60) u124 124),Z1013,Z1013⟩,⟨(R u109 Z1906 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,Z6803,Z2647,Z2647⟩⟩,⟨⟨Z265,Z3856,Z265,Z265⟩,⟨(R u93 Z1281 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2164 98),Z6094,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2818,Z6957,Z2818,Z2818⟩⟩,⟨⟨(R Z506 u76 76),(R Z4470 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R Z5538 u96 96),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6374,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3020 u60 60),Z7211,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z750,Z5100,Z750,Z750⟩,⟨(R u93 Z1594 93),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6622 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3325,Z7515,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3692,(R Z7800 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1128,Z5294,Z1128,Z1128⟩,⟨(R u98 Z1967 98),Z5875,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u49 Z2682 49),Z6836,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z3890,Z290,Z290⟩,⟨Z1336,(R Z5417 u84 84),Z1336,Z1336⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨(R u64 Z2848 64),(R Z7012 u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z555,Z4583,Z555,Z555⟩,⟨(R u93 Z1485 93),Z5568,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6428,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R Z7267 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1757 98),(R Z5736 u96 96),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2512 113),Z6664,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3386,(R Z7543 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,Z7846,(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),(R (R Z5319 u84 84) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2033,(R Z6000 u104 104),Z2033,Z2033⟩,⟨Z2758,Z6867,Z2758,Z2758⟩⟩,⟨⟨(R u72 Z334 72),(R Z4223 u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1358,(R Z5462 u96 96),Z1358,Z1358⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7091,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z579 12),Z4667,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1502 29),(R Z5607 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6514,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3207 u128 128),Z7321,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z957,(R (R Z5180 u60 60) u124 124),Z957,Z957⟩,⟨Z1800,Z5775,Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6725,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,Z7584,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3800,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1203 24),(R Z5359 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),Z6038,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6904,Z2779,Z2779⟩⟩,⟨⟨Z455,Z4367,Z455,Z455⟩,⟨Z1393,Z5495,Z1393,Z1393⟩,⟨(R u12 Z2246 12),Z6267,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2978,(R Z7146 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z688,(R Z5057 u84 84),Z688,Z688⟩,⟨(R Z1552 u96 96),(R Z5662 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2395 45),Z6586,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3272 64),(R Z7373 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u24 Z994 24),Z5208,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6760,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3564,Z7698,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7774 u104 104),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z5262 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1928,Z5858,Z1928,Z1928⟩,⟨(R Z2652 u60 60),Z6811,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u98 Z2173 98),Z6113,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2831,Z6983,Z2831,Z2831⟩⟩,⟨⟨(R Z511 u76 76),(R Z4531 u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1425 12),Z5545,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,(R Z7240 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z767,Z5111,Z767,Z767⟩,⟨(R u64 (R u24 Z1624 24) 64),(R Z5721 u96 96),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2493 49),Z6634,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R Z7805 u104 104),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5300 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1978,Z5962,Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z6850,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,(R Z4147 u96 96),Z314,Z314⟩,⟨Z1344,Z5427,Z1344,Z1344⟩,⟨Z2206,Z6156,Z2206,Z2206⟩,⟨Z2852,Z7022,Z2852,Z2852⟩⟩,⟨⟨(R Z559 u76 76),Z4615,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),Z5576,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7274,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z906,(R (R Z5162 u60 60) u124 124),Z906,Z906⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5741 u96 96),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2519 113),Z6678,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z7548,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,(R Z5328 u84 84),Z1187,Z1187⟩,⟨Z2041,Z6008,Z2041,Z2041⟩,⟨Z2764,Z6874,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z380 72),Z4247,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1369,(R (R Z5470 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2225,Z6220,Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z7098,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4683 u60 60) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z6520,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3216 64),Z7344,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z979,Z5188,Z979,Z979⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5786 u60 60) u124 124),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6737,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3491,(R Z7605 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3811,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 Z1210 24),(R (R Z5374 u84 84) u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u109 Z2122 109),Z6058,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z6918,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z470 12),Z4395,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1400,Z5504,Z1400,Z1400⟩,⟨(R u12 Z2255 12),Z6278,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2990,Z7159,Z2990,Z2990⟩⟩,⟨⟨(R Z695 u16 16),Z5067,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6594,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3279 64),Z7383,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z998,(R (R Z5219 u60 60) u124 124),Z998,Z998⟩,⟨(R u98 Z1848 98),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2605 113),(R Z6771 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,(R Z7706 u104 104),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7712,(R u1 Z7 1)⟩,⟨Z1003,(R (R Z5232 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u98 Z1859 98),Z5839,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2616 113),Z6795,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2146,Z6074,Z2146,Z2146⟩,⟨Z2797,Z6946,Z2797,Z2797⟩⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨Z1407,Z5522,Z1407,Z1407⟩,⟨Z2270,Z6358,Z2270,Z2270⟩,⟨(R Z2995 u124 124),Z7183,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z722,(R (R Z5077 u84 84) u96 96),Z722,Z722⟩,⟨(R u29 Z1567 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),(R Z6608 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z7493 u104 104),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,Z7783,(R u1 Z38 1)⟩,⟨(R u24 Z1096 24),(R (R Z5274 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1947 u34 34),(R (R Z5863 u60 60) u124 124),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R Z2675 u124 124),Z6816,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨Z1323,(R Z5408 u84 84),Z1323,Z1323⟩,⟨(R u98 Z2179 98),Z6120,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2839 u103 103),Z7002,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4547 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5558,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3045,Z7245,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5125,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u98 Z1750 98),(R (R Z5726 u96 96) u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2503 49),Z6640,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3357,Z7535,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,Z7818,(R u1 Z90 1)⟩,⟨Z1146,(R (R Z5310 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1990,Z5978,Z1990,Z1990⟩,⟨Z2734,(R Z6858 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R Z322 u8 8),Z4175,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1349,(R (R Z5440 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,⟨(R u64 (R u24 Z2858 24) 64),Z7057,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z564,(R (R (R Z4639 u60 60) u103 103) u124 124),Z564,Z564⟩,⟨(R u93 Z1494 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6500,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3169 64),Z7309,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z5171 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1783,(R Z5749 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2526 49),Z6694,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,Z7555,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),(R Z5336 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2054 u8 8),Z6018,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2772,Z6890,Z2772,Z2772⟩⟩,⟨⟨Z406,(R Z4297 u84 84),Z406,Z406⟩,⟨Z1383,(R Z5482 u103 103),Z1383,Z1383⟩,⟨Z2237,Z6250,Z2237,Z2237⟩,⟨Z2942,Z7119,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4710 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1526,(R (R Z5650 u60 60) u124 124),Z1526,Z1526⟩,⟨Z2381,(R Z6572 u104 104),Z2381,Z2381⟩,⟨(R Z3259 u128 128),Z7351,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),(R Z5193 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,(R (R Z5804 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2577 49),Z6750,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7719,(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),Z5249,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1871,(R (R Z5844 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2640,Z6800,Z2640,Z2640⟩⟩,⟨⟨Z247,Z3850,Z247,Z247⟩,⟨Z1254,(R Z5388 u84 84),Z1254,Z1254⟩,⟨Z2159,Z6086,Z2159,Z2159⟩,⟨Z2810,Z6952,Z2810,Z2810⟩⟩,⟨⟨Z503,(R (R Z4459 u60 60) u124 124),Z503,Z503⟩,⟨Z1411,(R (R Z5534 u96 96) u103 103),Z1411,Z1411⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6370 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3015,(R Z7207 u104 104),Z3015,Z3015⟩⟩,⟨⟨(R Z746 u16 16),(R Z5087 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u16 16),(R Z6616 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3319,Z7498,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R Z7797 u104 104),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),(R Z5288 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z1956 98),(R (R Z5870 u60 60) u124 124),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6833,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),Z3885,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1330,(R Z5414 u84 84),Z1330,Z1330⟩,⟨Z2189,(R Z6138 u104 104),Z2189,Z2189⟩,⟨(R u64 Z2845 64),(R Z7009 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z550,Z4567,Z550,Z550⟩,⟨(R u29 Z1476 29),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6422,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3049 u124 124),Z7260,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5141 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1754 98),(R Z5732 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R Z7540 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,Z7833,(R u1 Z100 1)⟩,⟨(R u24 Z1151 24),(R Z5314 u84 84),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨Z2751,Z6864,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z329 72),Z4187,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1355,(R Z5458 u96 96),Z1355,Z1355⟩,⟨Z2217,(R Z6204 u104 104),Z2217,Z2217⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7087 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4659,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1498 93),(R Z5602 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z6508,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3202,Z7314,Z3202,Z3202⟩⟩,⟨⟨Z934,Z5176,Z934,Z934⟩,⟨Z1789,(R Z5762 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6718,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,(R Z7580 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨(R Z1199 u88 88),(R (R (R Z5349 u60 60) u84 84) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2776,Z6895,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z4354,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z5490,Z1389,Z1389⟩,⟨Z2241,(R Z6262 u104 104),Z2241,Z2241⟩,⟨Z2965,(R Z7137 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4726 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5657 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6580,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3266 64),(R Z7370 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z991,(R Z5199 u84 84),Z991,Z991⟩,⟨Z1828,(R (R Z5815 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6757,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,Z7621,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z7771 u104 104),(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R Z5259 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R Z5851 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2649 u60 60),Z6807,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z267,Z3857,Z267,Z267⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,Z6096,Z2165,Z2165⟩,⟨Z2820,Z6962,Z2820,Z2820⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4503 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1416 12),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3021 u60 60),(R Z7219 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),(R Z5104 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),(R Z5716 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R Z6624 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3327,Z7516,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3694,(R Z7801 u104 104),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z5295 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u98 Z1968 98),Z5935,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u49 Z2687 49),Z6837,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z291,Z3892,Z291,Z291⟩,⟨Z1341,(R Z5420 u96 96),Z1341,Z1341⟩,⟨Z2199,Z6148,Z2199,Z2199⟩,⟨(R u64 (R u24 Z2849 24) 64),(R Z7014 u104 104),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z556,Z4587,Z556,Z556⟩,⟨(R u93 Z1486 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6430,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7269 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,(R Z5146 u96 96),Z883,Z883⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5737 u96 96),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2514 113),Z6666,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3390,(R Z7544 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1158 24),(R Z5321 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2035,Z6002,Z2035,Z2035⟩,⟨Z2760,Z6869,Z2760,Z2760⟩⟩,⟨⟨Z340,Z4227,Z340,Z340⟩,⟨Z1359,(R Z5463 u96 96),Z1359,Z1359⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7092,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4671,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1503 29),Z5618,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z6515,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3208 u128 128),Z7323,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z959,Z5181,Z959,Z959⟩,⟨Z1801,(R (R Z5776 u60 60) u124 124),Z1801,Z1801⟩,⟨(R u113 Z2553 113),Z6726,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,(R Z7597 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3806,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1205 24),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2115 109),Z6046,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z6908,Z2780,Z2780⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨Z1394,(R (R Z5496 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2247,Z6270,Z2247,Z2247⟩,⟨Z2979,(R Z7148 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z692 u16 16),Z5060,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,Z5668,Z1553,Z1553⟩,⟨(R u45 Z2396 45),Z6588,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3273 64),(R Z7375 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u24 Z995 24),(R Z5211 u96 96),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1838,(R Z5824 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6766,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7699,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3671,Z7776,(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1082 93),(R Z5264 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨(R Z2653 u60 60),Z6812,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z273 u8 8),Z3873,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1304,(R Z5401 u84 84),Z1304,Z1304⟩,⟨Z2175,Z6114,Z2175,Z2175⟩,⟨(R Z2834 u103 103),(R Z6984 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z512,(R Z4534 u96 96),Z512,Z512⟩,⟨(R u12 Z1427 12),(R (R Z5548 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2313 109),Z6390,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z7241,Z3041,Z3041⟩⟩,⟨⟨Z776,(R (R Z5112 u60 60) u124 124),Z776,Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z6635,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3341,(R Z7531 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3710,(R Z7806 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1142 u88 88),Z5302,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1982,Z5964,Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z6851,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z316,Z4151,Z316,Z316⟩,⟨Z1345,(R (R Z5428 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨(R u24 Z2853 24),Z7029,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z560 u76 76),Z4619,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6440,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7278,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z907,(R Z5166 u103 103),Z907,Z907⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5742 u96 96),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6680,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3437,Z7550,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,(R Z5330 u84 84),Z1191,Z1191⟩,⟨Z2042,Z6010,Z2042,Z2042⟩,⟨Z2768,Z6875,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4251,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1374,(R Z5473 u103 103),Z1374,Z1374⟩,⟨Z2230,Z6228,Z2230,Z2230⟩,⟨(R u113 Z2927 113),(R Z7099 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4687,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5632,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z6522,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3218 64),(R Z7345 u104 104),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z980,Z5189,Z980,Z980⟩,⟨(R Z1815 u97 97),(R (R Z5787 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2557 113),Z6741,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z7606 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3813,Z194,Z194⟩,⟨(R u24 Z1212 24),(R Z5375 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),Z6060,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2785,Z6921,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4410 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1401,(R (R Z5506 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u12 Z2257 12),Z6280,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2991,Z7165,Z2991,Z2991⟩⟩,⟨⟨Z696,Z5069,Z696,Z696⟩,⟨(R u29 Z1557 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3280 64),Z7386,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z999,(R Z5224 u96 96),Z999,Z999⟩,⟨Z1852,(R Z5833 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6772,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3585,(R Z7707 u104 104),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34608 ok34608)
