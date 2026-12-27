import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s36297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 9076770944255903072278) (lf 57349)) (node (lf 532497) (lf 1008913531800387648) (lf 532497) (lf 532497)) (node (lf 614467) (lf 7527055302971760164908) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1130531059885998102) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907717) (lf 3440987) (lf 15838576708) (lf 9731907717)) (node (lf 7315234829) (lf 1144052854756982908) (lf 7315234829) (lf 7315234829)) (node (lf 12249124504285601103884) (lf 131953073193006) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930605) (lf 16845946950) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10671480967) (lf 864770297789153296) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573461) (lf 7822338300747308433424) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881943) (lf 9298167925027583557696) (lf 122610110881943) (lf 122610110881943)) (node (lf 140753663525096) (lf 8781478916191355863048) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 963870385950048390) (lf 954849988058832926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 112160655638556) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1044920334828765192) (lf 8389369933) (lf 8389369933)) (node (lf 139104664527069) (lf 130851414065166) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3309863) (lf 140748495257636) (lf 1597579)) (node (lf 12148121765) (lf 1080973874818842696) (lf 12148121765) (lf 12148121765)) (node (lf 12027736542807803314182) (lf 8855301941074556616748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1099008067021611172) (lf 1130537657895387172) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 42333143965709) (lf 3260777) (lf 135253218738246) (lf 42333143965709)) (node (lf 7449468967) (lf 6346391609265000529936) (lf 7449468967) (lf 7449468967)) (node (lf 122059348295822) (lf 112162266251316) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127590573) (lf 16846274670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 79724123619464) (lf 1134986279256612880) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508503) (lf 139647641436176) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 7896161338824648720460) (lf 5973401685) (lf 5973401685)) (node (lf 13724936101521842143284) (lf 134149546344456) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5972860937) (lf 783720904101576748) (lf 5972860937) (lf 5972860937)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 891797947766325260) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 8707610881700160389140) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 140748629475366) (lf 10000375941)) (node (lf 15503581351) (lf 1144026463994478659) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 9371954890327439704108) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 3252619) (lf 130857722298476) (lf 95118293082253)) (node (lf 4362461201) (lf 7822194185559232315408) (lf 4362461201) (lf 4362461201)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194347) (lf 1130537662861443182) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704491029) (lf 900827138327379996) (lf 5704491029) (lf 5704491029)) (node (lf 105015642742935) (lf 8855211860285916020764) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866687688) (lf 9298239993616737894484) (lf 123159866687688) (lf 123159866687688)) (node (lf 13798732086116386390070) (lf 8707601870102859120652) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 85837127663780156267462668) (lf 1144021519279570988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 7084369466302363254814) (lf 8523358271) (lf 8523358271)) (node (lf 8657838169) (lf 16845488142) (lf 8657838169) (lf 8657838169)) (node (lf 141304359002305) (lf 135249863294996) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134560903) (lf 3440973) (lf 140749837434936) (lf 10134560903)) (node (lf 127555698213028) (lf 1135030259721961539) (lf 127555698213028) (lf 127555698213028)) (node (lf 1044953874296258696) (lf 7822284274044454305838) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132506789388489) (lf 108856349327387) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 98965710602256) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 7896125303430559924288) (lf 1761367) (lf 1761367)) (node (lf 1974385) (lf 6789077433839769534472) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248516) (lf 1135014318951071772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719541) (lf 7084369465202851627036) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 698136016694919176) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 9445795892225754628108) (lf 1040507) (lf 1040507))) (node (node (lf 253981) (lf 1080962877555081268) (lf 253981) (lf 253981)) (node (lf 9371810785588483047582) (lf 7896125284738862252062) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 10403086356) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 7969822184643240591382) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1130538756467507222) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 3375457) (lf 17180917828) (lf 900799099506311300)) (node (lf 103915460010125) (lf 6346382602065745772560) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960038027404) (lf 9372080992216517935150) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091627) (lf 1071965573368102982) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 9298077826646756917264) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 9372026958916594040896) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 972852292208853000) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 1008913529518686238) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 116558702215196) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1098963530357309448) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513899808129212) (lf 6124994653782087483412) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3244337) (lf 7969822193439333613606) (lf 1089541)) (node (lf 15369412773) (lf 1135017070347386952) (lf 15369412773) (lf 15369412773)) (node (lf 15503794375) (lf 109962706092076) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 137999849914406) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 9445831952908610863174) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 7084261372214724771856) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 9298113875234985246772) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368016167084) (lf 16846340214) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 734173611149213724) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 7084261378811794538524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 8855446073854818779212) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461525) (lf 8707836055084459556872) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 729145) (lf 878307491996762156) (lf 729145) (lf 729145)) (node (lf 12953559213) (lf 8855211861385427648542) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1062934733606715404) (lf 15101321431) (lf 15101321431)) (node (lf 70927023841393) (lf 8707691946493453205524) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1105927) (lf 3260741) (lf 972878680487919672) (lf 1105927)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 139649520484396) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 101165472186424) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093893) (lf 3187075) (lf 134156391448686) (lf 112710479093893)) (node (lf 7583834157) (lf 9297933711458680799248) (lf 7583834157) (lf 7583834157)) (node (lf 102762974708232082422267924) (lf 8265105215404137693238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 1130538762775740532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339626131) (lf 954848888547205148) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 7822203199355556839452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 139652339056726) (lf 778323) (lf 778323)) (node (lf 135805995245751) (lf 8707691942095406694412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873428) (lf 900827139535339566) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 1130531059349127182) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224686305) (lf 9003056024455457079316) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 9445777902016500924472) (lf 11208351879)) (node (lf 127555698196616) (lf 16107462768) (lf 127555698196616) (lf 127555698196616)) (node (lf 5167996939) (lf 105564793733166) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 118753161936923) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387275) (lf 702640711203520528) (lf 96216999387275) (lf 96216999387275)) (node (lf 1482805) (lf 100065222246416) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 9298077853035035983936) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584194665) (lf 8707538817509052563464) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838921751) (lf 774708756708950046) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897460) (lf 7379562406379015110684) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 747682759421771784) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 6124994650483552600078) (lf 2056427) (lf 2056427))) (node (node (lf 253969) (lf 878307492667850806) (lf 253969) (lf 253969)) (node (lf 8657575993) (lf 8855392005370522796062) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 1130534358286712852) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 10066886678) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 108862657576996) (lf 1335429)) (node (lf 1400995) (lf 1135014321366990912) (lf 1400995) (lf 1400995)) (node (lf 55531042086981) (lf 8855247897879028072492) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564517) (lf 90170355908644) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476770955) (lf 3514795) (lf 1153040260453302340) (lf 11476770955)) (node (lf 846771849111306380) (lf 7379400270195359711248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129757137707148) (lf 8265006135112823734324) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127639725) (lf 14496784472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 139279) (lf 1008895936393117712) (lf 139279) (lf 139279)) (node (lf 9002857885867424759972) (lf 9371900831738748370960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 112163608428616) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 108860778528776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 729111) (lf 10603749406) (lf 729111) (lf 729111)) (node (lf 2056347) (lf 123155772080156) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1153059502443986952) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747998) (lf 8559964871516177481748) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 972868784883269670) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 1008918479804039244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 112161729380396) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 16845684774) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3342703) (lf 134154915053656) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 86871082516496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 131953475846196) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 1071975468972752984) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013707411) (lf 878296495806578716) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 7895918118056491204636) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 9298239989218691383372) (lf 123709622509781) (lf 123709622509781)) (node (lf 1135041812513980596) (lf 78074720927756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 1008900885470511148) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 7527055295275178770462) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 698140415144149006) (lf 1827031) (lf 1827031)) (node (lf 70927023743041) (lf 972858889278619668) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 9076689898154307928120) (lf 4764803079)) (node (lf 12416508041) (lf 1135024766928781398) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906183) (lf 9371756733043346669614) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551800420) (lf 16845832248) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 140753998184566) (lf 7526974222789667537028)) (node (lf 1369155863667130412) (lf 7822203192758487072784) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 134705007239381) (lf 123157516910646) (lf 134705007239381) (lf 134705007239381)) (node (lf 17114718443) (lf 5534689829625983565832) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525670533) (lf 1008913529384468508) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 9371729701549977747484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 138553498501216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 118756651761676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 2080563215) (lf 11677491246) (lf 2080563215) (lf 2080563215)) (node (lf 12953575583) (lf 7896071241543333707806) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668568) (lf 1130538755930636302) (lf 140752589668568) (lf 140752589668568)) (node (lf 1157564759124345056) (lf 9076897043945958047764) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 9076870042139403075640) (lf 13356032135)) (node (lf 11611234443) (lf 1135039060579942512) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 8855392014166615818286) (lf 1663115) (lf 1663115)) (node (lf 15906726059) (lf 138004279394372) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 774708755769425936) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299813) (lf 7822284257551779889168) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151126) (lf 116561118134336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 90169080578056) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145171) (lf 878297595452440606) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 8265006121918684200988) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 74771354312712) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 91268994875406) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509813777) (lf 12215148598) (lf 6509813777) (lf 6509813777)) (node (lf 106115624304824) (lf 8855446048566051340318) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 1130494776001740822) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 127553416003606) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 129753378816036) (lf 1335431)) (node (lf 10773348927599370608674) (lf 1144021520621748288) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 16845668388) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 127556637229126) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 8855139796094808195088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 9371810779537410097204) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091597) (lf 16846225512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 139273) (lf 10939924496) (lf 139273) (lf 139273)) (node (lf 9002857885867424645268) (lf 9298167898639304491024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 123158724870216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798452) (lf 118756383326216) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 172041) (lf 1135014319085289502) (lf 172041) (lf 172041)) (node (lf 8389140541) (lf 9372026939125384740892) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1130493675819008012) (lf 16980353181) (lf 16980353181)) (node (lf 141304358953199) (lf 8707601874500905631764) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 127554489745446) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 13691805772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 117659287601196) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 3178869) (lf 130857453863016) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 6641602564839673528336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324271) (lf 1130537662458789992) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161436819) (lf 819740898585133084) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 9297870667660967264284) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638600) (lf 9372081008709192351820) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1135041811574325428) (lf 6789140486433576091660) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269907) (lf 11544059948) (lf 1269907) (lf 1269907)) (node (lf 16980091037) (lf 9371729702649489375262) (lf 16980091037) (lf 16980091037)) (node (lf 1826975) (lf 1130504671069667342) (lf 1826975) (lf 1826975)) (node (lf 70926889394241) (lf 127553281785876) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617434119) (lf 3408201) (lf 129754720993336) (lf 2617434119)) (node (lf 15637880997) (lf 15033720928) (lf 15637880997) (lf 15637880997)) (node (lf 127557845983430) (lf 8264961095818015064110) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621357445551784008) (lf 1130534360702631992) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7527046286980976582788) (lf 3539325) (lf 9445831973799331790956) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 9371729694952907980816) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217428) (lf 138550679928886) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140203773452463) (lf 8707529810309797806088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848892909928580) (lf 10469531676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 7822230220953321111580) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 139654083887216) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 134149814779916) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 999886538786652302) (lf 900827139937992756) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325175) (lf 9298023791147809767454) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 1130504671472320532) (lf 942181) (lf 942181)) (node (lf 1157563658807279808) (lf 91269531746326) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 9740205138888510980100) (lf 3539287) (lf 1044943972181000260) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 16913031292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249052438445024641036) (lf 117659421818926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 138005084799044) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 878297594512916496) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 9298023783451228373008) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 117660629778496) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153054011731837160) (lf 91268592222216) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782145159) (lf 878307491057238046) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 109961632350236) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130512367248523272) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 108861181181966) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 794653) (lf 918841539252813888) (lf 794653) (lf 794653)) (node (lf 140750441922744) (lf 9298239963929923944478) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 1130512368188047382) (lf 1990851) (lf 1990851)) (node (lf 3391763) (lf 135249997512726) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 9003083047152732979222) (lf 90117)) (node (lf 794641) (lf 1080969474624847936) (lf 794641) (lf 794641)) (node (lf 680003) (lf 7822203208151649861676) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1071941933532561430) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3473755) (lf 15972810820) (lf 110510650499205)) (node (lf 59926403915789) (lf 1144052852273938499) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 9372026949020989390894) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 1130522267014070342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447589) (lf 8265060158517142978576) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415303) (lf 9371954901322555981888) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 9445561702846107680776) (lf 1990771) (lf 1990771))) (node (node (lf 963870386419851398) (lf 963857187447791646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564827) (lf 9298077833243826683932) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1130531058946473992) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131228) (lf 134149948997646) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3326247) (lf 8707836070477622345764) (lf 1335443)) (node (lf 11611185285) (lf 13422362691) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821732469624815622) (lf 105564659515436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1107975678689460260) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3309929) (lf 140750776959046) (lf 42334217707533)) (node (lf 7449468943) (lf 6420178585559972954128) (lf 7449468943) (lf 7449468943)) (node (lf 130855441318030) (lf 9298077846437966217268) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307497500845) (lf 16375832692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9731948684) (lf 1135014318145765392) (lf 9731948684) (lf 9731948684)) (node (lf 65424633159703) (lf 9372080975723843518480) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 8855392030659290234956) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 135249057988616) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155861) (lf 810742501865848876) (lf 5973155861) (lf 5973155861)) (node (lf 8389107757) (lf 7084324430306089467934) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 10403020812) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 9002758786880050085908) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 9076897053841562697766) (lf 11074117765)) (node (lf 15503646887) (lf 1144026468625399884) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 131952938975276) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479126669) (lf 3277175) (lf 134156257230956) (lf 112710479126669)) (node (lf 7583834159) (lf 8264916043329066860560) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632900) (lf 109963377180726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 1108016360619688046) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704687637) (lf 918820090991370268) (lf 5704687637) (lf 5704687637)) (node (lf 135802505322663) (lf 94568469331996) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866671304) (lf 123159664394326) (lf 123159866671304) (lf 123159866671304)) (node (lf 13798700558169410289718) (lf 9002749775282748817420) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 103914386137229) (lf 878301994572759086) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 7527091324072197799966) (lf 4228309039) (lf 4228309039)) (node (lf 12987084341976450695256) (lf 972862741193359374) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304358904033) (lf 140747421515796) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 9002983986652628320312) (lf 11208302727)) (node (lf 127554490237064) (lf 1135030264486920288) (lf 127554490237064) (lf 127554490237064)) (node (lf 127557845983368) (lf 7896071250339426730030) (lf 127557845983368) (lf 127557845983368)) (node (lf 16175145189) (lf 138001997414468) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879765196810) (lf 3506559) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308953267) (lf 9297969740255699828752) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 8265060184905422045248) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584211053) (lf 7305586267904576503816) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 7822239228152575868956) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 698139315229851656) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 5534689832924518449166) (lf 2072827) (lf 2072827))) (node (node (lf 2080612369) (lf 12080930868) (lf 2080612369) (lf 2080612369)) (node (lf 1581121) (lf 8855355976573503766558) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 16845537300) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 8781478923887937257494) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 101166076067876) (lf 1106053)) (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 747687708499165220) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3408225) (lf 1044953867785797700) (lf 1138699)) (node (lf 130304812884133) (lf 6420169578360718196752) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756131049612) (lf 100067638165556) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057873101) (lf 1130534361642156102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9346855575561) (lf 954842291477438480) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 9371864802941729341456) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 138551351017536) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 1044909887320522760) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 1080950779504255006) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 9298113862040845713436) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 1130537656016338952) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 6789077440436839301140) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3309873) (lf 9002839861568947552294) (lf 872488965)) (node (lf 15369281669) (lf 1144024269602144328) (lf 15369281669) (lf 15369281669)) (node (lf 13490512007) (lf 7822338316140471222316) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098442) (lf 3162479) (lf 127557845188696) (lf 81000834017453136398098442)) (node (lf 131404458746023) (lf 7526983229984559317008) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 117659824472116) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 17181139072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 711654507528044572) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 7379409283991684235292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 123158993305676) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461493) (lf 9002983960264349253640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5973155849) (lf 900827139401121836) (lf 5973155849) (lf 5973155849)) (node (lf 12953559197) (lf 94568603549726) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1130533258238197772) (lf 1843423) (lf 1843423)) (node (lf 70927023841377) (lf 8781478922788425629716) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1153022668267094072) (lf 1006706695)) (node (lf 12416508069) (lf 1135023662652096579) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 9372080991117006307372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 138001057873976) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3219847) (lf 135255903092846) (lf 112711552835717)) (node (lf 7583670289) (lf 9371720687753653223440) (lf 7583670289) (lf 7583670289)) (node (lf 102762974726248130400518164) (lf 8855401025763917086774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114734831) (lf 1153056754939986038) (lf 17114734831) (lf 17114734831))) (node (node (lf 117108525670547) (lf 963856087936163868) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 8264925057125391384604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 131956428636256) (lf 778315) (lf 778315)) (node (lf 140204310323415) (lf 9395798028) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 990895282651873420) (lf 1008901984982138926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341855) (lf 7379562407478526738462) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 1071941932995690510) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304224686273) (lf 9003074038853966594068) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 9003074058645175894072) (lf 13355835527)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 9371810776238875213870) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 118757658394692) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 9371765723749927010320) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 9371864829330008408128) (lf 52232641372183) (lf 52232641372183)) (node (lf 8657969261) (lf 8781325793804024987656) (lf 8657969261) (lf 8657969261))) (node (node (lf 30238650327059) (lf 774706001822973982) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 7527136358968959959068) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 1130494775062216712) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 82472901722126) (lf 2072701) (lf 2072701))) (node (node (lf 532511) (lf 900827140072210486) (lf 532511) (lf 532511)) (node (lf 1056833) (lf 116558836432926) (lf 1056833) (lf 1056833)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 972859988790247446) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 8707755005684329529380) (lf 1597573)) (node (lf 1466531) (lf 1144019866924613667) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 98967589650476) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 891802896575283236) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624254603) (lf 3162467) (lf 1108013059601662020) (lf 13624254603)) (node (lf 1062952877763674276) (lf 7526974222785304559632) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 8855301945472603127860) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091621) (lf 16846094424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140957193) (lf 1008885487811190800) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 117657408552976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 9298077857433082495048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 7969885227341442498568) (lf 2007157) (lf 2007157))) (node (node (lf 3825393673) (lf 13087522846) (lf 3825393673) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 9298167905236374257692) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 698136016963354636) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 8707538824106122330132) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 1107976775717650470) (lf 4630618117)) (node (lf 1368103) (lf 1080976071694614604) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 9371864818334892130348) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 972868789379727398) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 3375473) (lf 135254426697816) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 9297870661063897497616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 9298239976024551850036) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 1130534362850115672) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 8264852999531353325596) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441764553) (lf 9372026965513663807564) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041812513849524) (lf 8707529812508821061644) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 221203) (lf 1008913530458210348) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 8264925058224903012382) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1130485979371716622) (lf 17114587351) (lf 17114587351)) (node (lf 70927023611969) (lf 1098959680724041748) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 9445624779629170049080) (lf 1543626759)) (node (lf 15637880999) (lf 1080987066810892384) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125705) (lf 7084369475098456277038) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040712) (lf 1130522266074546232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046280383705464964) (lf 3441021) (lf 9445831962804215513176) (lf 7527046280383705464964)) (node (lf 1369155862459154448) (lf 8855220860888101011472) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 121510599237781) (lf 9371954895824997842998) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773485231) (lf 6789068426640514777096) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136348821) (lf 1080953531236483100) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 6715425576528734748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 139653010145376) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 127552744914956) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 86441664369572064459407374) (lf 1135014320159031342) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 8265006123018195828766) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652184) (lf 698140415546802196) (lf 140752589652184) (lf 140752589652184)) (node (lf 1157564759124345024) (lf 9445831925420820168724) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 1122313) (lf 3408215) (lf 9445831945212029468728) (lf 1122313)) (node (lf 15772000427) (lf 1144046255204073539) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 116559910174766) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 138004547862596) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938927759) (lf 774698305241579536) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987297813) (lf 8265006115321614434320) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 9371900858127027437632) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419363565) (lf 9002749773083725561864) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985488007) (lf 810737553727979550) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 8855301932278463594524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 85221278515208) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 101164599672846) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6510092319) (lf 12214362166) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231151800) (lf 123155906297886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130504671606538262) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 129752439291926) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 130852890460196) (lf 1597575)) (node (lf 10773348923200854310916) (lf 918844288233209928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 7527136367765052981292) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3178857) (lf 129755660517446) (lf 1155085)) (node (lf 1062952877763625100) (lf 85771570872336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040648847) (lf 109963242962996) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 15838961772) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 79724190736521) (lf 9664225296) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 131951059927056) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 131954818023496) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781667380) (lf 127552476479496) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 466965) (lf 1144003926154002462) (lf 466965) (lf 466965)) (node (lf 4094074925) (lf 138548935098396) (lf 4094074925) (lf 4094074925)) (node (lf 9298167940976408625308) (lf 747682759690207244) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358887647) (lf 9002749779680795328532) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 129753513033766) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 1135019267223158860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 8855446056262632734764) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 3195253) (lf 134155988795496) (lf 86321394720901)) (node (lf 4362461229) (lf 6715389541134645952528) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541573222) (lf 1130538761970434152) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 6420241642551826022428) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905638600) (lf 117661971955796) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 11543273516) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 7084360459103108497438) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 137998239301646) (lf 17114587295) (lf 17114587295)) (node (lf 70926084087873) (lf 129752305074196) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 4764917767) (lf 3457353) (lf 130854232637496) (lf 4764917767)) (node (lf 15637717129) (lf 15033172035) (lf 15637717129) (lf 15637717129)) (node (lf 118760746303624) (lf 8855256906177794457646) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789404873) (lf 1130537659237564472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3359103) (lf 9076897093423981297774) (lf 1171471)) (node (lf 12282405043) (lf 7084360451406527102992) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109332) (lf 139650191573046) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087519248530) (lf 13087506460) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543159) (lf 8264952078723155656732) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 9372081028500401651824) (lf 1810587) (lf 1810587)) (node (lf 1144050110474928310) (lf 135249326424076) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 999903581552459926) (lf 918833290969448500) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 9371810767442782191646) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 85222083821588) (lf 827427) (lf 827427)) (node (lf 3162371) (lf 8781397859094644441110) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907719) (lf 3277145) (lf 1062958370958917700) (lf 9731907719)) (node (lf 1417261) (lf 17046986878) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 8855446057362144362542) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722712141) (lf 138005219033156) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10671480971) (lf 810727102260609040) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 9371810759746200797200) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 9371909865326282195008) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 101164197019656) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 819742003734659206) (lf 900827138461597726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548443) (lf 7822338307344378200092) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 10402988040) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719037) (lf 118756785979406) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362313745) (lf 954868679756505152) (lf 4362313745) (lf 4362313745)) (node (lf 140750441906360) (lf 138549069316126) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 10403102742) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 140747555733526) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 9076897045045469675542) (lf 90119)) (node (lf 794689) (lf 1080969471201927232) (lf 794689) (lf 794689)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130534358420930582) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3490139) (lf 16375513156) (lf 13490004101)) (node (lf 130303739125925) (lf 1144052856904466556) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629901) (lf 138550143057966) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 1044943975603830854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 900827137522073616) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447573) (lf 8855355968876922372112) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441649815) (lf 131954281152576) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 891787497708224520) (lf 7986913395) (lf 7986913395))) (node (node (lf 188437) (lf 1008895937332641822) (lf 188437) (lf 188437)) (node (lf 2056383) (lf 8265096193911231774748) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1071941932593037320) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131196) (lf 135249460641806) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3178801) (lf 9445831934216913190948) (lf 1597587)) (node (lf 15369347237) (lf 13423370312) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504384708614) (lf 9371810775139363586092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1130504672680280102) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 3342697) (lf 8560262136579375169606) (lf 42333143932933)) (node (lf 61026049777679) (lf 6641539514444890226704) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 8265096207105371308084) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127393965) (lf 16846323828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731948680) (lf 1143993478645571600) (lf 9731948680) (lf 9731948680)) (node (lf 93694038668630720082395158) (lf 6420178592157042720796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 116561923440716) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 140746616209416) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 466953) (lf 864785697394393132) (lf 466953) (lf 466953)) (node (lf 8389107741) (lf 7527046288075924013086) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 16845471756) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 101165002326036) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 9445831935316424818726) (lf 11074183301)) (node (lf 100617059360903) (lf 963886881576763476) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 9372026947921477763116) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1153012774474874918) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552868493) (lf 3342711) (lf 135255768875116) (lf 112711552868493)) (node (lf 7583686673) (lf 8855211853688846254096) (lf 7583686673) (lf 7583686673)) (node (lf 102762089264516544363790356) (lf 7896125297933001785398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735783) (lf 1130538762373087342) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 9371720694350722990108) (lf 135802505322647) (lf 135802505322647)) (node (lf 761939) (lf 131955757547606) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 91268860657676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 846763051944411276) (lf 864786796906020910) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 8264961087021922041886) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490649) (lf 1130522263255973902) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904001) (lf 8707836061681529323540) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355786375) (lf 3490125) (lf 9076770962947600744504) (lf 13355786375)) (node (lf 1044936279761125512) (lf 1144037461594194016) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1269828) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448981879765196806) (lf 3539327) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16308920467) (lf 9371756716550672252944) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 8855355995265201438784) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211049) (lf 82472499068936) (lf 7584211049) (lf 7584211049))) (node (node (lf 3691241495) (lf 1144000075715338268) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 100066027552796) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 698140414741495816) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 81373390077966) (lf 2089211) (lf 2089211))) (node (node (lf 4362330141) (lf 1135006073083625524) (lf 4362330141) (lf 4362330141)) (node (lf 532537) (lf 112160789856286) (lf 532537) (lf 532537)) (node (lf 1990885) (lf 1044920335634071572) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 9076626829067826954262) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 8707691955289546227748) (lf 1138821)) (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 55530505183301) (lf 7527082324569524437036) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693605) (lf 1130494776941264932) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3440993) (lf 1062968266563715140) (lf 1006739467)) (node (lf 130303739076749) (lf 6641530507245635469328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 7527136372163099492404) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 1130538759688732742) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973581) (lf 954870333050617872) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 8855391997673941401616) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 139650862661696) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1062924286098440200) (lf 16577880275) (lf 16577880275))) (node (node (lf 188425) (lf 1080971123556745246) (lf 188425) (lf 188425)) (node (lf 1400987) (lf 117658213859356) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1107970729612066824) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 82473304375316) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 9076626837863919976486) (lf 2483101701)) (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 8265060173910305767468) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 129756868477016) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 7822131135164449013776) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 123157382692916) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 17181925504) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 82814444134824463330082835) (lf 878288799225069596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 7526983236581629083676) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 9298167931624653324364) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 9003056017858387312648) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028832359645192) (lf 918828892922937388) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 16980123837) (lf 9297933719155262193694) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1071941932861472780) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841345) (lf 9445561709443177447444) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 108863999754296) (lf 1543577607)) (node (lf 11208532105) (lf 14362001475) (lf 11208532105) (lf 11208532105)) (node (lf 57730333745161) (lf 8264952088618760306734) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1130512370469748792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552966797) (lf 3375485) (lf 140753461313646) (lf 112711552966797)) (node (lf 7583834129) (lf 7084333429808762830864) (lf 7583834129) (lf 7583834129)) (node (lf 134704738771155) (lf 117659958689846) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 76974940848136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 1008895937198424092) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 9298240000213807661152) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 108861046964236) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8117414155484147122316) (lf 1080959579020197934) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 7527136360068471586846) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 1130534357884059662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304224555201) (lf 9445795896623801139220) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 9445795916415010439224) (lf 11208417415)) (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 109962840309806) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 118755510911044) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 711647910458277904) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 7379562399781945344016) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 8265096213702441074752) (lf 65426780905495) (lf 65426780905495)) (node (lf 8657969257) (lf 9076473698983914684424) (lf 8657969257) (lf 8657969257))) (node (node (lf 100615985488019) (lf 878296495940796446) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 7822284264148849655836) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 828747552714588168) (lf 1663131) (lf 1663131)) (node (lf 70926889558125) (lf 8781325797102559870990) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 794655) (lf 918834384642531382) (lf 794655) (lf 794655)) (node (lf 141300197744825) (lf 8265105202209998159902) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 1130538756333289492) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 108861718052886) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 118758262374436) (lf 1138823)) (node (lf 1351717) (lf 1144019869408149568) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9297969755648862617644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1130512369127571492) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 3228003) (lf 1108016358136594500) (lf 11476787339)) (node (lf 1062944631225090188) (lf 7822122127965194256400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 105565196386356) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 15570108443) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957193) (lf 1080953530431176720) (lf 1140957193) (lf 1140957193)) (node (lf 9002839869819446395028) (lf 8855446040869469945872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 116561655005256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415253) (lf 8560181037701221892104) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5972877321) (lf 1134996726899245086) (lf 5972877321) (lf 5972877321)) (node (lf 4362575925) (lf 131951865233436) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 698140415009931276) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 9445408587055846572052) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 108862791794726) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1080976073842098252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777927) (lf 8855392013067104190508) (lf 15503777927) (lf 15503777927)) (node (lf 7986798631) (lf 1130522264866586662) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 3408241) (lf 140751984918616) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 9371657637358869921808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 138550545711156) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 1130533264412213352) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 8855148809891132719132) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509769) (lf 138552156323916) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 9445399575458545303564) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286299) (lf 1080958479508570156) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 8855220868584682405918) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 738675560569667598) (lf 14967038111) (lf 14967038111)) (node (lf 70926889525345) (lf 108861583835156) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 118759604551736) (lf 2617368583)) (node (lf 15637733513) (lf 1080987063388209219) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147913) (lf 7379517380278345973806) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 1130531062167699512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 9445840970003470270552) (lf 7527046286980976582794)) (node (lf 1369155863667130384) (lf 95667175669776) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 134704738771093) (lf 131953610063926) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040943791) (lf 81372987424776) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 1080971123422527516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 9372081019704308629600) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 129751768203276) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 105014031999119) (lf 1144021519413788718) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 8855301933377975222302) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1130493676355878932) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 90170020102166) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 4899020807) (lf 3424599) (lf 13288128580) (lf 4899020807)) (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 9298113871936450363438) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 130852286480452) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 878296495001272336) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 8855301925681393827856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8265105220901695832128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419363561) (lf 9445471630853560107016) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118208171532423) (lf 864780749256523806) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 105563585773596) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 137997836648456) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 9076626824669780443150) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 237585) (lf 13087719478) (lf 237585) (lf 237585)) (node (lf 1153027620231151800) (lf 9298167906335885885470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 137998776172566) (lf 1925315) (lf 1925315)) (node (lf 3244303) (lf 130851950936086) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 134151425392676) (lf 1204363)) (node (lf 10773348927598900822020) (lf 954873085252239432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 7896071249239915102252) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676901) (lf 1130533259848810532) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3211625) (lf 130855172161606) (lf 42333143932939)) (node (lf 1433647) (lf 9297861653864642740240) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 7822338320538517733428) (lf 16040845455) (lf 16040845455)) (node (lf 132507057627309) (lf 16846258284) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724123619464) (lf 13087408144) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 9298239956233342550032) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 138551887888456) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 129751499767816) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 729109) (lf 1144001175226966046) (lf 729109) (lf 729109)) (node (lf 4094074909) (lf 139648446742556) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 85221546950668) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887615) (lf 9445471637450629873684) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 130853024677926) (lf 10000343173)) (node (lf 12282355879) (lf 1135019264605519939) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 123156845821996) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3277173) (lf 135255500439656) (lf 95117487743109)) (node (lf 3154485265) (lf 7084324422609508073488) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610181) (lf 105565330604086) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 1130537662727225452) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 864776894858919964) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 6641602571436743295004) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 123159530176596) (lf 123159866687700) (lf 123159866687700)) (node (lf 69826975031351) (lf 90169349013516) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 1135001672419401772) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 7527082316872943042590) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 891797947900542990) (lf 1843297) (lf 1843297)) (node (lf 141304359002353) (lf 130851816718356) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 134152767569976) (lf 4765048839)) (node (lf 15637880969) (lf 15033983072) (lf 15637880969) (lf 15637880969)) (node (lf 127556839325832) (lf 100067235512366) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175145191) (lf 1107986671322202139) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603766799) (lf 3383707) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 7527082309176361648144) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 109964048269376) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114718383) (lf 9445399573259522048008) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087049461892) (lf 1134996726765027356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 98966515908636) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 139654889193596) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 140746884644876) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 999903581552459918) (lf 954862087988478004) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325167) (lf 109961766567966) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 137998641954836) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 7305739397988488773654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3359067) (lf 14496235588) (lf 110510650499207)) (node (lf 3020201997) (lf 17046683715) (lf 3020201997) (lf 3020201997)) (node (lf 12249124504285601153036) (lf 123156980039726) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 59930564993069) (lf 140754333728836) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 11745222795) (lf 878300893047848976) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 109960827043856) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881991) (lf 8855446067257749012544) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753663541484) (lf 7969822176946659196936) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 963857191810515078) (lf 918821190502998046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 8265060165114212745244) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 16845438984) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 127552879132686) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509797393) (lf 1008911880586788928) (lf 6509797393) (lf 6509797393)) (node (lf 565315) (lf 139648580960286) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 16845553686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8707836062781040951318) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548871) (lf 3522845) (lf 9445831926520331796502) (lf 548871)) (node (lf 6510092305) (lf 12886237248) (lf 6510092305) (lf 6510092305)) (node (lf 1663171) (lf 8855220876281263800364) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1130537656955863062) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490069641) (lf 3318163) (lf 16509747268) (lf 13490069641)) (node (lf 130303739125901) (lf 5829873768000938803216) (lf 130303739125901) (lf 130303739125901)) (node (lf 129757137707210) (lf 139649654702126) (lf 129757137707210) (lf 129757137707210)) (node (lf 110016382146554406048989228) (lf 1130531063107223622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6420178585566483398790) (lf 918813493921603600) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 112159850332176) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 9298239982621621616704) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 9127362568) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675913) (lf 1008893184392585246) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 8855392004271011168284) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130534357481406472) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345000124) (lf 140747018862606) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 101166210285606) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1135017065582231619) (lf 12148056197) (lf 12148056197)) (node (lf 14430052551) (lf 8265042159511796252716) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 91269867536422) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3244397) (lf 8707836089169320017990) (lf 42334217805837)) (node (lf 131403384971407) (lf 6715326490739862650896) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 116560312827956) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368016167116) (lf 16510050422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731932296) (lf 1144021517400522768) (lf 9731932296) (lf 9731932296)) (node (lf 93696104730989123407855638) (lf 6641539521041959993372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 117661435084876) (lf 53332287332425) (lf 53332287332425)) (node (lf 134706483601589) (lf 8560262102494514708488) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 729097) (lf 864785690951942188) (lf 729097) (lf 729097)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 1044920335097200652) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 7969822183543728963604) (lf 2105473) (lf 2105473)))) (node (node (node (lf 738671712145571973) (lf 3195205) (lf 12348588088) (lf 738671712145571973)) (node (lf 127005875364007) (lf 14228414548) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 138550008840236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1153059504457252902) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049477) (lf 3449251) (lf 140753327095916) (lf 95118293049477)) (node (lf 4362444817) (lf 94567664025616) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632852) (lf 112162400469046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194343) (lf 1153052356893474926) (lf 16175194343) (lf 16175194343))) (node (node (lf 83418980840616371454885892) (lf 954852741669879836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 7084333436405832597532) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 138552827412566) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 101164465455116) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990878240020267148) (lf 878307492130979886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 8855256897381701435422) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474265) (lf 1044920335231418382) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358772929) (lf 9002983966861419020308) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 9445705844422462865464) (lf 10134610055)) (node (lf 127555698213000) (lf 1144037459110920259) (lf 127555698213000) (lf 127555698213000)) (node (lf 7181279307) (lf 8855301942174068244526) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 2056260) (lf 16175145161) (lf 16175145161))) (node (node (lf 87420906365067) (lf 734172510832263184) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929043885775664726162) (lf 7527091316375616405520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 112163071557696) (lf 65426915254295) (lf 65426915254295)) (node (lf 8657969263) (lf 7969669054559328321544) (lf 8657969263) (lf 8657969263))) (node (node (lf 5838725143) (lf 1144021518205829148) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 9297978754052024352796) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 738675560167014408) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 9002677718788222386190) (lf 2056435) (lf 2056435))) (node (node (lf 6509813789) (lf 864791188510081078) (lf 6509813789) (lf 6509813789)) (node (lf 8657575993) (lf 9298077834343338311710) (lf 8657575993) (lf 8657575993)) (node (lf 1876163) (lf 1130531059751780372) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 9445561710542689075222) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 11006410788) (lf 1204357)) (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 7822230229749414133804) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 1130504672546062372) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3490145) (lf 1071975465952673860) (lf 9597722763)) (node (lf 130304812884109) (lf 7084252365015470014480) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464460) (lf 7822284277342989189172) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 1153059506604736582) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140973577) (lf 963877532305375248) (lf 1140973577) (lf 1140973577)) (node (lf 6936804533563976614036) (lf 116557896908816) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 9372081002112122585152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 1098953083654275080) (lf 16577880243) (lf 16577880243))) (node (node (lf 466967) (lf 10940039198) (lf 466967) (lf 466967)) (node (lf 2056363) (lf 8855446047466539712540) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130538755527983112) (lf 14832804045) (lf 14832804045)) (node (lf 70927023792239) (lf 7969669061156398088212) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 11140628518) (lf 4630585349)) (node (lf 125906229502117) (lf 1008918473160097859) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 8855355984270085161004) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 11141341222) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 3309935) (lf 130856380121176) (lf 86321394720907)) (node (lf 855780147877691534) (lf 8855148803294062952464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 9298167918430513791028) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 1130531064315183192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 774708756574732316) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 7822131141761518780444) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565960) (lf 131955086458956) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135041812513980628) (lf 9445795890026731372552) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 237595) (lf 918841537910636588) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 7084333437505344225310) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1130537656284774412) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743073) (lf 9932668948) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 7969885253729721565240) (lf 2617319431)) (node (lf 15637733541) (lf 14362894422) (lf 15637733541) (lf 15637733541)) (node (lf 12101460469257547055112) (lf 98967723868206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908841) (lf 12349300792) (lf 1908841) (lf 1908841))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 140753863966836) (lf 6346382602072256233604)) (node (lf 1369129474180087824) (lf 7527055287578597376016) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 119311307530389) (lf 9371909859828724056118) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 78074452492296) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626117) (lf 1008892084880957468) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 95667980976156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 9372026976508780085344) (lf 679963) (lf 679963)) (node (lf 140204310192311) (lf 8707754992490189996044) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 7822284265248361283614) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 1130537656418992142) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303419248833) (lf 9003083046053221351444) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355901063) (lf 3490133) (lf 9003083065844430651448) (lf 13355901063)) (node (lf 11745468587) (lf 1135039058432458864) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 8265096203806836424750) (lf 1925323) (lf 1925323)) (node (lf 15906726091) (lf 138003205521476) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 878288798419763216) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 7527136352371890192400) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 8855392024062220468288) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13577380161132323242088) (lf 9445408580458776805384) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 118208171532435) (lf 783715955963707422) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 7896071240443822080028) (lf 1007677) (lf 1007677)) (node (lf 9224371956932425629850) (lf 1130504670667014152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419804) (lf 90169483231246) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362330129) (lf 1008906378532118582) (lf 4362330129) (lf 4362330129)) (node (lf 141300197728441) (lf 117658348077086) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 747682760361295894) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 118757322850326) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 127554355527716) (lf 1204359)) (node (lf 10773132750418740527108) (lf 1144019866924638272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115941660810297348) (lf 100067101294636) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 11007123492) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3309923) (lf 118760544075846) (lf 13624270987)) (node (lf 1062952877763674252) (lf 8264843985735028801552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 9298023803242437673012) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 15570526312) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 139277) (lf 1080971122617221136) (lf 139277) (lf 139277)) (node (lf 9002857884217955877012) (lf 123154966773776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 117661166649416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 8707754990291166740488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5973155863) (lf 1134993975838007326) (lf 5973155863) (lf 5973155863)) (node (lf 4362575917) (lf 9298239962830412316700) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 738675560435449868) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 90169885884436) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 118758396592166) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 13690830915) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 9298113870836938735660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 3482023) (lf 129757942218856) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 6420241635954756255760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 139650057355316) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574767) (lf 1130534363923857512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 86871887822876) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 139651667968076) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298262528114529304756) (lf 82472767504396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302683) (lf 1080971124496269356) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 95668115193886) (lf 16980091053) (lf 16980091053)) (node (lf 2089183) (lf 747682759824424974) (lf 2089183) (lf 2089183)) (node (lf 70926889525313) (lf 118757188632596) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 127555697705016) (lf 4764852231)) (node (lf 12416491657) (lf 1080987068958376032) (lf 12416491657) (lf 12416491657)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621357445551800392) (lf 1071957876786708536) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 9445831971600308535400) (lf 7527046286980775231620)) (node (lf 1369155863667114000) (lf 9297942718657935556624) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 1098999269854716114) (lf 9372026953419035902006) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 17114718439) (lf 7969660047360073564168) (lf 17114718439) (lf 17114718439))) (node (node (lf 810733704834072708) (lf 10940022812) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 7527082315773431414812) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 138554572243056) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 130851279847436) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 855771350710796430) (lf 864790088998453300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292319) (lf 105563719991326) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 1130494775867523092) (lf 876645) (lf 876645)) (node (lf 1157564758318907584) (lf 7305658333195195957270) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4899086345) (lf 3490135) (lf 972886377069330500) (lf 4899086345)) (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 12249124504285601153092) (lf 9371900848231422787630) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 138004682096708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593222676) (lf 105562780467216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038389123694614) (lf 8855401031261475225664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419347177) (lf 7305658325498614562824) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782210711) (lf 864777994370547742) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 9371810766343270563868) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 891797947497889800) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 9530015758) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 532509) (lf 918839882200670272) (lf 532509) (lf 532509)) (node (lf 140750441922748) (lf 131951999451166) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 891797948437413910) (lf 1925283) (lf 1925283)) (node (lf 3293455) (lf 134150485868566) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335435) (lf 3260711) (lf 135250937036836) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504451858498) (lf 8265006130714777223212) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1071946881670430756) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3228009) (lf 134153707094086) (lf 24740957921293)) (node (lf 3154436111) (lf 9371648630159615164432) (lf 3154436111) (lf 3154436111)) (node (lf 130856783528134) (lf 8855355988668131672116) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590605) (lf 15973179502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79724123619464) (lf 1134986279256350736) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 138548129792016) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 139651399532616) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434676543674628493180980) (lf 130851011411976) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3825377289) (lf 1144021518340046878) (lf 3825377289) (lf 3825377289)) (node (lf 8389107765) (lf 6420241643651337650206) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 137998105083916) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106334) (lf 91269397528596) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 134151559610406) (lf 11074084997)) (node (lf 11745419399) (lf 1135019269370642508) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 9298167914032467279916) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 3162487) (lf 140753058660456) (lf 112709673787525)) (node (lf 7583686701) (lf 7527046280379342618640) (lf 7583686701) (lf 7583686701)) (node (lf 48933972254741) (lf 9371810780636921724982) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735787) (lf 1153059509154873452) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3557007381) (lf 878307490923020316) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418983) (lf 7527046286976412385308) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374647496) (lf 131955623329876) (lf 119311374647496) (lf 119311374647496)) (node (lf 65427854778423) (lf 7969732107153134878732) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1946329101) (lf 1135014320024813612) (lf 1946329101) (lf 1946329101)) (node (lf 4362592303) (lf 98966650126366) (lf 4362592303) (lf 4362592303)) (node (lf 8657838173) (lf 10403037198) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002337) (lf 134150351650836) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 135252279214136) (lf 9597689991)) (node (lf 101166211170440) (lf 1135030262339436640) (lf 101166211170440) (lf 101166211170440)) (node (lf 1044953874296258696) (lf 9371765740242601426990) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257865) (lf 1130538758749208632) (lf 15638257865) (lf 15638257865))) (node (node (lf 81604190059559036492267526) (lf 3408255) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308936883) (lf 7822230214356251344912) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854716052) (lf 7822338327135587500096) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 9372026984762366017710) (lf 6124994647185017716744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957683957892) (lf 1134992876326379548) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405158271937331252) (lf 9297969746852769595420) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1827019) (lf 698134917183275016) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 8707836057283482812428) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 1008905283517022260) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 7822338308443889827870) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 1130512368053829652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 101165136543766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13490004103) (lf 3391835) (lf 15570108484) (lf 13490004103)) (node (lf 7315234853) (lf 17047249022) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 9298167915131978907694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930637) (lf 13288824902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96217938911367) (lf 864780748316999696) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 9298059812248247402512) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653084887) (lf 123158187999296) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753663541480) (lf 8707691939896383438856) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 963870386419851410) (lf 918841536971112478) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 8855355975473992138780) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1130522262853320712) (lf 6241820701) (lf 6241820701)) (node (lf 141304224653501) (lf 129751902421006) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6510092317) (lf 1008911876090257472) (lf 6510092317) (lf 6510092317)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1044920335768289302) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8781623039076013375510) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p36297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c0328436869f0d3c1bf8350a4a700ec08d9204a30308248c052518e5e0b7c399523d841648f2927c7770d4e11ac244858909a2150a926c18102fe003c07a8088a497082c14f823901be492640e924791821fd2922c5f90bda490e2828436a483003c005817aa47f002c0be523d8c56016411d4319844e055418ac31906ee0c5291dc5b1084e143a89bc5870b52172a64bc5ab0b9d0e5e2db86cb0f3d0e561ee91368307060c64b83a31815060e1cc8395072e30520bfc183002e05fa91cc46b094148de0978156a46b1c5c5c452338b0e1ce629b85ca8e671ce42f287328d63007405b90f88d5b1ac42f186aca463162c3e485cea45f071c09790f8a45b129c24f8097020d48ae3148654a45319b436f5227811e033a912c37b06ea07762d781dca44703ec013522187ae0f6c124521f87aa0d2290ec5fb004d486e097817ca43317842f186dea42f210445252158602055a909c7dd11354846314862b2069076e0db83d121d2076c907c12f02b9483608881171e61482e33686aea413023c08352078b6215ba902c08f01a5480e3b287630fa91d6e38387348eaf1d5c2f6875aa20306dc880856ea3d3052c8f4520183d2080c5f851ff841e47f63248248a3d7080c8f551fb8b1246128b8c1f522e147e61e7913ca3ef07a40fa8b36a3e7154c8f951f58b56172c8f9c557093d47c6101820119fd174e1bc838107ed17462e985530ba123962c69184907f23941b98843107d47be19388c791c220de4638836a3db19043cc8754a3d707a45f951e98b26072289cc3db2271479e3aa8753068e14428dad1b5113547960f491e384022f5a8f0c1f504022dd20e5c1b50395477e1e786dea3bb16bc2e551db840207a40fa8b28a3b3080c8ebc1f5172145be101916ea3ab023c06851d3837606d406851d1895e1c428e7c21104e2009a8d3c051234d47368748156a3970c7c11d51c9853e2b328e3c3cf07e1471607881248fbb1f744278420a38718dc210c3ff084147061ff805d084546fe40988bd915a22f28dec20f0c8a17f28ddd0f30fcd46e62d584a0a36f017c8be51b58fba213c21051b380f2203e40791b191961fa244fc89f1053230441451af8ca646b611c91aba1e6226a8d4c8c91049469e1ff842100f2213c8d2c8c90fcd468e13782ae9cb7396c1758deaa343017c250519f89864676469886b918e21aa8cdc6dd020e1282386c5fd0ece1c342b751998412448410f519787fa10528cac3ff083d464e464884ea323156c2b684888437082410d4b2b96d207ac595518f80c202228c6c199031a06947c5518b80be374e03284a08edf1d7c3b74d659ba635940c28d629ba706640c68dd2a31318e433451838ece460a8c3c7f1102146162d585caa3071c242b7518185d6181c01a821ca2ff18142238654a2fb09bc04a8106a2f71cb43c35179825e056206cc5bb07be1e8a06ac0d5001a03628bbc7650b661d3c3d047298e521c8c2fe517587461a143b94789836e076a2a3c76507a616b43e387a10c820eb42c587890cda0582240c5ad22e911ee23d8547090145d63b287c722e70f4c3d1517183d22cd26aacd4b1a9f1ea46a94cfd9a9e340c67e87a91a01353e6aa8d4f0f5a35326aac7b10f6e35528b7c1f504022dc21fdc5950f1105863b187870f121c1c30d85fc82b7056c007816087f30fec1ba83f8a2db236c44447fd918e1ff28b5c3dd0f4945a637286250cad459e303821aa2cb135429e51518a0610da003c007000245428b1c2e3072545862c7848ca2bf0b6c1a5514f836a453a8aec09f1702028c5a1515b825e06023d2c7650f4945662c7856e9b9b09bc14848ab919222aa6e5cdcd1b9615ba8abd1551139212e443884aa2ab232c407515382620e4a40bc12f008a0c340ae47e18fc2205a04cc1bb013145463028655223e105a43dc8ad10f5453e2b7837d039945362c4914b88d612228a4c223004d451e3b282490c8a19243d25145841e09228a1c12f02f520162c68804a28305440a58026a27f17cc398513d84de0ad289dc6dd094944e62dc81b7020a0772892c1b5224944de3b285b70dba1e8a89ac20f0c960922899c3ab07ed44c61d483f2a25f12b426e47f191821fc2896c3ad07ed448e0da91228ff722b43fd48a79182229a895c589091144a62c583b3224f1d8c3c448779196211a438c8dd10e121d644888768fc71f8c43a511d836a4472892c59722470eac0e551219096221c40a50e38752441a417c59721c5200e41788c7100544762cc911ca23f211c465889ca23b0ee40e5511b8cda1aa288cc82f118e234a88bc26f0561445631d86688d4709bc35182250525444e30b87310bda19a2888c5e10ea9443e46d88cca21b0ea41f842b986a60e1c15c510b8192072a884c21104260e4a883c26f052d4416236856ea1ef1d7c87b510384420ebc1485101826e076a87fc407081215ba87ec4ab09e143ee13783af07252a460fb8201152143e60e581c70762057287bc5850ee143d640690f391922062449c7dd1126177a878c3dd079e1f4a877c12f004d43b60db81dc919f2344467480991ba202246dc8dd11b543ae1f88377069543a61b390e7874e0fc2872c3af0525438e0da80cd100b0ed40e547e58fca2012870cf550dc63d5a04fc09f18620284563409f813e029c58341c9836a072286fc677071a15ba86ec46f093d) (ReplayFast.packedGroup 6 0x77421c90171c32385c967812f007a092408483e5251e20644648825107619a42f785f10c72009c80d809701ce0a8490d82d50a021b9c26990210b8e150a947c05d251d4b4e3e192d18b5a173a967cf97259b066c80552cb831e3f5295bc1d101c94a4637083e505a920ee370810902363cf41f282d505ae0a8414092b720351e063c081dc8fd7077480b900f087e09547784781887e403a27fc8dd10760dca0eed01703ba1e040358f6f00ca3bc40378fd500e2402402484ff08a2082c31e810f053e4a343f5888710424a2411a86350c620c6c80f901b0a061d5c3ac86cb0bca19a23c0c1dd202e4a4412e8780a5870f4c3e283f68f03077477892c32012404431b878100ce3dbc024810f2512206446487e725194a2610592888f031e0477852c98b561722963c7070ea54b1625d853ea2a3185c8a8900ea5873bc40368780a5234a4403092bca5234a4477852bf8c2a19b437886aaa48f0c7494a4249807a02220eec1dd04923bc480b825d2016042495f924701114b061e990e8a50701749419294a57f00ec08b8f3c83bb09247789017257e0772462c5170e0a1d0c4628822a57f4afc12e900aa57f4afc92185daa57f097495ecfd509bf063c80544db89b6155426f5283a506208a95dc3a9052107761248ef1202e09740ee9010a56f1bc480c52b383363e5a0eed00b04aa40240ee924788ae176e0d4901483bb402c70b8afd0102063c9238fd503ba066c0d48f97202a176c097854322f2163487c524780ba063c7ea81dd1e7a066c0d48f97202a04bc923928fa52a145c18d91cb203d491e31b805d07fe206c41188cb1082211c42b842309c214fc9478033201d077631b805d04160ffc70b811b1ede066c0d4829f1f2e405411c812f1046210442b842309c2150490d818107ae0772429c0e1248e214a956c593038d4aae2b2855f0a1d20ae42388cb00ba20aa94fc23905aa46a68d48818a5370de41574249823209222edc4d50bb6403a182c30b09aa1cd217dc30505f60e4a94cc46b09491d0638287408a2f082c28b5297863e0c74959901ea527064c0d58fd524864052343c66b0d0d490e31e840508a2490a945c4b50a254a162f785f1004d495e1ff832324ae4a5493bd27710a9472e2838180a2a3130480e48af880a18ec22891508eb718bc2104343847a1d5a124d0170686092235dc58b2309176e307901c8687175494285db06864024027875a86874a7c2eb85d50bfe472c94286bb25550cfe19f834307251aee31e840508a210dc33485030a0a1b8437886f7203e3f5480d9021009a4a343c787eb115e1aea942d28520214a1e2ea91a6a50b175494c51cba032182c80748c59082231245fc8c9117d22be44388ae917706647cb482b90a2470a3c0c18d1fa913fe0ca9014882b007406b4249a02e4a4c1248415203e13fc80582532012082c02786350eb74a343f5888710424adc11c45178c6a472a20ac415202a145c804804f251a1fa446588470356402c3ad900e8a2f4a7c27fd2ab082b18f42028451086e140c80f86151c3219a437886f7072e406c810878f1a3d09261249009250a4042124d017253e4aac80b863f041e4a4c808805107fe185494580790fd21fb43f588cb1082221c42388bb10ae20ac94d831b04920a74956900f082e105425d8473252e0a7418d8e191c2e145c80e87810eb21d5494384ff07ba40843d183e70cda0b3c13d86aa8f0317cc38186ab0d4e09ec3b582cf06ae1c6228bc7070a2e1d643978409080e13fc3c0856ea55b1b8437b82d507ce408294dd01100a24a2c03c87e91196211c1ff9297251618fc10786151c324a6c12489f5201e105c25d8517203a13047cb8193255a3f5228bc707253a1d643aa851709fe0f743d1529b868e4a6a95cc637234d4ac693286a6a55b141c8ad529d8e0e1ddc3975293a02e4064949929d202a4ac4804804f255a402c94687e91196211c95d92b8a56f4adc150901aa577403c1fe802f082e105493184bf0eb612ec23a901d1f2e407c79e830b064601049078fd48eb70ff43ad52b9809e082c3f58887104208ec11a8631256e406a3adc02f082e498c25f875b203a0c2c7cb52b789364ad614f8f6ea56714347ea52b1a55a4a7a957c0f702494ab694e92ab83564052954c49b024946c68d88846a54f070c0af52a5805e498a3adc02f082e498c25d901d0c2e1d6a951c6e30d754a7631e840508a210dc28285031faa407c026928d0fd6221c410929d20124a861058635064608ea94ed29d253f094c805529d8c7a101422884370a0a4a6e0c98fd4a527405c9499010a5334a2c8d35297a03e18cc8d35295841618dc11d5293a50a40241299291834a402a947c4bb082e403a942c05125164a12946c079251700bc8075285a50a01e2944c29f04714a1e1ff875923da138480d862f08454a163f692839082215c8e1528187be49fe2dd8788a4b7496c4115261a4c2208a93ec4d524f70c2c0ae52798eae1d643208480a4ef221c41052758abe121a939c6410f3247b4938c5f30dbd1406280926f89f615ba936c65524d7464c44d5269854208e2933c6a924cb17cc397526387fa183c25e8416a4c3210442b84208a2f1d5436985fc8a2b14542ae8516a4bf12fc20b525d8a86109c29e523d864648f292dc841114a194292cc605201d495e31984ed0845495644387ea86a3)) (q (ReplayFast.packedGroup 6 0x4ab23adc0570eb523062c691dc915b14c489b48a580de4912450c05d25290d462028350908f083c91048418ece47421cbc765072d20e602e91c287f71d8c1fd4823879e443240cc76522e520160da8804827706e409d47118ece1c4213cc21104f11e7e3b2879e8f431d943d047a38eca1e8a0e2c1b50389071e0da81c6839b06d40e64231841a08c233bc7690ced1e1e3b187868f0b1d8c3c247838ec61e0a21bc405086d0b9e10982e68973102425c41d9836e07620efc1b703bd075e0db81d68f171d8c3c544df874a43da20fc5b71181105e323881886bf0f648bb40d98eca036211dc071226907761c383810695021608b81bf1535001e20b8439047640440ee800709c2496420f400783ba08ec8088629257a105c21c91b500ba402426f87f304a2402c32a88a1115a20e480780070976021403083e510463e5c097815d03020ba418d835e904708ec80891b500ba4b322edc51b08b1105e20b84e1047640440ee92bd25ae107e31483ff24da107a2ebc4ad0a1d105e26f823b202246d402e90090fe6018402b8f6f249a0cdc805841701ea408220bc7f309be018412492b284771fcc11d8251201621043f984df04a2402c325840500c210dc28285da847707743f98823201e1814229901508724024315925f22fe3e5c44e88cb108e229480584170002175c11d48a58fe6210622985da904740247ea900b03ba18ac10584050fe6137c03088a5202a4af4282843710464934321831b1082406a452c1dd0c56229424d901b201e111c8bf925f113a3e5c4658847082e00048d648a583ba18ac3f984df00c23dbc02a88a5201e0c6c223917f24be22747cb88cb007a450c4238089039e105c084800324953f560ee864f06aa098270cc0e7004d229695e81dd114a08ea458c44724bd2296223900e90830a84372925b046d208e3f984df00c2101421b8643203607743158f6f00aa1b9492d91a4882f137c09787f3007a077430283fd082d08ee315820b235608ea2ebc7f3201e114c80a8439084e0774315831b0fe6137c0308181025e497c7cb44df9faa175c26f429b8c36493a14ac29506f20a6a3fac5570949175e3f982511faa40243fa8f6f03ba01642eb900f0c0a10e4315820b053e46ac11c4417882e498c25d927b20391fd602c91b50bae403c0ee84390c0a18ac24d91af2035175e02c91b503ba18ac10587f51ede126c80d86e5054208e44118841114a22c435e85d70ca11fd60ee87f300b246d4032862b0416386414f87f504714b8607b8122a5bf114c202850306a14b7633686a6a5b7154c96cc557094146d60ee9011236a4b5e21e900ea36b0774808862907fe4af48da52d585d20572966d009259a09443f952cf9082208a965c32d07254af692c81dca35b082c8b482a123594ad6235848ca35f082c15086e5235d4a7e33690dca4c318a4930525f806e45fc88f925ea35746ac32a529d8aca146294bc5b9252711ac24f46b18b2e1ac2948c88b10d32344434525f87fa181492f521787fe485a946c20b054a08e2934c3fd082d490e3018654a3fb082c11d51b5a36a48aa085c10b00f10d1e036820f068e47f2778c61b25391fce77881a70fe503f607e8026a42f139421151a58c96190c804901b22a3082c934501f8c564a2280bc0930add213e30286250dca194a3f9d01503ba193c13482631de2405c7ea806d066e213c202864b0a0a44d421b817f053a041421c81cf1ede403c025810f005e039403c91a50fe5213e0ee864f04d2405c7ea82631de2213c80848bb850e0e4a427c05103ba111431483ff066e01b445d84e10846213c46487e702324a3245dc181025e22ea80bc18d1de13cf63b68d56918b186c461c66d0eee1a9a3f6d2170fd9230636e916a8f031ba432941dd8f0207744608ef085ab208c2ef88411131077616a81dd202e403c2249015031a3f5441dc06f24852096267856e893312642b74819880a01bc28684368f033cf43c09009202e0b548a8806524863f5402c88af203e18d4805863d03ba10e42028437252e138440c88c52039207e46188ad103e145a40cc7812012405c16a915100ca490c7ea8059115e407c31e81dd0872402c30b86690312145c7cb8819049223240848825252220ec95a515184be1e0680b82551de2405c16a80712526402a16ac7811de20b54460c25d202d1fd640e88c10fea4ada16ad00b05aa1e04778806125951e063c09010894f11ac2b744a38946157c25342d5a022454416a528f91921fca8a8d01704ba1e047785019a3520b4a16ac2d51e7b40540d4900a8fdf18dc02e820b05421fba70bc20b253d0b5616a90108fdf19ac11c87eb8d7a208c42088b085ab1fac804863700ba082c80583ff03ba10e480b87811de24af470b85e70bd2185480c87ef1ede0a7c70c82391036206440e88cb1192230442388250fea0b5479e8f97025e00f4013808b01c13cf680785ff22a200dc20c42d587ca0b3c34182d48fdf405c70b86152032403c2f485e70fd61e0477892bd2012402c0ee8439259e04bc01e8249251e009c084811b1036022c79e88cb00660a0423a87ef0151385e3f587811de24af4804900b0c6e017410583ff03ba10e470b8f6f053e08e4411881d1082230442b87f51c32109407284e1039e408690d92b29c330424086808900763cf270bc7eb0f023bc495e90092016) (q (ReplayFast.packedGroup 6 0x4f1e16c93c5873e44643b853bb8b164eea9e1c58d03914ede1da93b6a783236c3ca53bf8d9e0ac29dec4b102754eee3e4939ca7731f242e853b78b1a4da29dac3a9270d4ece1e983a90f820fda9d8c77705254ebe1108310a75b0ea49bf53ab895a14429d4c0c122394e9e21885fca74b03040e253a38b16325a9d0c069004d439e2f290e6a73f16345e5539d8d36449a9ccc8d71106170a595c1e103da2cac9cc8d19273a4da45bc539d8b1a2de29cdc30b0e654e660f48afca72f362c0c68e0697971f3c64b4b2b87520ed459581f703c22f2a9cac3ad26fd4dce1ed9372a727460c39a53918e7a351288cd11905e94e3e18b938d870e0a4a9c5c3f127130e04149538787a61f1c1fb538582a607229c1cd1b0a5634fa5cbc685172d4e069b68796a6ff0f3c1fb537d899a15ba9bdc58d24bd4de639e8792a6ef157426b537585b213fa9b7c5a926dd4cc69988476828b0e6c2bd80a7028a07029b9c0f322694dc62c385cca6df14c42e6536d90ea238a9b5c86511ad4da606081caa6cf0a449b2c2730d4d439e2f986a690070f341b090e685ef200c17b536389aa1cca7ebc23d055d3bde2c691229dc716340e54edf9fae3b8c02e805b1dbd3b8e7eb8ef700b23b8a7ebc04d009e01447eb53618c264c72922c45524894d7e01c93292242498a877c06721dd4d7631b8238a6b74c7408a91b2a6b3175411c535782620b9a9aac27b059d4d4e03492fca6a300b408a91b3267d4d3e2da8788a69b16b43d0534b8086049a959c4c125654ab6270831b25594d2627f882d05e94d1e3158654a68b17cc39a5343904210e492a8078a5ab184c96a53418b6a43b2385c70b05cd4a9e02092a6a67f181c98e533d84f20e4a33ac67504f14cee3708656a67317cc2f18734a66f181c31286e526324c72085c02b0096042a99ac12f060e0572999c4fd09f215ba998c86310f9126624a8498a2a318c48a8532985da4ca2997c6170cd14cb6239932b8c26465a994c61104394c9e16d834ca64b04bc3c4421f85d2087a991d197223e194a990c05f263f046c044531d806209f410d531b80b20c748fe455190d6154298bc039087a4c5c10e489f85a6227c32b5319a2aa22743295317a2aa22749155315895a481a426c55d0b9512fe01c8613097e0bac42687e104394c4e02e863722a112fe25f9268a623015414f862b1c2d4c3e01d8088a49f18e4927530d807e0a52985c61304364484934526ba4d6108a984c381052d4c1e2d8850ea60b16e43c453038072181c329889d10ee45548cb821b08e609ec92952d5807249a410e84bb25a94c0641a832689231f643e883ed0f49122e245855709214bfe31b805d0542215a97ec2ad25f719148a24e19825e386490d52f9804e05b408352b7896e1c3c09d482589a6209290bc05b242d214e1438671256d1d6e1e683f280af015c3ad82a310a54bde171884081cb09dc2fe40e38aba1594252400581ca001407152f58ac615b425052f38bd61a9a95bc09104f1014e02992b6a5e30f4c1fb52ef87a20fda976c4d702b94bae1e89010a5d3161c8c247838b161e0a973d2db25914b961bc81caa5c7018490d432f865e060296cc58709b14b5e8c98838a4db18a4210860524d94b3e2dd90eca59b181432a52c78b12121a95ec14d02754ace3079268a55b47f493b8422a52b1b3c251527b8abe173a070c29f01c1499e0e8917aa4bf0eac0e4525b87a2075a92cc3d703ad495e16e813aa49f1bd4334524d8c764b1a925c2e1027549262b284888cb3157c2e546578cb2175432b52478b5e0762922c065201548be31c84a2a44316ec0ef521588da0262709ce131c2a15ba15cc3d50571479e1c38352a3a316e40ec51c38fbe20828dac061202946be2d58540a35b11c4252501f80aa407a8d5c62b047146963028652a2ff190c21b517b80aa0a7c11c924901c945de93b88a0a1f3015c87c485790ae20e28bac6030cb145ce0979014a2cf15742b284a0a28f02bc01351378f9e0fe289ac5af21d9442e2c681c681c303849248238a1f320e431b829f10af215c9678238a1ef46142d587f4a1bf14fc2a090218b0e325a80ec5ab2471406e2dc83df21d940560be818107ae40462dc90eca01f192c21b500b8c7a10da804d1850b564b627eac64923cd3e5e033924c91bb06d491748d1836a43e23c0c62b235d180630087809193083c8a348b78ed2437a44cc04b203d225e0279288912b017492b489180ba491a447c1312429221e1049166910b1d7c8ba45478ec645ea240c5470901210e2cb910a8eeb1d7c3ba42198412086210fc209043d085e1048216843b082410e41c1835e070220cc3fd0831074e0d881d2846b082c11a442387fe108a11cc20b047108de10582368f2f1d843cb47938ec21e4a3c8c7610f211dc63af8770884b0ffc21247738ebe1dca3cac7610f29201e42188068fff210c3ff47f991221fe2441c891111d21be448886e90cb224443247df910e1f7a42ac88710a91fde44387f690c722dc431485b916e216a3edc8d10fb50dce4688372825b2344096485f91a2217a41ec8dd107920ce46e88328013232400445df9132177a440c8970bbd21fe44a85de8aa322042a8487d9106154241ec87d0aa11fe644285508fb721fc2a84373907a0dca096c7f9025900263ed80088fbf1f7c0044f6f8eee186c93348cb836a) (ReplayFast.packedGroup 6 0x35ec4d684511c9e06ac7484e1385221ab26fbc83b030e37ea6e1c383071222bc41d834c9b7b1bdc3344d67880a36f42b6838d0ac60e0c2ad81bb036e12246e182b11ace12926e1c48f0c2a0e340dc837b037619b437886ab052208348a44dbd80663a5a6cdc1b9036a0114183815680af366c71e8e2b00ae36da6d8c02b005e36726c2cd851b1a2af415f8af49b1b0aec1618ac49b0b2adc6c28ad29b1344fc3544d8585922b326bbc6150d5617ac33440a9a30e02a26b9d0f5047135b602294389ad335dc21e8d72806700cc6b0cd611af5359e09381069ac3112c73248c3814e2ada019cda30c9e06dc019889f88ba2bfa019c89f1af600cc6b08e90913f35eca3f8033113e35a400388c31acd35a6327856d0ac6156c2b48e1326a24cdc027804b009a3a247158dbd1bee4bf419b82689acf4d4499b804b1d62126c6e14d638be61aba6b0c4051ac2061ca468dfa9ac306e40dd820d004e01146f048c3a6a24cdc025804d291a380c24d8db08fdb1fb48d2489f805651ca32ac56d0ac6127a02bc08d021a015a019ce650066123a22fc051084500ce0d3803282bf06e40da804502b100ce4618d5f1ada00cc31186250c4e18ac6c28d8d1ad20ce48a2935304960a746b08d67021a09f499f889f102a212c22f4033806618140dc81b50caa22c444e8d6310ee4554934926326c212ec6c48d67061601140af48c3835635ea22fc62b0c4e1894302864f0dc21bb422f8d7b005e4a948cb926908e612ec751861b1c8a3b0c4618eca9c8b186c3838ef11d8e3914a47c66d2379117e28d8a25080a117aa46c1b9036e14140be548b8c4e195290ec1b9037617e490e4a4589c62912a44d1910d554a160dc81bb2509521e2f586aea90b32d43d68cb69bb71bc43344d97837206dc0be49ad836e2bfa247ce9b06f60e3414b89ad291235ec6cb8281036a00f42478ddb022e06fc0408a88891f156c2b6848f0502521a6cbc56d0ab6357c01f848f1b2e5212a44cda30ada156c2468115050201cc1bd838d052e51bc0938abea90f11d46185485a8de30c2a41d1b100f152068aa8826a8ff04546d14e1b866e49023f6c7ed00f136a60da81bf167d365e70d8d971b51386e13e82811c3551f6a3e82a3053e38f2a3ec56d0ac6156c2b48db71b970a846e549ad9d360dec1c682970ada156c2468da3050226b23eec4390fb926b6a3789aca8f7021c22e5479810e51de333845ca37746ec03c49ad837206ec4d689af004d51d60438262a8e718a48d35319a632221aa37d46f1b4551c68aa889d0ca151be23a8e649b2f09fc6cb546da3ee2ac40f08a9a8a8f16441d985469653081c59445278a4e2bf2345c68b0d2a17f2a35c427020a4a52a34c7690ce615baa33c211041e0abaa32c593012e023c2b7837d0395518e88e8041284151860b78175004d517e256853309b1090e1218262a8730c34a1c545d84ea0ad2a2dc407090d516634986890bf9515e392872b0bf951561eb85b502ee1e22a29c59d0b3e33eaa28c5ed0bc21cd2a27c3d702e6075aa26c5650abe144a547ca8f03ce2aa2594c1fd03e22ca2a25c3d107be1f5aa24d07f1e3610fc84c4bdd8bda17bc2f8873523d2009a57fcaff03d62f72a23c23d0565511607884330945131e2be87170eea4674263544380f60492a20d333094150fe1dc8786898f12ac29084c695ff2bfc66e54018b325002a10c599284150f62db87a08e6f17cc39b543b80d61462a1cc61f04610ade36e82b3856e0e04159543781ee1b3c15a48858aea4e6444254358d32121aa19c23d069d509e3e186cd284d50c664d8357198550be0b180db03a550b60ee82b0a8571e9c64b54298c3208c2a13c3dd0f455096061911ca847162c2d687bf0b9d50861dc81c8a7eb162c9fa41c78186071aa0fc7cf0ba1344e2c58d12a83b026c0e2541b8f4e0fe2a07c4b5027550362199238a8170eb48935403875a1f341fb53f38b9a15542895345a7e6234a68fc3cb0b4e1e52688c3d30f820fd21d0c471013105161d081450e2e201c46c94029657186c9a286aa95ff2f74595940b281a0eac0f481ed1a322bf4614858d1dee20c4a0a8aff1a22347c1e585a7281e34741d185810f521dcc46688db0f2a0afc3598c6d283303dc1e783f1024a094415b4d138f9a449a57fc58d07561a043418aff0f9a344a938c5ed24e1505e2c08772a82b163496854138e1e4d5aa08c58b281f1f3464b540da81a2f72a05cbdd281650360f08b78a8172f74a05939f1a354b463e392d0a81707b468c483f85b220fa57fc6790d021a0c8938aff0186344aa04c58d192d4dbe2c3936e8a9711f42a585c2a80f1f940e054058f960fe2437c61f0c3a1e2a418c0c32249153e17a882d106213fc437854f098d500e34285810ee950061dc9126a7ff160444253fd88d6121a9fdc6cf01ee12929fcc73320e54fde2d485cea7eb1f2464b53f390d6131a9eac47127a94fc639990d2a7df1a5c34685fca7db0f043c953eb81ee0aba9f4c39f0e2e1dc2595cb2b17b913c69b684f0a7cf0d941f853e584420b7418753e38d961bf29ddc3b727754f862c485caa7af02f49eb53df84de03dc36e83dd05694f763d385d0a7b7088418753d98d6e1e529ebc0b1004d4f560758098a7a7157c24653d18ba2172c2d687d2a79f4dac23b53cd818a049a9e5c7c30ba14f262d687bf0b99)))) (q (q (ReplayFast.packedGroup 6 0x36d411c82350c6a0c6c3ac8e22821706d40dd8e0b0baa042c7614d6780563a6c20288991de20124035882b0c7a1854378842b0cd120ae6d18e651d4600bc8dd47f3836a06ec70f8e75005a3b0c03c827b0fd2035c43b932c8bab382c713802d29064caa004c89900ae00cc6af8049003639fc778800880af015c016802f1c2200ac02b802f04b2069472440579ace015c20d8e9b005618542b1866d0de2175435386a908e60a3406287f32472369c717882b1cc9369e0dd81b7055a01a408347f380e61fca2eac89900ae3a6c01586f10c7236b46e18051021201e43f4915510ee106c6d386150ada06d42b181bb0dba4ae48d385d50c661284a118de101ae11cc8cb8e649bc33a6c336837b036a0e0c13d828d0436382c71191bd26a6379419c83f325f9370e74d866d083615b42b186df01ee12826d6c1b50376034435280ce9b4f18e4378866d0bf217ec6d3921c80af106c74d802b0c2a00cc00d801900ae19b437886390bfa36b46d3cda70cda0dec2ad92f50f3205826d6ce9b0056015c30a866d0de24644353405780a2357c03c87e721e600cc0158de100ae01b48d385d50c5e36b4701935b0326370a6f0cd5f006601a46f040578836015ca3e935c9bc34ae48d3862f1c79369e2b685631b4e1b7a6d8d1972242086a6d3c1030941042e239810a9b2b0a7442b4899913219540158da70c7e226400580331d3615b42b18d95055a12826d3ce2f009e226400580331d3600ac6d386550c72365414e8e7f10af18dc42b4da79cca10fc73f4899801600cc020802b113201046f081a11d21365600880130c2a0dec2ad866d0de217f436f94731ac31a9c06586a8913f050c0a08a8c913337dc6f0402b80e600ac6b08e968fdb0834021802680573a5c015802f1cc900ae732889f00561fb4024806b113238ba3f6c02b113e1fb4717804f093622666df810f237622623f6c02b0c0a227c3f6947d1b4e012c6ca810f00f136563f3925521e6228c8d58d949b4f36dc74f804f0f011fb60398e451d3e042431286e51c5e013c3f64da3821e36fa015c02b113e101477880410332378244fc073036e227a6cdc1430439042e13d80d6805700cc6cd80690216357c6d18db11d0a369c71b802b257136c60858da31abe51fc3148db1234d51fe0858e7ea8e74bd46f28160a5eb158c1c183890ad21c443bb87a09bff18dc44b4de58cda1e6437986de9b4739fc2228e969b374bd4085c03300e601c408582629b2b38dc71e884f1c4d042e039803300e2099c0378d5f021601cc6b08dff1b363792085c04900e20026037806b1b7e37ec6d18e2f021600ac04680088217042c6ca54399c5e0a7c6df4de5830e37926cac18d1b294d460e88bf6a5fb4bf499bd33703ca07cc4a85337927e079c50052a5836a06dc95252fd836a06dc4c4c979125a07fc4c452a5a54a25e40fd892ca54b078c0f7893ea50f25340f18984a367046c01951a5801600ec01948f9837206ec47c518b837206ec2fa85f7004d46262b685632315461e2b68563231600ca89fd0f5043540661c6837b036a06ec06880d500860a4a415c82b26553bc60dc81bb041e01c40134ecb8082035a763c29302d53b0e30980392366086a6b9cd730435177624380d682d715b40da855b090e035206fc1b50ab606ec009945b01ad00263f3829f04164a3c8798239046a037c2ee816b00111fb66b087ed1cc93a9e59087b315ed3a8e74f91511c5d393e2c283a50ee5374e0f08974813f027c54d4da98ada158c6e94da18ada158c2524d93a9020b4a6c0c2a1203245426b4cd691b01357e0198119022e04446af805f1b2536760da81b711d623bc0f28902967b36746d3843d1b4123e62f385e9004d038602a80e0806700cc47c8b3d04aa3a5a59ec03311f2083c73286051b46123c753866d0ada156c244838d03720dec0dd8251049a0a447518007263a455444e8b3d004e10142f38e7f0d5610f431486e123492cf60038e4f06f606d41c4803d010237841878da905d62cf40508ab89d4f00cc47c8ea7049a368c7328e9f1d2e001c9b086250dca1814a384eb1880a127a753c03304aa23e2751cda31d1309f400344c78286131a6dace0b053e36d272bc95103c226226dec1e1127d25a64a281e112fd23e601981b9037636f473f840511f2083401f802691f325a46de8e7f1b4639146df810d11f139161c68383037606dc083849b056136f66d181171b7a00cc4b48e65036e39124b4cda300660e340dc837b036a06ec0db8291000e09f40408969004e25b40f0893092d306d40db896903c224ba722c25b010e3a5c21e8afe9b7b38bc01981bb036e23e4083829d1b7a399431b805d0472208412d88551d2e10f441c4dbd8c6e01746d180070472206c8aa93611cc923e67178da300660e340dc837b070606ec1578dbf053e23e447b8027007e0a44003827d156d359e20d8654806735ec6b38e7f00a236c4a3f8da300663a5c2b68563093e391495c8e2f049e36f40034e4580663a5c24784391c57185437891889b87387c12c8e569b7b4a1c9ad4d6780663a5c6b3848f071a0dec30a8dbd0cda1bc41278291291136f66b38253091e18546b3864b1c5610e46de8d671c560dec1c183f31af60e0c2b187a30ada1294325947f1d3e39144578dc3228a03dc7278eab1d4e0f9c3c78afa9c8b3a442248e649c57) (ReplayFast.packedGroup 6 0x1840c054af8c8249c43aa54ad80760a428bec06722f936d61178db4a957003c0c051ff84d2098403191fea5f7018c97d54a9807a0c52a53c5a3235552960638290a1fb148487e54a382ca0c9aa50c6cb0dfd527e0b18788a57334642958d3ca563164c958432982d21cf419451bfa572354238ed1bf0e3923262dd83df1191527616e812f061d526e1c383168ee30e643b854998e9e1e92a4bc6cb0f49525691190eca9271ec46a554918ada19daa46c221052909de13b9378891b12342885489884e116a3bcc77921fe515aa41d0ff02c151fe1ec94398d9650e21fdc69907f551f621384a2a53316e43678105253151ce1099368a8cb1b3406c543f88ea411a9e9c55327a51d36066874ca447040491154398b6e1e8a07fc043240903f608180fc81f303fc07c54178a0e14f2944c55f25114fa611691d4a7b3148469e53c98e5e0c4a9d7c149029e009a9d0c35b19a14e362c78486a59f51843c442fd875e0e1c17e82909193232403492ce98f70b041668c7aa317114c25043718c8a083c1b885fd04e60e4c14c804123154e161c38379062103e607c802699931e248808180978b33240b38bc494af0b7c3884a5394a6295c2fe4c2d8d0230b25bec5810b0a2df29bcc46f0ced4da616e80268e9b165c0e647478e9a1d1a9aec149004d12362b2849e82d7156c2b6816b09194d6e0e4935b0395039688480e507254d6e02080d2a6b3072c0e4804124094cb61108262a65745f49049102a62f17942f08758a6170e4c88482730bf93ac62038eb0a5fb00740c052f58b6e1e7a87dcdc321f54b5604a827885f30be41c952b98f6e352a959c5bb07be1e92958c15303991b6636c85fc8e8f1d1c2fe4e498b263922953c4af09ad4a961eb8392a51309cc33b4ec387623b0a942c67f282d49b61148268a4b31b0436385fca4430ec40e4521f844209a290ec5b109491b2613782928d871b0c36485fc865710f419551bd836a51928ddc613262d46ce21e926c8d63003435851ab87924f626fbc59d1bed20ae0f4882aa34f180ca454d8d85823632263c39f098d46960779442a32f0ebc9d7519180724c2a197c135065d06ce02a9288825b06cc0964e3d8b4e38f2719c3c71c6546262d59298a30f00e49954de58c82379287cc05d26b9403e2be93e89a230eb46884fd7806e4aca778c3b526d13b0e2c993849d47162c9e44e2b87a244d235ec6e30c5e0a8c33586bc908706d4421487d8b7238aa385c61d10f90c06180870a9d3f10147784d13875a344a742c599287d39d6038900e9cd7072ca3180d29c9307240e5808f228139160a881cc9c7b0f2c3c94e37847a487a719c5a326f138be2d683d90f4138ae1ed810503bd389e3238509086d388e0bb92589c3f0e041ba82928d4b11ac2ca86a5091938463e5912c9c1716bc3e785ce9c0716e46fdc0f521d937de28e90fc9bdf0f547eb4de18b760f7c3d04ddb8d9603626e3d0ed15fd370e1c383771b7f08841494db785620ad404793a09b6b0ebc9c683109b5b36b42524db18b2e072a6d6d20900d6127a6d4c3df244121f6021828d04610dc630d948e865718a4302922b005e227444d8877232649a4290845e86530cac1b88328908f211c3c4436f86de0db443e44158082070c20a92a68e1704c43854da7809e46aa6d1c87722aa4b526d0c58f08d64c526cec06122b536560b3816917911fb60dc81bb0fd9359e2818756935b186c958482b83c207b454b45d580de5232004c0091af620ac2ea896f80be46ca2eac5d5135a36a48d281b90ac6156c0dd85cb1ace1014778802707060e3415781b5036e50e44e5896f03ce24ca6b3ce7f1cca10ec74849ad9056021c4d6482b9b2a00cc8d28e9b1ace20ac21c91d3037606d4067827b08e639943f980069b2b01fc415d1a5231202223f9c613105519569528d9c8bab19542ea806508a610148d28ef1037606e40139285086e14143f94899818a1a9a3f9c033234a022408d8383071a0abc0db94391bf636fc0e8896e8cab00246bd45d58baa19540db8aff1cfe10f473245d58baa3a5a32ac5d50ada158c21c8655234a1fcc74288991b2a38dc250856d0ac646cc6d3849e9b2b22640dd81b700ba43e46e391b31b2a041a44cc06300be38dc87c8dc68fe722643f98da09acf06d40dd8d668fe701f43f980329b433a6c0da81bb230e359e14680ce9133461c21c87f3036a06ec0688473019e09ec73286051056001a42bc05d10ad20ae01c8db08fe715b42b1811b0941195622e85d58012175422b8d7a8bab3a6c715865480af00e4309821a80571a7406840099d3600ac00484391c56015c32a410b80d6391202bc40511323bc41c681b9070606ec02b806b093638bc74f802705620a844e74057801210e474d802b0c7a18546ed8da0809706346fd400980ae39fc0048899005606dc2028ef11ace012c72281090baa042c57f8451034e39aa085c4051de206ec0dc8027041a042c01780790fce43cc8a8849b0fe5042e0858e268bab013c0268def1076069c719404b880a226477885d5009e012c6db45d5880a22647788da3037606e46b38027243a00240158e9b10561bc4732820d080a2264778802f00f21fa43f3887721e6042c2ea84732656465c6da93588bab22642028ef100563a6c106810b005e01e43f390f30c7a18540da81bb01ae09ec3348ec3084e)) (q (ReplayFast.packedGroup 6 0x57aeaf588f7057623c2af5c2c705822682af4d53901ad579e05f8026a57b0b7495e55e58bd217dc35754878bc2521a420c7271081345e291852d1a2d578e0a68026a6fb0034005810689a313449be55e18a0e1502aefc5b725660f7c20b8788a6170ebc98555dd86ea1e92a1fd43f20b1576e0438124abb3083c12f546fa8de3a6a9c7c3af271d575e07a95d086070b7418b42f986060be2aeac6f70915574e10295b6ab8b571467c4d15886e17b425c45098a121262594c5290a5a3452547cb29151e07fc0f98a86ab7756ec3e295d1840a573e0f68bd6a6d344249b483928a4f149c58755cd821e3c62928d5392a1e494430d86170df5572e2f685e10e5d57262948bea9b63030c6d855c792fe25b49ff8998ab8b147467855c38182049aae0c1cd004e155409d53c9a3ca07b41028aa886270c4c9e455bf8a4614a469d55bd8a4633e297ec01525f956ee10287c525e256daadcc221293956de1018af6ab6b164c77855b3894a15bc2579516ab630f5c70152f181ea406a6aac5910e521e1a5f8cd5507a644ccad48dfb1aaa0e545f892f1075256be63e82bf18792fc65c781e117e1355665695a91bf656ac41883ab26fe35547429401284244749d4861b015e1aac2f985f50bee1cd48a091c580f647126aacbf31aa635542d38d4b1aa231f4695839f2b5b46ac8879284ab572fcc0f08b909bf716e41e88dfaab53475c58b53eb847a4faaaa8d10f0ee50cb61c9832d055d520e0da948297db0eacaa84bc597da2f12a41c5992905569e30f8730ab4b164c0e555a386ca0d9c17354b780be52dc04455a18c3a08c2acfd59929fd529611194a4a9d30f7c0da876507724424a74559d86760da2acdc119022e3b32accc01d002e041aacbc49b08b156561d692f0ab27040c15951d7a3ae47c2ac8c1e317e5563e1d492eea93f16e4a4f51d7a3ae47aaac6c3a707ed475eac291d6a59f16d4967474d876a1d32722c593076a031c722558b87a24c123cbc3c70f2d2e1609f8b84a8d305dc43e42d584160b5411b48b788de51a445b51198c22086a3bad1190ee956262c99314ab0f54b4987470d8c8e1c32669c3c50796334a1b9c26d07360dcaac2c3ab25dd528e16c835929451dd61cf8774ab07178430e9500ab0311bc355511b801a00740ae4d4da842518c0ae4d2d87724bba694d11b0cda557a616cc2d1a5a30fc3418d4c985b34a433f8c2c9a5334a461d557f8b7206d48848597108611ac8809494aae3088cab8557d876e0e4aabdc1370add530633194c0aaf30a44336861d0d4d55de00f8019020d0c9e1ac8326a6eb0f0c9ba55758b6e17f43a386d70f4955ce0208156aae3032c148555799fe555c66847f58aa61fd2ab7c23d07aa445aab6c4b70e21519e1ed810528cd1c863908cd0aad71d9c1728392aad3007400780d0aacf007406853c58e2e15f40a193c48f231acc3c84d559aaa35429f3c3cd27cd1e5e2d18796970b050c5c25565873e4a12ab1c20d041e0982532ca6514bd558601d80d0aabf178436f555d82d247baaadc3a907ed556640690f321f1555e1ab8caca3870ffc8e155558cce1c02aa9c7070ea952661ec9498aaa30d941f9554f8c7a17f2aa6c5950d324ff2aa5c5b906ea43b2aa4c70728a21d5215cc23d0571470e02e91c321f119d61538674aa8f0d941fc50eb847a0f4487551ef878e1cf48f78e329b13186c6c455458c320a52aa1c5e10e61550630b8730aa7f0f3c1f9553d803e0044068553b8abe1222a9cc04300820c3aa9bc3b329e60fd2a9accd11aa61c8639e8d428e370f3c70845d98e42176438d46d98da61b62a55d52d2956034aa99c66704d154c60058158aa5f12bc2b7552d802a002c069552b8042004c067552987661cb42c8878aaa4f196c214845caa4b10e48c353a1a74233faa91c47b26d64ffaa90d143039134a63428d28a27711ac89d54df820a537a5f6c16902ca2fb2a8fc61b0d5129964fe87ad14c95476108820f0561546e2379314aa3316cc3d247978e7a1e5aa8bc6d50db617f2a8ac5eb0d51544ea7c82b2aa2305cc0b68026aa1f01040218314a37f46fc67f550d8aae11c49ad54f3a9e63a1233ac0950ce9542ea858d50a9d316640da940129d219b406c550b9aa61eb467f5509896a15baa4ac5b921fe52529aecec3076206d42cb88430d624d749105507841a084c18853a7894a128c23793a6aa0b168c39e8e330a4212ac0b484f086270c3c30f8312aa0701bc0c052a585b64a92a80c26104d2018c8a254ff80ce05eaa7bc3d329ed53f61e890eca9f711ac9c654f98c921d5237cc61b0c2e1be2a7bc7c5287153d62dd90fea97f18e4a5f54f386165082a78d20900164752a77c59928420c2c3c554ed80be018c15754eb870e0bfc14954e98ec6378406c85bb0c82520aa73c3af045a52b2a72c013004a0562a71c6450dbd538605a8098a9bf1b3c15954dda4464742a6dc4290945536613086f707f1535e9f794d5a6f217f2a69c7d107f13bb639e81691dd9534621e8f10a99f126c28a402b80560a42a66c78900ce43b2a65c3af029e031c0e254c9919a531e46d8e32a98b488c0eb54bb875e52eaa61c06102f5530632e85fca97f18ec3d254bd884e16c424f48c7870e0a42246c5b109190ca64638328a97708bc30b8310a97318ec3aa54b7801a041aa5ac4b90add52ce25c9468a963) (q (ReplayFast.packedGroup 6 0x30d43428d22ab9b16a49d555c3a15a430c25e9080aadb0e9cb1383f2a333466420c556b800e433c1769060aa63005ca985121a2421062967c3d1259d55763e68786aa9b16340e6550f85b255729a2c3f907a61f421fdc3ad0f960fea95ed00f0e2e4d1232dc3cb03a50c4eb1784a284cb543c95e83b104ca56ec2de87d506261bdca774313a57a543c2de95bb0faa166418983b104ca58fc05783630392049418380f101ee098c32d9144a1d70d9487554938f66524a358c1b50d612df62bb8b7c8dab0b94ab642778daa09daa9cc38d001219e41bd8296aa5300b40034bdd8bc22f726dbd51d1b6d51062d894409c33019c70c52f980ce4be2a87c36704c9541e1d893af28e60c5aa6ac3c718a54af618994d525791df60dc956a84cb0c4c13287cb25790996132877ca57b57443bcc0f50249099618982650dea37ec95e812484cb0c4c13295c306260994a8385bd2b761f2caeb8778aa0f56ec2de87d529ab1c9c1894db58c2e36d2132c2650dea0c4c09280f5257b5534ae8526d879225c292ec5052be90c6618c80d69a2f0f041df83bd18bd09961898265080a049c09280f101d6125468b83b324ba1664aec9610a4bb497434c87772a1e035a92ec4050df618f4af983b301ae57a4a87872b29a9099613283132bae128a928c20503da25e268bc2650efb56ecb06465b8bde17c49d74265874e196c37b96310cb61bdc189963d01e203dc6fd87cb04ca1184401925108d6127c2d88d172c6d196e189865b10621c9e6fd866183da07e459b465b8df6199c189963d01d637ec3e583a704ca049c1f8837f2bd23b0c57f852d03da2eac5fd8beb17ca102c342908c863300740ac4265862656ec2de963d0cb619e400482650e4e16f4189963d0cb60994add86f70faa0ecc34c87772c3a03ac0788661024e3b0caf442658dee49b41338679001203ac07880f70f960994401823a84cb0994b0c961d08ba15042d884ad1b42521c18c4727892a10143ea920324ba0ecc3bb877d09324c54a8384af0a82549ca2c4661a3e611742a085b1095a3ac426e815528e5196e189963d01ea56ec2de86fb0e4e1f54ae6952923e6150c29e962b0cb619842d887251d6243742fe81ed040a25d2393c3130df658f407580f10b7a0e9c32e95d90cce198c2a185410b6212b475894d5063220ec95e80272a7257b218cceb123e643742fe872709ba0c64af1563f824e0c4ab1cc5bd2c7158f60928312ac77005400580d68ef31de434d86faac734cdc4bc81ff125958b64ad81e7132557363ea952924b936fe73a84a2821b043c0868ecc86275734189921f06260ebcae6962d07e20e0437b8dbea9231bec34d87d48ef30ebc37b96350fea4a24b0184050c7a1f543bc95f9071a5242944c5610ad612923bcc6f50fea18f437b84050ef24a24afc56379e262bfab1ac6f50945588e2d88510abeb01bc21b550d8c9617f2a6ac21329a90c4ea8686c70d9e1bd437995cd2c460c4cadd96352bea11acaf856358b7a099c13495f5076258cc3ea88030476451496d952d039558ce2cc9421061a58aaa86d5cd0626128ca86962d074e58c61f8960504cd58be90e8436aa1b0c4c3fa962327920e9cafa86672a1a582e235960aaa1b1fd40e584a32a1a54b490e900aa9ab0e1c16f94d4ac5b588c9e455cdac460d9c9e454d78bfa09cca6b4f27ab9a3dea789d0771e251de634d83af0c7a1294b01855708de1de2789cf091e263c9ab15c3b30f1558a623884a0ac4f0dfc1ba83108ef30ecc3bc5623862616e4a7e95d28ef31de43c54a8f803a003c0694313951e0c4c37a96232ba558960998158ac470d9c90f5603841a580ab10c203040a240a9f4c3af05264fa414b561f8b321e2ab06c5bd0fa92a3eb0683130dea2a3caa6c8032c3d2a3eb0683130dea56ec2de9621151e1f541d9954d2c1d58862de87d50766480c33a92a52c3f4d4c133561d88ba150ab0dd50f23a958662b0856b093d585e7dc81bf1ea54ac61d892b0ac2b12c495e5613840607e4475484185be2102189c3131d8657f2995c44b20f94a960db92a48627429499580690626574c1b396130dee099ab09c3af06ce0fc41c08dbea6570c4cae9932b06ce208ab08d3af03914cae9958312a14b574c845c3d121d141de83b908b087e4292b01c21105253c4e21e8f12a0ef11142259076abab08eca2a8e74ab830ec49d794732b81494613386fb290e4512902c6790011149e13f827d1ea90c4eb0696032b7616f4293846b2a9a1f541d3880321d20dfc1e883cf26fa5664902925102b2575418982670bda01a48a25205a24a165c904960b00d2099a293d6110b7a1f541d392050b7a150cacd852720aa069478c56118f96574ab07c599223a023c7355251a4a2489a932c61b24ca1aba902d251240958361b395d2ac171bdc243560986ce1f52b03c73d19f140a67f09065064640a2b01c6672c061172b02c3cd079e08eab01c5bd0cce4974231482ba3b220ac5585601abde57fe2de91eaa9d70ebca7555fd840607e454d55fb9d9a3c7423a8f06abf30ecca2b878aabeb080cafa55f787021e22afacab103ce2a6aaf9c595090d52d616e94b49ac717946b154b587160b7ca5a55f18b2e121aaf7c1ed15610d1e1a3850e84cb08341078264908f19241a38846abb30834aec55ed82aa089c02355ebabd623fc4e282bd1349) (ReplayFast.packedGroup 6 0x117a4fac9f51c510c861908855063a0e441068d830c3237a46b5838f070a0e2c31d86390696363c1588c551b0d37a66eb8d791ad61da43b387650bfa37a46c78df91afe380628387529bf318dc02e87670eca1d4c95687549bd335ac4fac38507161cec18f834b13e9375e3b48767080a553a386c4050e19333e9099242999718f413348559c960e4413383911ade2154726843f1c4a083430c8ccb0c72333a665ce250ed21d9c2fe8ccb199f4bfc72c4ccb912a315e3338a24912b1da43b286df053a215a42ac7690ece083420283211caa1864aa743218722193c133431d87160e141a48391071e15842b382671b8a2254311865d0c7218f415885190642397c7218e091d8a0c7441c43219dbe0e141c5834918ae0c841c78385056238b462a8e8a86430e3c1c282b10eca21546f88e3f064213b462e8ccf0d6e332a42ac517063e208442a96471072381262bc38f070a0ac41c583491c4a37cc7268e59064613b462b4cdb863e336a6c8ce7d087e364266dc7630eca32f466c8a1f8f5a336a44ac20d07160e141a4839104ce18646e287690ece17f4133840507160e141a48895143e27a46eb8de79b1e3a3421f8e7a9baf27d418f83231be527a66b58e2d087e38a244ac40507160e141a4837d0872199c44a8dcf07e6375c7238df11c860f9c19089e89baf3aa46e8c31f13e9373e1be83850ec61d946e4c3f10fa522567128df31c9a225472f4a1f8ac2159c202851907160e141a4876513d6287c515873d1cbe390c18e8e089aff37246bf8e83087e39ba6e4cdc91aea110c7314dc9887611246bc4dc58ece1d94a5c4db989aa1cba62bc2a118ad0e461c882571bfa063c72846038c0619425e9cbd316ea078c57b4bd383ca07bc54d4b33aba22ccc0f581e116e12cce5e981f7166510b61ad8d0487230e4421c8257049a0e141c58061085a105c1a58db90a0a45d48bf92889b730e446f38db39d26111c7334c719886320415d8d0498ab0c7c41cc2a118b910b66f3839108473a0421e8e668723095c126825b070a0e2c8b490f30846395471c88391c023154743839125be114c75d834b085a497262ac42304b645a412692d71c710e46211825b22d243cc12b8e55049a38e441c8e010ece1d941c88dc9053e01540d982350a2e188c18d8dd11d750e4612d824d04ae108c202916921e6395471c8769071e15ac1c88561070a1564106849b05623adc31882a1046e315418f870d1d75315675b8e711d5e15642b3861d0c3e3ad475c84d7097a1b8c37d8c7090730164448831d22a23a1c11a8c551d6d108e8b4919321e6095c2118dc50c56407c41c8dfd00b24c6c8a88db91cb2394c90b849b1c9920e680f862b1b9e37cc6d988391c120c7c45082371bf20a8424d8e0490734b7c41c8df89b9f18ac98d923d1cbe4b7c41c8e4c9b8b09342119169232637c46e2933b1c5a016c2104dc5884609346f882571c4a37142b0838508a6590a6e2c1971c69108e211862b1bd1108e12b916921e61d9c3b28dc51bd2407c8fe831b1b9e108c3238dd18a1a1d72211d19321e645448fe831b1ba21d9c3b284230eba190441c8e8a88471384283842303523a0a6e8c7670eca3964320875d09c214342118e4c9b9f45a4879915104ae373c6dc8e5909364b5c7264dcfa2d243cc8a891930a2e3744762849b10723a326e2c25b049a095c8b48e3b113a21dc87987690ad61d9c1c885610ab21d9410680011bae4654202864725be143420b870d0eba187c18d8dc51c6a38a49318e409b8b407c11b82a1250637146dd92631b9d4a0eacb8ea0a32b09347594de9849a38c26ebc24d04ae45a48c98de925060e2c1c2834b06fa0fc41f292cd1c5a066c6eb8d9d09c24652966c05d1d1a0c7c65e52839c9a01747124eb39c6201747404de9849a095c6f48eb31c6148ee2e592029d67394418f8ea89bd309348b490f31bd238c480f8dc09bd30e2c1c2824d04ae0d2c8b490f31bd208dc7594de987160e141268257069637a4759ce2522ea06a471a4de9849a095c150838b070a0d2c8ba8567250648ec24d8d9d1d6639dc4588de8a507093412b838b070a0d2c661517588a614147cb5169849a095c44d8e3b1bcf096c74c4c55853e126c6e442d5854219ac16a442d9c720c7c1c783850c860ac475b82a118aa10b42298c571d5e139c0d18e011b3a379a71dd283080a1da43b3820d1c7617f43118643259a45a473b4e3b8c3a187cb25862b1c7639043749174ac9718049218ebca507595c941829d2c96215c7405283a506394299dc6290c5638b2941c7690eca4a0c320933b0dbd4a0eb258ea9063e4d1c30292831cc5592e716964b1c51595e8b48ea0acab18143018e78a1eb18dc0d990f500ad55761d6955caca709fc10d565182224c4279fc27f1e7d520613f948100ad593e10d9481a9020b5ab26d64d163a1a14582564d8d061a04584564b8c0a10f4915564987560712322c6390c8a098ab23c05b09da1092924c58f24921372b22c589192d590e3c48afeac8316bcb17c3d10f1145662359158a333184c8cc51a9ac5e428a168c05d054245448d482d0ac5f42d420d962eac7f01746c0563d80be0222b1bc04f00f1470631b91c0ac63413421d9046ac5f422421d90a2a24300e4890561d85da4212b06c2f31f4957b682c83e9218d578e1d595a4abaf15942ab84d69a47))))) (q (q (q (ReplayFast.packedGroup 6 0x472a0e3c597038d370e942867f11aa218c23d4a638b221372518c7d723ad28063b181b50b3243fa4d9cdc3232d25462fa85e70026008451889511cf606fc50080d70d5e3d840fc8a630d0a26ca73dd1031cad254651885f50bce39ec4b089510d5e24c43428fcc9cf728040fc8f34946328c40fc894492a3395c500958f1cf625428b6c8b303ee25e2500ce5703f207dcac78a00a2072544101820511d637ec49f4f359366004c0108a3101ae029c79a4e7b840a24fa6decead21fe06d40db85cf1cad29161028a0a936f45b42e14969880e50d2377c6ef220639ec2e848b5923a07ec4ad48b383d636f2377d1030bde179c33491a90b56440c32785f50bce101400d8013080e00848c2845b094239c42e8858b0b1a162435987a70d4e034452281070dba22cc4b486ef232a248a459c25b05291bbe4d788b3116a233446d91990dde26da8ccc8ef1a3e249a45ace4f27fe24c2459c8b3116a236c4678a431a3e571a522c013230a162401091a90b1a03442fa85e70b161a9c2e885ab19b639c4202845b220617bc2fc91390dbe1cbc3e3879904b60a548cc89af148946668cc89229d7f286c51085f50bce101c2048a290d4e19fc74d8e090ade3afc51551a9a20617bc2f384050cd2468e043845a9ebf162c3b1840708123d7a8d0c01b0026474c019519992c207ec508519592c2078c4cc51778f8e17428bac1b50b1a38228b4ce9b21fd290e52193ff1381447e41786a8948b101484d90ad2b86291275fc7a91d7d3d7e0db8f5e946b19fcae149b7931a078c4aa49af935e28d434289b6935f19fc34089aea2070b442028459144941e62d485109d8b45141314eb585a2289272cc3d1268138161d4938a8a2f0f3c8d142d185a2101470285170876111c84c4e0585a2381412e8405035258c2729c58d0b991a6630696528a2f101483a844120fd0b4670284051d8a3ad412a825d20aa0b4481885171ca646a41f386989ca71b8475a86f50dee42bc3f7908c8d33282c7028ec51d6a09741fc45179d8a396475a42d19d8a3ad421c85ef0bce19a47628517215a381475a8255206e18dc02e825b000e00e4309825d20aa101400985f900421b8437b86f1235242bc1f382a122a20b4470b881b04f609f408491551ea24ca410e80d321620ba434c95408a2f3b147028eb504aa40dc02e825d20aa096c00384390bde17e483b880d21e645444508517215e0c6c8598e530d961d5283bc27f00ad3f5e13f90f49ebf16bc2b74f15853a556272bd62d1cad3c2eb1390e89d8b101484b4ebb87524b0a75bc27d1ebd3ad683e843d21551c6640988bd0e313ac683b8443089a112483c4eaf8b6615ba741c43b08823c2a702ce051d053a3e01c91989d17101420493069d13111c78a4e87922e248c34088f49d073c64202907d087e425a522c4050812143c52290c49cfb0f6c8764e7b8dea39c273bc58928b539c62d58eb09cdf16ac2b74e598872394e2f785e70cd1381670284051ca5395622594d09ca73c1c21d8f109c0b11247024e47875e0884a4d91029c870b6c1d793da9c7f16149e78e4e9c771014a3c4e398b8e171487f4e35880a101c2dc80f5094138b6365849e9c131d942d690fe9c0b101422190749bf3130420c4de98dca36026f3ce891ea10cc619892ca8ce319b433882b49bc717842f586aa846f0c7c15082369ba30f94b2846538c0e194a6ddc3ab26fd36461d186810aee1dca6c1c3ab1c9135fe308827d1b264c7266dc5870b95262699b8988999f19b4aaf86a6998700e49344c578b16557262ad2171be52a5e2b08559247524260278320914715ac2b091a0902f19fc3408c308c931bd4b0c461f8182056a19cc7670eca192419c875487e7248c33f8908872335f421f8e668457013c37181191b0108a68b795d315e607dc54b420b8416470a017c391005e093c1148e671d32112c6be4229902e3a04106802f112a08a4115861f0c3a01c473383f30496093c4518e51032637f2451ce991d4a3a7445186e91bc6195c88f8fd6914710142ac8567025e009c9768561070a141490d80fb21d922563b48767080a543240bc3911afa00bc1278e99005e092c72880512366225473c81ab033e064c7378ddd1bea135440b4895888a18a40288cce805f00bc7184855808a4cd218ec7670eca0c723c0c70b024d00be01783f3872235f218ec6470a061d4a017c3f310aa00bc222804f24c100be42a882124aa0fcc18e88952caa00bc2258e66805f399c027802f00f23a043c0810f11463a8242ac04f07e62154222901f22a227a67508e811147126c6e04855863a1d9c3b1885507e627a4451925518aa013c1f9889b22a2407c73b8dbb09364b5c7314c55805e0464b1b49e9acaa4d1a44ac7670ec6215618495a687e70c7412c8e9886431b8c6c0431d863a0e44133431d90aa0e441be838507160c7432e863b0cbe0d2c1908dcf07e6330c1ad8cdc88bf50c466e4321841a18646eb838b070a0d2c1be89e91bce373c1f98cdb1b223a3a18ec20d0c32375c1908855063a0e443b487670bfa3a0422f843f18aa22541c583850696374462b876514fe1d8c53c8a6d0f52373c72348959c862894333889525fe3b1262ac45f087e1d9c3b287530eaa1384283831b13ea06ac71a49f5a2ee470222fc7670eca38a431b89f51cf61d4c3aa84e10a0e0c6c6bf88a124ee) (ReplayFast.packedGroup 6 0x2622089c2a7019a17d42f386a90226276435580df080e0b9c52e85630912030cb1c456381be0a9c06685f50bce1aa408989d905ce4f2452e42e7a8460a9a06fc0cd054e17d42f3859b01be565435441138bea179c2ca86aa81bf0a9c2cd83d3225a158c06f8a5d022637ec2cd80cd05ce255447a90c681bf166c06f8563019a17d42f38025002600840ac93a30d52325c2c480d712fd044e06f8563019a0a9c2fa85e71356250468981130d55250637782a70ac6166c06680df135629741e989411a2216ec6f08e7b0f1126aea95961314ba38b4009802502b217d42f386a913b216244bfc9271eaa3eec0df895a8b3725fc06682a70f821d942b180df0f361f1c51485f50bce1aa42cd892722d125fe6fd82a70f8e29742b1962c91eb23d40f389310d02258247ac96d0d02266206fc563054e037c3e388f51bf6395a47ac0cd14ba29b44bf88f503fa24c24bfc2cb1239249e4d78a71137e1a0c51f40df924e0a9c3b286ef01be298c2c892052815044ea95914c81bf249c2b180cd054e1bbc2fa85ef0bce101400d80130d52037ca95897f2c2629742c385371d7e38240448669167a3a6c6b481131d0d25fe203916081bf03342fa85e70d52158c6fd80df0b0e395a06fc0cd124e0a9c3b290ff080e4e3406f946f1471249e2db82a68ac70a9c01085f5019a1d940da83d30756158c1c986dd04f122ce10189228ac70a9c1e980250bf2568c50d42e78ac622cc53840cd854e0b9c8ba8a5d0b6e1d942f380cd07a626ac2fa8a010d4e243c48bc20312390bf61b382fd232d243e0608127052a095c50d490d933207c449148b38f6a29b2066c2a705ce45d44cf8a5d238622cc06649039d0a1354a1040cda11203342fa85e70b6e38b450080c10d4e3d748638475147122ce15382e722ea267c37785bb13b20f7c2c9878907eb505c6f042e785ce38d41fa4655ab460e4a1fac3f51cad158e3da8a7887eb0b9c1538e35276a0fce459916d12590b9e53682a70dde158c17387c707a60ea41fa87c70b6e0f4c3d08e7b2c8238b2173c95b0b6e1d942fa85e70caa0b9c71c8e090b121a9c71683df1bc21e2473d890303f60fccaf6490383ea240a475c1fd03fe240a2b1c95b14ba07f448e42fb91d6080449f42e78b163822153ca6d054e17bc2fa86df053a179c202840705ce16ac2c48e77094219e4156800921fe1d8c354827b005e10147188eb31cce3a0400386370072184c6b942e785ce0a9c2f785f50dbe249c52e8109128207c406682cb12d90b9e15385ef0bea1b7c48e8927080a101c07b92db094212242d580c31cad0a9e2f785f50dbe249c14e86ef080a101c17382fb0b56128415682a701ee158c486843914da24742f385f50d4e29e4202890f0cfe426c42b903a921f07a44bf490d944a006c0098089149d158e2f385ef0cd214dc29a84570ac6004c01080d311fb566c48e4563a34217d42f386a70026158c8ea93e92b36245c491890f11fa24341f984c68ac716341da90ff093b00bc14942fb94ba17bc2fa86df124e0bec19683cf226658b2196d25114b90bee3e882e78bea17bc71d85ab0b62154c36f89270dde0b9c17d832d272a2622196c5f50bde38ec2d582e70dbe127419681250fae145c1288822865b38ec2d586ef0aa616c417382fb093a004c01080d702450bee2fa85e707724ea4a1086ab22ca1e2a173c5ef0bea1b7c71d85530b56297424e85630ec6249c01285f9004228841dc942126b609bc75a87d7079e208c196839305f60b9a75ad3ad279138ee3b185ef0bea1b7c20284070942280407b91a121fe162c5108a5c94c7101c204882509a2298a2bcc5790ec62722521c8891116236c46795c71a3e290c5424a35805e0e3c1be8292933f1e6c50087d8819b101c2cb80cd0911249e20284070b7204142504905924e07c44cf46ef8bea17bc48286df1d6a44e43778a5d080a116c04388ee945317d42f384072a56122424585958b2a1aa2510c5f50bde1b7c89c8940920b1bbc52e8905143b07b44c94941928223ac0f8892c9283079c71d49058dde29743b285bb120a26ac71a9612920b24141ef86ef14ba101422d845904ba021c4a0962114370eac1f8494193b20f7c3778a5d004a004c2fc95d31a2243a42cd81572a82136a482c6ef14ba0b4457f85bb13b2250448282d1143628842fa85e71402164c8e58a290d4e28d450e494185a22bfc2dd86ef14ba1d944d58905928207f49788904a387282c3dd8a6ca3370f4c3e0912c9cd7067c7c74a5181e6406a2bcc5710af206d487f498d82fa29440b38f6a91df07b410188ee92ab26340f389549c7707f44774e2d8b6e101400d84070042466c24f4a4f880a293ca24843d088b11147834a4f880a41d472a909894574bc447549eb8f7a51fa4ecc1b7238527262bb8575147d26ae0da859721fd251620284070b6e38b22bcc5790aea25124bdc523149d0c163e58e850e26500434d83fb0b320ee42f385f9004250846dd8e6b027a38441fc958525860eec1e6835529e60c141688e3b1356272451589eb13b225ec1cd826d0ec20b640d89348a397179c2fc87311d861cba7b0cdb127523d828e1c76529e947061db869b0f0946ce1db939c92d316544b451a9880e165c0618488a3331f2c8cac69b2815440e1b383f89ec31aaca004f35877207323adc3610eb539ee012801b0676)) (q (ReplayFast.packedGroup 6 0x227414e861b1b4e3a9419cd1a70671228e451802f071e15ac1be85590ec6122470948a391460e3c1c28935126200ec98f49358ec61d9449a8d2891470194451493580761da42b087630eca1b7c667864324720314b1e493184a20aba491ce671d3a24c449186270c560ce675483391c6124c618e8e989247182c2ac856b090e00bc1c7837d05261ba4491843d0896001c06e8d7d0072221c406881121e6229c49884751b4a494c6e081b304a238c2498c0dd0d0e09444f481b31c61248e0178923000d24b625d873292471ba4305803904fe4c621c8c9231a390c76129831c86a70a046cc431d9d5a1da41c783850eca0e441a9831c907309fc6c043538c7a126c37a82af0dbd0c7618e802f071e0df42b083850ab21d8c3b2892d05620a4c750802f000e38c474e827f05421b8c60389a112610c761c78385063a0974158838b070a20ec1a988391be206346b54839926a20e40c68d8e926b20ec6fe4839907206346c34839864620e2498c6631bad192613f832087233ab4324825d1d021da42b585610eca127c31c86df072244e457f492d8dee172c3e8492789ba14fa491c03910ee4554661871704390d263b383850eca0e2c1a583490c76380234ec02f0ece0df43b1838b0c2e1a74aa0491d807a463a48bc13322020dd40e4490f836e1634460926f0f1124366d4850d09452416256853109ad23f600982970526023c8a448f587a65462477c38706f20c3a45ac7630eca1f4a459c0130166579a40cc0130176451a3f6d18d1da6061477045f5ab8a17d23cdc0130c3a523a3adc0130fda00ca38dc00f247d1bbe69b87b319cd17e68568f5108ea41f22facced0a4233d2009c01314ba287471a89168bdf21ac43045e78b1a50aa2edc5ad0f3d16563e98c968af315642b085ce8ac70e940e0449d8b760cb2168c3cd05a110261b0915e880f167c8d54405879e445a1f9d0db0542410a19dc0c105210cb63e08818860b1eac9ff42d186c24c9a153c32f0725037e07b82b281bb00bc066c27f000d00861c7849c8027004c738401ba23e1a9a009c0cd0036297406e858d1796006c52e80dd0b1a0a9c00987a70b9d004e00d8a5d01ba45d40108a190b1a06d415390ff005e0e3c1be80df019a1acc16886f300260a4c73b8979135227e468f910f27fd0b4600d8a5d01ba16341538dbc8043006c52e80dd0b1a06d415390ff05a2325c009c01b14ba03742c6837d039638d4017838f019a004c01086f3052639dc06942d183d6264a153c01b0b562972089c57d0956050c95e40df94f2006c52e80dd0b56280206ec01b14ba03742c480cd1cee1bcc64b40dd92b6044c06e801b14ba03343e7955b07a2037a089c11301ba17d42f380130042035c35782a7019a006c52e87cf07f21c0412e88fc854f033400d8a5d0f9e049c1fc81bf84ba1c02089c0cd0036297406e87cf2745037650588b51c6a256c0f28992804b0f941f59060803706fcb1080dd065a167c08980cd128a1acc2f78025003617e415383d1067616e42bc878905a2286c1b2875503023a2c28d85c31112236c3ca83c9078e270a168c1bf2c250a9e0df88ee81bb06fc08980cd0036004c01082d101ba0344153871b020e483448e40dd85a20cb43d581bf019a1014012801b080e0084182892313320cec08389d3094203742d8898c86771b3c06642d187a20cb43d581bf019a384445941bf9c6a03341688945037e0334168833b0b7a0c1472b433b928a158a168c2d11c6a4942168c1130eb62724196859f019a1acc20280250036102419d8e350dde238c44185c305a2146c4bd962308b205ec37a88030b290cee1f980cd02261d6c196859f128a1acc1e78dbb0dea1bcc48785db01e60cea2edc9c9080a290c2e185db05a10cee1d591c7079e009400d81d71cb2060419d90ea8eb71d6c47a82050f3523d63ad80cd2c5a23ae1e88e108f3707e449f475b819a0c1452246ef9a3e49b43ca42d18b862bfc28d82d08d3b36e41874605a0ae411c21e904c8b370e9c3ad45958b7a009400983cd1c220fdc1d5815712a1163e1d493892ab5158e50587b314fd0fd630280392645044e20381132be2584c1f9ce352c590b9e0798e7c82270b9c066896902260cb6066894514fd0b9e17381f9019a1a7433c8969128a1acc19691a9120a24341f988df119e15dc3b983a303da25b21f9c59f019a1acc68f879507921b3c4b8432d92ce2584498892d0aee0e8c17dd5511a3d0b9e71a81f9019a1bcc34e867912d22514173958505f60cb454287b914310cb63d987ab14210bee06689690cf21a740fc82e70de6561419682fb1246081c50842fb8aee0bec3b9432d819a25a433c869d03f20b9c3799585128a233446d832d1382286415d929913a90cb606686b30b3e1e541e083c90d9e271a17dc399074626a2173c0cd128a1acc4b389611262167c3d5857707461b3c3b98935119a0f249e042a7928a06fe53f81138f5629e206fc1e11325033615380df019a0cb48ba83f2819b0a9c1ef89d905ce044c06f80cd0dde004c01083f522ea380c2c38f5f0b120344a7289271eaa3eec0df82fa87eb0f7c2dd878913b206dc3b2840714ba0fd48e18593104a298c2c7895085cf044c06f80cd054e1bbc3cd82e70b8e29744cf89890ac624fc97888ea8ac707fc1038a2a85cf1d944ec90ff036a3a6ca2d89270f7e) (q (ReplayFast.packedGroup 6 0x29462d78992877f0f041df8cd714a2316a527c0f523a129161ed80f303ad290e1ed89d8947f0f3c8744a3982c21e82515c0e7002528a61d5858d1dc628440e44a258b72288687694cd109128763a5874506912866a58800f231d2846b2089c31c55282e1e8957e9403109cb11479b84de0abc883879b052127e62d687c707a61e824f4c5b30f3d27662d7913500261e224eac3b30f0d274e2d6858b0f4205843d146d18dae1b441a449c9805a013c89f91fc85170a141458392938f4ca4382880d117e1d0a4e1c08f0082004a4e0d0ed137f0dd40e549af80be046c12446418b1616bc1dc81c91dc6518c89a8789011e004a0b0c641224e19b40b049ab8cda190c1a449a98782168c9c084f6933f032424449998956167427745d78b52175a4c9c5890b9d08de31682368027004c877498d8026360a4c4c013259d25fe009961092f7004ca83497980264c2a4b8c01329ad25b600995f892d3004ca394967802657024b0c01326d1256e0098d5492ab004c9d74951802656ca4a2c0132a2125060099574927f004ca6e492d8026545a36cc0130db122c6009935c9137004c9d348958026496243dc013298903f600980fc909f004c91140f9802603e21b8c01306e1039600980e48e8f004c3a3484980263922422c0131b6d1ca6009948e8d87004c9f7468b80261b0a32bc01328c1193e00994588c4b004c34546078026515a301c0132281180600993d68bfb004c70c452f80264be2240c013239d117e00987288723004c2404161802605821a4c0130bf9009e00980268657189c30142d385a624fa177ca9115da07d45b442d38a5e0e4422f8ead05a60d2419582ef0ed215ac2b087650c4a538c37984a10c0e369401780071d023a7499f862922ae1802312c2ef2c31181e01d932087233ab4169834907220caa22fc45f0a5f0d2432782d3109d117e75682d306560d24017837d070a0e2c031839107e2480c2978249061e08f422f8e508a5f4dcc57f43918c9e0bbc1c844bf8afa4af2177c4bf0026192c73a807107160e1492e8503069a08ec3278607041e14bc017837d062221f41c7856b0ece15842ac856704d20ad46e780f70d164fbc124925305de453c8fb8ae08c0f083c44a861b097e14be37d8dce897f0e2c73a8503070a192c92e834d04761b3c6e7432b9d26004c4a2893f041e0d241698561070a14bc31286070656392c73186292456227444d91552326460490b81ab1bba37d46ba803d00da04bc013933f108a367a195c4bf1c9a18a4303832b245622c46b7889d1136376432b919318a912fe9af84bf10920cac74048498c0e1d8c6bc8d8b237648ac174889d10ee24b466144bf8c0e1d9c2b087650ace21ec25f889d29163f5474644bf897e21246ef487b897e4d7c30385590ec6159c8dd922b05d2227442489231bd521262b083852c86195e097803d1b45189601781a91c1d14be297802f000d14be1698e510692193c169802f04d20d2449f820f112a17fc4a282d31d5a0df41c287630eca25444a080390a5e08748aa889d1092195a297c349128a0b4c49f820f112a193c4a889411cea3ab401782e90a5e188443d86571a36227437991551d824a249b08625260636ba43dc37d070a1d8c3b288498dc23722297c03909c217fc3b187650e6612ec934884910ee21ec44e852f0cae16f437087d0928300bc1c7837d1cf2186c4a0827f052630a24a8c02f06fa0e2c38982ed0622326a4a2cdb30691250630d8e72927f0b4c01783490c9e0982491c4d90e651a7634e8923181a19fc60849238d0a1a0464f469d994630543418cb286933a641698ead0ed21d9c1a48dcf00265764a6043499d320b4c756802f06fa0e141c583f106920c4434e8a9686933ab41698e99070a0df41f8856b0ac20d2449188b510761bd424f43538c2a1a9a1a4cead05a60d241c2837d07e222d437b85590ad6121c37a85610f12127c017838f06fa3ab445a86f705261bd42b5863d00ca0c4c929831d181607ac5d04349870a0df41f8802f071e15ac3b385590ec61d94174954105de00f44918255116a1f541a486f50dee37141588293090e0d4c00a801702ae01ec9ad435380260ba41778255069224d4370803d005e1da43b3837d0ab2022432e8663021217f401181570396046c003893f1be6389472f832306a6317249fc2ed1c0e390476483e500b218d41a98e16926b00f4030812f030222b40ae4923870a0df41f88a9685df00bc4918e0f1c420bbc6ea49239cb60bb41798dd891471854443c6f70d51213e0178268908b023c6e34423811200f40e6439188463a621a9c56b0ac215642b3829f1b95037606e8e9c863b00bc18e83531c390c7613f827d1b550b4e18e82d31d310ce63798d2885a7248c756802f0ed21d8c0038e670c260ce475086250dca0b4c422884f07ea227423986af0c360e447524845805e001c19c8ea10dca18947338423089635f40328845267e369401d808902364a22422c02f000e184ca3842d38dca00bc0038e6700720e3c1be827b0522221c4089155105222744278423089635f401d806504a20224718810905420b4a19cce67005e001c3b487630eca1bcc4518d7d089624d413d86ad1a52547c239829d1d4a461c422887721e622746d38338926b112c379802f000e00e43b487630eca1fcc4438473101a455466786a721e6) (ReplayFast.packedGroup 6 0x1f2c1fd83ad0b3246549ad49cb936227344f08203079e17dc2f885e90bf6272c1628a5293b70f3c5b449cd934a26c494389a503e307f40f88928936308044d849b58a6a46124d8c9b10f9a281a4d8c9b11d0a162c0088023140e4dec1fc927d259126c64ab81fb03c6281c4c789a5836e1d8c5a246cd87ba1b324d1d4cf25651d2e3a58a7a93434814b01497381ea43da4aec1e5131d251e3e18dda925f16b4a13491581ea405247fc1f712ad23c629a85d09147336c2c39376910f0b649e248358f6629ea3d1c9b10576272a366c6cd056103ce107821107b603ca3cdc7b90f662a0239cc7bf1d0917762f885e9041e004400c820d011219a4131448794fe251c4ee44558b323cd2192c325150a23c41648914864b23fc50182cb1349041e08389a1138a0b244e64107820e269416189b4820f0aec15f8a02819f0c941b3820d019e0dd41928213061e0c441e885e90bf6041c3978153037f06fc4c743f594ea1ce452c41bf83c2255a083d5d9064a177406783750426083418883cf07a60f442fb85f10bd2006400f94050dbe19a40df8455020e128a192c0cf079a27c406783cf139e121c3cd85a707ea1d7c06783bb13c626e416c81b106e6202c41a816506b20c9414f81d28f37033c1e98a7a8d531ea48d54487890e033a1fac0cf07ea121e1e8898e87eb0fd4a088a7487eb07b452c431d8a6e4b22067c0cf0ec629d4067876321d217a42fd873113720df41fb87650d521f4437083f5126e29643d385590ace0e8c2bb8a7b0b3e0c7433c877311ae135c441851b0b850c7606789b90d5229642b585590022007c18e848701a607b46fd898e87eb1e9c16984390ec617dc107820d1c42390413f8ebd2bca228c2398eb91cf218ac1fa47398f5629ea354c0cf06fa0fdc4dc90e90bd2033c3b1856b0ab217dc3d387cf05a61aa439c848713b51ce62f485fb0ec61cc42b085591d7a1ce449b45dd86ce558a0dfc5f1265e0d9c04395d8819f033c4f08011003e00641088213075a0e4c01980d7001219e42b695f2819f17a42fd88870f36268c4dc85dd074e0eac1f7873114760f8c008820d003e06fc4b980cf02360974008801f041a25cc06781090cf2083c3808c110f4604fc4978952837f19e449b895d0d0206fc534495d92ba28cc2c381e1132a16bc2e745dd910e19e400882110032084c00f83930ab606d42b685dd006528ee008802302ad268e4dc89a307e128ce4ae81f914bd276e4ed8a6f0d0628ea4edc6850d0228ca4d1c887075629d43408a69226e30324b9c28104fe3d0a3cdc88712e6268c1d583a70bd2004401185fb041a4734398879b1372276c13f8f9c93b709fc0cc8ef48f370f8c10689db148e1e6c106827f03323bca523cf9b1db61834375827f023200b4b2749db8eda29d24d1c3f712e708441098973072625cc1f881b5036e004400c802306ca47340bd8d64926f29d452389e2910f00248848887126e25ce1f795d8926f0eac4ab83a7126e008c1d5801102ae25cc4f189b913465914af249a3827e004400f8c1504fa31524b9c0230022055c2fb85e9041a007c0f08bcb12e6268c52886af01ae276c0538f409797083409f8f99182a5792079c0f3055d24de1d58c0c910f00248848bcb07560e9c443825d126d303652c81f912ad24de0049109074e0eac5e5888707de24641f1801100464734606893703c237ec4b94c0d8bd217dc10689b9181a255c60a813f0d5e3e62606c5f70bd2004400f8c0d05e609f44ab8c150d5e315606b8f32982b07840fc898f14a22962606c5e90bf61cc4107827d1eb2046c6068c119fa63f247d18f670dda4c42606c13f12ad221e443891893bf403413e8f48910f0fe42fb85e90022008c2fd820d181a558c443954102ae41ac8068fa90f360bcc13e89371e9207840fc811b12e638ac4ef4c0daac60fe42fb85e90bf6221caa085f10bd20044011820d02ae066c6068c11126e115c0fc8669226e277a608c1a91f89291e38b8a46981b3ea47e582ed1f312f2e004910907562f2c008801f0212033c2fb85e9022e303435495e50dc211ccacd8c110de23d4c10781171e8a18ac10680070212004400c808908720fd47a54c11841e045c7a2821105623d5c15089cb03fa24ca5e5c011003e04240678bcb181b045c7aa4bcb8bee17a435495e50f9e59125b4c21104260ea4b01920507252d161e883ad221125364a6820503f224ea4a6c94d03ee27f259ec19b1da1069e59e819d034e06a47694b3d967a3bf40cd8ed6967b06940cc8fa6952f2a5c59e818d03323e3a59eca971dae06147734a97833a069c0c88ed080570ea40088211041a007c0159602928f04fc4a34a918bee17a441783b50d4e580a542c2c7059a26d2497c95d0d0224ba193c73d064d29fe0a08143126d29e676a8fb5087e3eba4f2c9e503ca07bc47349e59276078c47f49e1836a1d8c1dc91088f47279434089e08f37268c09f892e8e971eb453a432785b20c9a33bc6890e961e8c2a9855f224e0de433b474b86ea0e0489385570ced0ad63a589e8822b0f5413782b5036a0ed41c982e105c61e6c05a80c7004d04360868ecf022a3cc2538c0a301422d12422d64d157e2b1433f8ac8871f3a0c78240f9856a547407c4021805e0e3c01082910de6211200ac01500160342536c3d12805298e3af857d0fb5297623c854d0989)))) (q (q (ReplayFast.packedGroup 6 0x1802079c0110bf9033e008852e8153004422f408d80220e4202cc0110691009e00880268057016495040218aa61e2200fc58d0b95004600880210056081450340118152033c0e78021005600444fe801f011a2654488401f8422083419d80f307e9004605480cf004200440158211041a0cec07981070b1a4b4c00f40238cce51d200fc74b037e03cc50382bb139d0066412853e80230084015858d019e16bc2e787a7037e09ec192820f00220064011820d003e03e445689b511a20224069960b04c503e6010802b0b1a033c2d785cf0f4e06fc13d83251182083c00882110032008c10681f10cce1bd4044853f04be3b0c1b483d701f257aa0f8c021019e00ac2c685af0b9e1e9c0df827b03e20c9446080a9041e004400c8023041a007c131808908a648cc46880d3041e537c9fe8339252d02a610980210152033c4f083db14060f7c01585f7037e0fcc1fac7a313f90fce1f982bb140d0fce10289c483e30c941fd95ea819f00840158a0703d6263a054c1f113c100ae01587a72b0a084410680cf067624640f4898e8057033c13d81be804323fc0108213019e281a010c8ff0bd200441088019004617ec1068021140e033c4c283a9005609ec149953d090a11cc054836506ce17740ab873108720fcc26d84dd225e14dc2ae81812c5e20aa1f9c5e90bf61cc4008802302ae083424389371f361fcc7d940a991fe281c067827b07f21e9c0df402191fe281c1078211041a033c1d482930152536406783a9015222644d280211d760834108829304f6158447f820f00220064011836506ce05ec0ab83ed12c60fd413186f1037e17a42fd87310be21d54107897507e61e3c7e7818520050fd606783a9015222644d283ed0bd217ec1b387310022008c0ab8ebb130a0424107825d02361bfc359895712ea30441fa848692eb24dc1fad02107e9255e06783a9041a0844149867914ea255c68f898e91330834067821107520a4c107838507ee1e9c37b89b08ac3083c1068899019e26141e889a50752563c2b08a35015253f437b811b04c51e6e2c3853e811b1e9c4ba879b1bb60232529d5bb1bb5280e2d79230932b0b1c0df49858422083495d80ce92eb25d44ca87b9130920d61d88db08bef281c41a8a58811b17dc2f885e90bf6280c5038a5f0f6e294a018c08d0061283606185970b7203d44e04a0394ca280c3da8a0c94cb1ee43dd8a6e8f371e6c532474b8e96281a540c5870a6e172253fc5772732403a50ac4ad0a62144a3cdc79b142a1eac5064a7b844a1b22534c23f2b250d0637f866d0e0108b61168968867b0d0419e839294a31ddc4d64a4785c2503a2f9c5f30d5528ee34c827f1b2528e6342952294670ee4b0f49bf83b2075c2a989be9457003c005818093e306e4300953893cb251443e49999f4e061c77e451d8a3a2662145c02f0515267e2cb899e806f00dc6fc49e388863a0a4eec3592a1d276e1ea93ea880f1ebc203431d8b0e0c724e9c04f22a119de3de86768baf14c42eb464193c219024e6c3a92a7d10261e68408920b161c482465b8b4e196a4e5c7b51b2126e6a668cc893431d8ca41499b836e52524bfd2fd2955226e2d8889a92e30ec44bf495d912a25c21c4c389296925061ec894092a71854ac1493b8c2a36d217cc02f05f124ce1e68bec878b0f14a5148f7879a3842473c5b3065b0eb41e9832c8a6712b42998a00865b1f0451c832c90af49fc515901a8d9b1efc4e941bf937206fc109c6cd042506fe0df89b9041e084442b88f706ea0ea41da93bf11cd23de47b89330422083414880c11276273a499c211041a0a4447b80c1140e080448c48f7913200860088023139e4dfc1e7802113b5215e0df89b915222574054895310ae24cc0fa88f690af2a4442b495392a6239a4aeca91041e08441ba83a911ce0abc07b8a9112a7519c4a948e791fe2712109c3b71342084a366c3b70d9906fe4dc88e712ba06fc503495393ca23fc4ba42138422084c0f8894c91cf0834108833b113206fe1d496030cf200244738953037e1bdc10882131396266c1c949cb841e08344d8d47505a506fe10682110752580c47389530676563c0df495791be233c727895692a7246414e811112a60f44abb8f870dee266e1f6956292a7083c4d283f70de63a841508e3091cf0ea44cd80a91522239c0fa891891cf239c01582c512a525761608918929b1d8cabe493b93b628d4107840500561bcc6dd4857853a083c0088211041a10144ed83a90a2e0b4c14891d5087211cc24d820f041a24ec42b8e0d0fe638a249dce150fe6398a494c3dd07250cee1da833a913323fc503420787a6477a054c5f70bd2084410682911132580a018c0310152086a0f8c375133607c42fb85e9040e4ea46d881070d560f5449d4207840e266c0f885f70be224a41ef80f328961b7c4ae4929933624a249dc94d127525762c5801900461f5c8c2892907ae293c07a81810a0a128a4a6d4ef06d124ee4d881f0840f0dd4103899b27462532494c93b12ba07ac494493b9ba624ea4d8c5f10bd2272a4cdc99b03e217c42f489b107da272eab195d9010e19a24d8c763134b2da4067499b934a0eb410381be92c7266c0f08962840f07c42fb85e91ec107c648c81f1140e26c41038a588d9b1a6cb0143fb841e084436641f19362042400f89a513960fec0f8928687f7) (q (ReplayFast.packedGroup 6 0x250c0d7876105ce02345118a4d1376168c0f089912c8229b40b18a770b0a270a1b7c7610b46270a173c94305ce37ec1b742e785ce2642227c98b1d7625aa173c1e105cd0dbe227891a85cf1b344ac844f12860b9c298851b07fa100c200858d1dee497c04d813d06de242c2bd84790bde13121b7c9431dee026c239870d07fa50549db94090f4e1f343e786ad210229ac1b7868313791b364ac8a371286113c23dc8311235113e4af8a370d9a250c17385310a360ff4200885b089e216442f886d12923bdc04d847908f6160433c8d13149521b61fe84010142160c23c485b92860b9c28d83fd080615ec42d886d098a04f49bd896512b1216e36682e70a36216c227495f85ce14c452481f512bd25962bf82e70a36263a4afc95912be250c2c4925f027a0b9c28d83fd12ca13243898c5714ed25964a182e70a360234436885b2c8a1f342278a2692bf250c2c4925f027a0b9c28d83fd080615f4262886d10b6113c36642e78b52007c173436f88020ff42c0847910c6100c6e1836f131226423edc09b08f10b9e17381f512b10b9e8fd89a10fb6257c4b2893d13ee285c75182e7141d25962d491fb0fb6257c8bb8a4112ca0b9c2e68a8285cf4f74173495f92be17443e787c714e5257e4d08a052796285a3edc7db128617443e78a6a9287268450447db8b5247ec3ed89a11402250c4af89f7230a17442c587a705ce283a2e6c58b0f9a17324afd1fb12be246c6fd94110ba225f44cb87a705cd257e3b085a712c6237c40583cb0b4e16a48c285d10aaa1e9c3c98d1f0e761acc289942f21ed250e4d08a010ec20ff42018401128623a449e8dfb282224ac4af85a70cfe4cc2500c1af036223a449e8dfb12551f6e2b885cd13421f6c3e6893d0b0627da3edc7db12be160c51e49c388060ffc4e149fda97e19a24f9d01b0936577a4f8c0e7020e071a4f2c7c90a8d27862d48a1493a3083c92349cf8f4e0b4c2b749bb8a4a29323d1c3b5100a02d40e480c70f4526a61fe8403201e1c5c8cf444f87fa0ffc03b844e934307ac0fb82011322256448d9373276e274415d89ba8aa31544262497380ca0222366c08d14450b9e33f82e689ef0f7436642e787fa100471f408d811a26444f084e1139e16bc173897309ee268452795b102c629f44e886b7135127864e789a113c216344f2853501ea21d24f2c1f7129527864da8a4c934b162c3e94973811a25cc4c844f7934a13dc4b9d2f1139d13de04684f7132121d6213900889ef278453e89cf149e058cad889a112e614d453b89f3149a168c27b88750f5a238c7194973939e293c0b180f52b6226844b990090d66109c4d4c40307fe27cc526873d135127865018a6a93b316341da8805109207224e7c91b040226824e2c555140126864d0891b134a37ec50449c392c621cc27749b191aa218c23f498f87fa100c4c749ab90e621a426249a1941207d44d049a5811a26424d0c08d1322266e3868958932b16bc2c685ce930b16940d8840308021484531898489ef100c1ff873d09ed26262d38a7c811b0784046498590e625ea490c58d27a1023604691850b1a25623edc5850b02250a39cc67f1c9d023629a851b07fa100c4c28869149a07ac49089890fb629f40468739127a15fc4c7c14109891ce604681eb07fa100c0de87390e26130c2bd81e913191f6e2d281eb10d206c41fe840308021d843ed81e903c215ec4c68c570e26132409e937b12b126364fb8901284a24f24c4c5371491248629a8537130a293428d85a503d6262452481b108061004531857b0afe283c51e895f106207a449049898b4a07ac43481b107fa100c4b1875f1496283c26281e1027a4dec4af49858a6a26142d28a4c930b21cc28d8a4d12f7100c1ff816709dd15162da93aa899313242a284ca86470c8c4e449758b6e525a4b8d50b12e21ee43d98d5c92e3542c68587ab1a1925b6137837705c20a4c8838043004d259e2c9810709b9258e20084030fb52576347805892b70d641ad8c9492af01ac80549558b161e2a4a8c6c325ca02624a2ccad1a7a1c5c6a849418082559c0ac493f8b5e15843c44791879a38dca19823d070e1cec3c882b0926f16e423585970692245c1c2837d0f12004c0e44917836a245c2b7492d8756282a48cc3b92c1d244627384e31fb923fe013815702ba02d4ad248fd876a072a473c0f5094522ce2d5929291633f747f284e31fc108d614f80550469226e179871d8e3a087244cc61b0cde0162008c0111449225600889f0865b0044196487b8022239a42bc01113c9213e0088856909300444e14819802226aa368c0110da11fce0088a1c82c300440b047a38022290a3c7c01113b11b3600886cc8e9700445084115802204523a3c01114411c360088a288db3004447e46c380222062345c0111165004e00880128caf00444c6464f80222622312c01112e1181e008897a8c0700444ae4601802225b22fec01112cd17ee008895a8bef00444aa45f1802226822f4c01112a11776008870c8ac300444a2455d80222502297c011127d121e008892c890b004436c445f802222c21fdc01111350fd6008889487e7004443d43918022266a07ec01101f90d26008884e867300443a3432580222122109c0110d850846008868a841f004432b420d8022193a0f8c0110c4906fe0088606820f004430140f98022) (ReplayFast.packedGroup 6 0x2e340fa8b1290cf1f1cb22484f909e2fbc0f48b1290c30f643e1943890bb0ec4366484f909e1c3467c485b876a004242cc47129c1213e6a18203162520f60b28ccc8d9b163477181c9008219de1eb893f011e44d2327d421109244722bbc21312d9157e1e68365143515162cc91988a5b1f2c264d4f307f10dbe2c48e0a83ff0f443b185b9125a246487641fd8f9e36ea0f3c3d90e9e113a046c08d06de07f40ff81e7141226446fd891a88f303b487640c98d7e19da046c08d0192296a22fc7d923ad113e2db855e885f0f442da86cd1cb1077e2da820f03bd06be4d18da8819306bc4ac40b7816e032401343858c2e185451943058b2605d4083945e835f06bc41e83850b26146c92f852d0a46288c526830510b510061ef884e870b14a452443058b6a12b40a58151060a46f41078027085e1512182c5b5095a164c0da81d921da27041078385202d07ce07d8936835f06bc4ac81f306de0c1442c43fd876a4e92182ca4d107a1eac0f6859f04060c1447685b507a239641cc8789121605bc26488fb07fa053c1a443fd8b6a0f44a6683991216132447d845f120e15dc23c43058aee0ff42008831089e592404d80c101760c12227c8310aee0ff4200844f013601040608305815e193c4be896b0d0a26c4182444fa246164c2cf8dfb089e260242cc1af149a0dbc4ac885914ee1e8442dc1ed132121661b7883d840a28223edc1b5262a51143e2c471020d1ac62da85ee83e707cc1b745a18b3244ba2c2c74f0d6252620f9c9590b0a168453b8a7d03e60b9c4c841f38b3221ec0f98a088f4316d472c83d1223a5084366c8490f111ac624985188bdf166407a81d91382518c057820e8b4306bc526432d8b320cb22c2ca7d06de15dc3af8585036216840f989631116170c3da8a6b0b7e28222c2c58513224bc448d45bf87a61f14899458584060dba2b9d4cb0691157e3d087a50d961f622a8c4b502de052492b453b89fa14143c4432d8b6e0cb223cc3fd0802170c442888b11e6217c1da941d08f114764df80ed81da039c01344c98afa26a2201c3ff07ae164c0eb90ed02da157c36189510a3d0ffe076944e835f100c0b381af125605a449c83d7293d06be201816902ce0dbc0d783ff040a058c4bb89e707ae4c121ffc1671322058c92d83ff0cae29221ffc06b00be06341fe83ff1e09100e1b781ed12b213243d384032b0a2642277c7a72b09100e264836f12b207b41ff84030b3a13bc439885f040608142df89770a3a283c3d585ef142d14761fe8401223a1f6c4c644c9835e0dbc4ac81ed07fe100c2ce84ef10e6233c42f8203040a132450487630a3a20c449688ec8a3b0ffc201859d09de1f8c470851d145a25f4483911d284202bc08382e701da513c29d451da23a026ca1083b90b320ffc201859d09de21cc42f84e1011a0ff4200857508fe19e43c591651cda39a44e144c987fa10042648981132e25dc47685930aee20c4ada912312fa25ac04d868508fd132626489fb141e240476185772b6a275c4d3839f27fe1dcc4fb86791b62030c28e837527a643b2264c4c91bf6242a29dca411c6627b228fc1071195147607689f089930eac1e8801087330eac1e88746835f02340d7851d130e253c1cc84bb09c20ff428f853b0aa23c24264857b0afa28bc53083b91b6215cc4898feb040205a40c789ff13de0d94824455189c212ec2a845738772508435888430ac2367229dc08d07fa0ffc7348e611ae2114c29d451f811a06bc28e8987129e0e6428f857b0afa28bc5308763011a50944898201125a27fa28fc5a307fa100c1ff818d033226ac277451d873212ec270808d07fa0ffc28f8e691cc214ec2298d710ae60ff420183ff031a06644d5851c8aa3023429e451f8ae613262d1876107fa100c36689c310ce132223dc3d10042497a227c57307fa100c88e9649132e04f43d584c52522170a1ccc1af011a0ff42008399130e24ac4ce82030b3a08142b988ed12ee20c44be847b08f211dc04d911d132e1a1433f844e88f70ff420183ff10ba2184438886b0a3d0e66046847b0732299c10182050aa10e6604685850732253c102893c87334a040b183ff0806378439d84f310e6233c434808d07fa53a42f78ddb13fe29848eb8a550afa0e6448987b7098a4a14517813d038d17be1018205107916161b782032b0a4bc4474447b86de080c102847b0aa324946fd8a168a3f13bc264c185098911ee2b9859d0f4e0ffc94081630a3a1f8c44685c286df023452d42e7a5024474a108849203506be0f585a512f626144398869035e02341fe81ed14ce253c4ff8a6128421f0409e8e850e2613220d7c98502ce06c4046836f03da07a42bd894f14c2244ca128a2e811b06bc23d84bb05ce023429f85d0835f147c4ac81af0b0a250a28fc9430f8e06f42c6870d24be04f453e8859128617bc23d885b0afa1d7c04683fd0806100451189910a3e06c42a8485b92861f3453b485985ce293241ed2f112011b3620184010ec2168c41e447b9342282423d8a4914fa161c96845858f8e29f223dc2e7149a250c42c86cd035e17bc524808d0b0a1d845118525132206c40b389c30b0228dc0f4847a8b0b02341fe858514ee1f3448190910a4a2bfa2c2ca770f4e240c2c24859835e2562366c1af1336250a2f7c2e70b46169c4a5870d130516162d585cc835f))) (q (ReplayFast.packedGroup 6 0x16c44e1490ba8021a24349859923663a142d8890a8f0f0ecc0df878696ef16f43efcb772ba5168608385a0882703049584411882610443ef45fb8d8e17ec64fc0a919331bcc51949ed836a166460a876309461f6c21889ec92eb0f7c07a86cb121a25d260bc35b182d323e0a08c8e8bdf08142f743a181ea380c5278375070205bc0ba86c30742071464c820e9937083c3c44c99807a047a633c0f9024514762da85510a3a02ec05780ed1313083c0ec454f8ebe1c5c1ac82d90286153a28ec5b50aa2053c28e820f01da262214bc0f9052d17be2f794552b9d17be2de95b70bde16c463381f903da2ddc64d8bdb197e25c468780f51c06293c1ba816f02ea1b0c4e081c51312164c2fb8cf3110e326264dd5b703da4bc45eb4c678bde56dc2de81f903da319c5bbcb7725e22cca0a7c3b1029e07122f7d5b70f1a16f42f787d503f207b45ba8c678d622f5a2f7c5b10f1a16f40fc81ed16ea2f5c07a8e03149e17bc1ba838102de05d44b886c3074207142fb851f12b6268c1b493f8989733943d78cea988b311433f8c4a97ff322c63382cb17fd322e16282bd18412626876838113122702603c2cd1b1a0b1c6034c63a13a42e421e908292e7261c4b94455846201140218454930f00ec4c34c5b8b6229f49c94819a432206262ac2570c41060e1cf8182848b09bc122434784760d1cb11450f8c7a143a477c03f007a23bca73434784760d1a60ac7692a3530463fa84dc981b0ea49f34bed870a19a2191c63506452f2e37490c6924b24947f34b6997ee1ebc5fe4b458c5e109493b89d294bf297c28a4adf8cc60162555c61b062d2a961e88a4095232a440fc8b9a95231eac0fc8b9c950b3f0c7fd81871e491a8e31b842485c70bb4b064245848a0b8c3ad8392817309bcab8826f0d4608fc242877d017127fe2d987990a31045628b8245022915de13783a913fd0b8e17182470aed2a0e17c829094fb1d8c2c8931494ef1d947574a7583263fba539c6152a8929be2a9927494d70e1c09d848094cf16cca4c4a658bca4442531d1e9120d298611194ac94bf12cc3aa4a5b895a136452d808889b300f426c4a5b80c201949d5492d844224b252ac23b14a9296637190ae948f05c45234a55999628161338a0504bd2936133825f0c32493a525c2630c8a4512524c4492321290e1128262948316c43c4816f069127fe87189ff052528f63d58d30943b17849794671879e09bc1d490e3143a19c43534a37946e42dc37290c0946f1b8c37490b8945f06e48a94a2da6ce0a52514c66f2439289e9068a25802a4c3a511c50525b5288631c85ed07f5257e904806712bd287614b861d0521258e25689628ad715aca5e82d2942f009c4838098942b33a43d58cea889b11342238f068f73285c3dd87b91aad1b5e50a87bb0f661ee46ad42b58dae0ad250bcd050f6a342a50aca150f561ebc6834a159a121ed46874a119a1a1ebc6824a0394063782507c3f508624a4a368d24122f108be11786d094171fcc4f44a098e9e0d3a4acc95917f5281e1ed911692db0edc2aa84b30f0e25b48934a058c3219a2501c5072501280633186fa93ff010c8ea49fb81f658a24fbc493266527c60dc950893df1cd4384850e931b1c2428c40b9931a02e4013489f913e2a5409f8ade92531d9413789289337222c467899a93db02a42d049e785ce1f624ebc067228527361da81c89387459c28c49bfa17a42ec7dc907f0982183c382889a937b0b94a0745858b6616124d4d3391465256e4d4895b197926eea2a836892b325645f549b1859a0b0464049a992b626a20bcc17902e2009a4d5c22121c926a61ae8c8a934f0d6c66c49a3992a342c38b8cf0934314a4588499d920e23f24cdcb1f15c2403c5874997961e2c7c38b8ae0932312b4b11498f8a522c3a4c6c98d004d0db61b68a62888b512472a844520e90f061e083c929a9262e05a898a931b120490a498b818e083a4c4c557013125de1378976930f00f422a498582ba009c05a845493072404519498189661c424bec4990a3125ee0638223052925de1da94a4920f02d4483496d8d421cd24b5c6cf2add2596170894c92c70ed42aa84b511fa0724063815c897f12fcaf784bf2bfd257e219851492b31c5c5df495197f61ed45fb494f97fa1eac5fd494b83da2aba4a4c1ed1545250e0f68aaa89df07b455244bfabfa574c10184ef097d24fe3d587af163912fe3d084bf163d15ce14882950c2a4d9225fc5b507a21e240b78e590ae60e641a480c72c9204f45878ae10a5224fc2a484be927f14a453f493d87a2286a443c359110d21662a894cb0a5e0d240ba820f090221622b9c5510ae524e624d86fa926f0f34aad492d91de4ec418a430186024d5c51985f38bca17ca495c01700160572492c1871f59246e00e81312679244eadf8d42872316e4992839092171c940df83f52a4e536c214925300be127c22a84710bed241e0638026920744e463149018d421a4402c48fb8afa1604690484f909e1a1a479c7d12265220605b91248fbf1f7c44048a78aa64d62446c6cf111a1bfa43fc76722c51e8e2c687a2909f229c43f42d5909e0804589408d811a0b5243fc08d10fd220604688808bbf02342ef4893811a224a3efc08d0fbd21b61da86cc909f213c43648ed88a21bfa474c3a726fd22364e68253080921ce33f847c90db) (q (ReplayFast.packedGroup 6 0x26a40578561148926365868131157226345888cf8964707646ce811c9623148c07a95b11c06293c1ba8b10963b581c65e4b118b7a04946ce94b1284247a43ea853d21692c3655c95ce8d8f1b1c37f498d931a2ae6393813115712bae5fe8d9517921cf48004ad983da2fba55cc1ed15b237ec5758a7f0b3a148c2ba81ed136f26dc55c4aeb879a384440185230b3a07b45728bfb2b6a22145d54ae597f62fac1e38bbe95b337ec5f74ad3a8c6483ca104ad181e201f409049a9a23a02bca1083b90b3206d41eb83ff0d86041c312891b0d1226a2565d4910dfd28460788a10959356c45b04abb83da2f6a55cce3317912ade6fd8d0c952707e41018a92829f1a0c6834131829e44e4098479186ca1e42508c07d024904c6098960093432ea43428bf8929722145fd494981ee4a52098c205026123fe51788fe826307b40988bd6928703a40778026927f08f48f38dee848b00bc122490f996a4ffc60947bb8cfe2ce2338c5bd1422524c3dd8d588bfb2ff43d98bd684ef03dc36794468263053c1e7866114360d9c0a786610b7a04c42f785992842518c3b183cf143606d4907815d096a03dc2d892af0ade021c12885430566124c28841318cc2053c1e78a1b06ce053c330890f0b7a0f3c89987d10bde04c43568a1b0e6603dc20f82b704ee1fcc12582530c4104c61e7913327521f441d581b504de03042fe8929067619c4b248131044603bc47f490f829e0f3c3308a1b10f703dc367812510cb094415947db8756578c8f486c28bfb030448745ef8756578c8f491a50d8515ae07b86cf0566094c37f45298246049401d80d6897f07e40f68b2c829f14a42fe85ef029e14a425f94f704062b1c15f8b1a8a5317bc6fd856b029e17bc0fc81ed0a5221ec2cc8b368a5307b45fd85ef029e07b433085bf12a20f4c2af90e90b7e2fdc5e48bbf110e2facada82bf1755053e0a785290bf7080c583454b8406250a294c5ef1bf6053c132c1ed17c9053e2f78265029e14a464181f903da080c5a88bb915b21e8428e85b528aa3224628839918be1ed44438c768a53053c13285ef0a961e542da84bf0b3e080c2fd8ad3156e1e841cc87af15ae14a45684795840625222a5c5ef1bf607b40a78bb6879316f4900894a829f17bc3ca82650fb61e841e48ccb0bde09943ca87db079216d41cc8e5928aa1e841e882031bf612fc5918acb134221145888aeb11ae152c443809b15ca053c52043c98f42080c1e48dfb127d0f262da839928aa1e841e882031bf612fc43282bf21d20f22432c4bf0b3e2c745868ac50a5314a444247db8fb629fa2a5c575110621942a54a7f83da2ff23edc1ed04ca1f6c3d78bf68fb7080c0f682650fb612fc4a582bf1541263e94f86aa8fb7167c0f687950aea1f6c20388e311060afc2e18bab2b6a57223edc26503da2fda3cac2650bde07e41018727097e2a6415f8a888ad707b45db426584ca15ac2fec20315a917ee0fc8203151515ae13285ef0ad61e540f68265176d15ae0fc81ed1bf62c921e4cac915762ae44438ac084cb17bc13288eb040657bc2f782650f9616f42fd866084cb17bc1e4826503f2080c6fd958515350f260f68203156207b45fe85ef0cc207b44a785fd079109962f78a7f0f4e17f41018ce50ad60f442da839929fa1e544c787db16222c8c575888715ca09945209253029d1f6e58f859f110a2b1a3cac3d10b6a1e240b794cd29fa03b43618cc28ad7080c0f68ab103da29fc2fe85ef17fa07b43d383c997f60f242cf81ed17564ffc46688db0f2a1acc2b587db2b922212672ca7f0abe17ba3edc5930fb6497a53fc5ef03f2080c3308dfb153517f62f785fd2b1e0fe4aad8381097e07b44a7866101820cec53f83072c9117f63d384bf0bde07b46728ef1018256d42a9964919d217f41e8851d0f12330c90745fd897e0304b2487a714fe532c0a481270246530c02f80eb0bf929fe0f684bf2b6a29fa674c4bf2b6a51544018a7fab922fac5fd8bfd177e167c53f4ce58bde1c9c25f4b978d062e5a66bc6851ab5332e6ac87b51ab9230e04082628bf73a142cc85b12266230c2fd925f079a0fe4a3185430616057490795492515332633a90dd25a92b2e59193ff1595330e0408126964f0e945934c8b99160a8c1508f70964f0e7c5934cb3a5821f42651c67f0d062eb260cc67f0d06306264fc98701112cee0bb8a4707e516863b18ca308e216440da8c15086210cc05485a09217486492748c38f96166492f85fb28c6242a051c8c30142028c59d48c391862a2a538ca71153e029c5654c8ba07a0a7c7c046c18d82327a603c7a92b592d160288b44942f120450b496d895a25b2439c58110e52ffe6038bfe85830b046454c078212301a40cd2711031298e1da8a6294031a5c5004ca3836a5622446c7cf111916162b2858495070ebc9f241ff9bf607fa1e3c52102250c9e1e3832694af1ee48df46d78dae33f2307c26f1bdd00de307803693db0d9c399490f904609bc1e7953907522a0a486c5a9121d0236318808c864f05a41934787921a4aca3c2c6e9290117c61dc85f0877f0edc34d878a877b0ef41df40c98f7a03241d98787037e15543c28693041a1fcc52b498d83f22dd2485c4270b620ee474294011216514499c820d241e17c44c645fb877216640da8c150bf60ee4a22832513d9327e3638c9e9387) (ReplayFast.packedGroup 6 0x272c55f85b9022a53f43c48b0101f6033c1e394cb15b913c6098840889df004418c8407040637ec58244bf9bf62a4a203c1ed00220c64262859f026212fc2a58be1080e2f0c71989dd02d21cf44708bbd0fc63b0c87e8bde880f2f9c5f185bd11e62e944e588cd11b6101c5d887d11b7513163d78a3c86d738cc0b4836a863311a418c827900221ecc3d581ed09de1314132432790660c9a277c7a7142a56145f344c589de1bba18cc0111a6e0c6413c8011040a07b426284f10a5a2f32262c131002208140f684c5040615d42778aef191a15344ee8cb88aeb07b41028011179a2ef44ee8e11079a2f0a262c4c517c115363b193a9135113c667384ef8f9634b2262c8eb19c10c661028011063234da234c0111a6d0c6613c84690631127647087e321f911a60088ce72116099218cc1ed00220c64650820303da00444ee8be5160e331c00883ff1a6a0cb61e38d24863304c416a8ce11bf62f8213cc20504ca00440fc8a931bf62daa132c01104c908be02083188023081400887a704f20cb4117849d08d253a4338449d845e00442de849d0f5e07e43ef449d845e09e40fc8b7288d308bc13c87b9002108be19680110f4e5614234832d00221e9c098849d2b1e08ba24ec32d04f200440fc82031bf62a7c3d78a9888d30cb400887a72b0a0cb413c801103f2080c5ca87b51bf62a72204cdfb05a90cb6204866108d20cb4ae7446984f200440f689508813004413c81ed16d109e600887a70812376c234404981b21afca328de107be06dc3b287070e1e47041c9827925aa0122234c40929ee5742233c16902ce2f02201c1690e7a43f21ffc3ff0806039c192851f020e0ddc05d86c30ac24ef2208c0f50fe9102620880110f4e04c42de840908ce3a142348d2d040650847539165148a1d5c68695bd163a42ca234c131002210243d384671d0a16f40f685c1284217f48b29133079a05fc3ab8aeb17dd119e00884090cc207e44758b7488131e9c2de897108120f448998a908823104400887a708ce1a6ca0081f92b1e2dd2233c0110f4e16f4ac789708823104400887a70d3650043304411802210260f6894e88030b0c58d43c997fe36121c8cbb505922e7a008c20500210b461658c2280934bf46d4401184060044168839115ee012497882d0872301242dd81310b7a08bc1c88523079253dc1cc86ad0a7a37ec42290ac87930e44291859d0262012411781f91bf62a744428a8885a307b40088bd703da012409883d315b2148c1688661079216744a58baa85a304c402482d1065a04c40248ad90b3a148c0f694f70802148c2ce81ed129510062ba8bad1742119c5d442d1a33653dc16843c98f8254da1c8c1311bf62c4a1b6c16902ce2a9a153cd231a8108be2dd83df299a4a0480d81b70eca0eb424e8d110cea0a9a008c0490aea04c40f6801107220db476194cb2b8a0f2416a8aa915e216741ef85bb20364a04a6682e702c62be45298af50cfe170c444888b10e2233c6fb876f0e761c4c1a480fb25661b541178606879301241b681ed29960ebc06081c508022f5a1c8c01103da0124098836d076a0e4416a8adb15520f7c2dd82e70e8e2be41e38af08723012409895b527524bc45dd8bd1179e0f1c5ec436d83f21e345bb4011809204c41e9839121d23aec1d483d303da0db49d98409162616742918011079110269d98ac908110db675d83a907a607b40fc87650aea0db45898a8d15322a1c2ce8523036e16ec94094cd0b8606044458135119e0e4cab28a9d0f82174a1b6cebb06d90e4640180491d760ea41e981ed0aea04c41c893b308222c4c2ce8523079216ec3a3899b0b850f262ba83c909de2acc233d3992ac9104602493b3026237ec204cbef2b6a2b921c8c1f91536012475d813106db466c6fd82d183da07e42ba8ab9166a2ce42ce852327322c32024c205009104561eb885a8093080c024811515ed07fe1eb812c822b012408a8203164104b63b1859928c60e44a104115809204b4101813105aa148c0f682d1022a07fcaf741158b321d8c09882d50a8a518ca10811507a20e4208ac3ab0b3e15d455785c31112236c7198407154e2a8c1e6826f022a28bc07e436b8e7a13c2168c2032c020f44874813105aa0f441d58011963e2b841e38011161d01b6168840900da05f2096d5fd009304c44c687270bea220c67d8d090a46238c89c8c6b00920afc6124049a8a633ec52781631c060dd4ad88cbf01ea15d42e1888b119e21a4444887114264ea406095b506da343c0e28cf30a9a119c234867f250a1dbc09e91731bee13141b5871500921cfc096841086db233c9d495b51a1e33cc94284ab06d9238e2fa8abb110737ec53f45f58e4e26342ba81310b3e26dc55b8b5116c217d429185c31112236c2038e33162117d6481859f0aea16f420388e311060afc2e18c1d2b6a17d25b0ccd519ee38cc39e89dd02d2238464987e31d8643f46774b518b3e15d45a8852303da170c5e094c711112d460f68bd0956f26dcad895ce936f07b455b8dfb136d2b261e880c11de259242a994cd22b61e224dbc59f0aea2b2429189b6959304c45f74ab78abe1c9a479c3cd275223ca393c661156e1c9c291859d0cc215d46fd81f90b86222446d8e3315912c4689c8c528e4f04c439381f916dd2c365939284957307e40f68b30948b1d8c4d4d11d28c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed63da8d4e873756fc1cd493f87ae2cea496cb2925711e561d591c6885f0eac217438f81e21e52156c1b9071d033e0678c4c84e302c413840b9855a02e22a7c39f0a9d246e2d8897c8e3b0ebc496432d8372246a056c6110e3902ae01a832c800702b400180aa9273149c003444d8a361132492c92505023cfa492ceb72045244e0928849024d243e678840b19b921a630d8730829f1a140a7485f90be21a452e49038d0234e2265c717201e467426548f7a16e41fc23a8f5281c7038c40c9166872316f41c8409fa2ba027a1abc2d906ae47ba479d13915a923ae5388b0a91c73fe485984e52141233e13f905891732e743fac73d16c903a607b80e888db311461940e98dba1fd2059c7d520cd026613a80e908da02cc04c43259e260c9475889e31d111f162dc9238833f067c3e24227844e52a244dcfef09da425a32fc65f0cca0162445c14d004d144652f8510910707e40f688832c0122267358ee6894f1d942db84a6910b1b2c251488390622cda2cbc5970186452a2e0c68107461702438d5cb265d21be07584a08f2b16c4a0645bd8b7a0b0c15d8ba88b7b2f5415f8ba2819f313c06785bd0f2a004441881ed03f22c922dec0cf10de00442de8835166521be06793c8905b17b4aa14131921e3282067c0cf1bf621c2067c131019e20b2098c205019e04c43d39585192904c6067886f026121c60678205192921be0678205109e32520cfc925033e064c7ca484f8b720eac42181f329f920b60fc820315191f167778f0303123b72067c0cf25e24292067c20503f242946fd80cf106a2dd23dec73d15d110be2cb925f085e072a3d7c03b244d1eae335884e8e6f0b641e1837326011c862268f188e3f01a425147159dfe06647d4444d889a1022362c06f02f91a960718c1080fb020c03e80268b7f186c39b86ae8a9b1f146a1454781924db43cb42f59b3a293a024c2f51bf601249d495aa8993002c0ab448781ee121c15944038c7a128a1cdd3d912250bd667f804927521eaa135c6671272117206cc0c50d4903262d1840280930bd4024826b0f9613241cd404999fe1ebc17a85bf009203249d087ab0a8e34f43c686b10eae1c846a1853d29e6148483240c98a9a1eba024c2f50b7e1ebc13587151aa60ecc06c80c90d8a01222dfc7af05ea09ac3d387bd03ee354c2a68b9119a214747618d432a0a34f22a6c1f704d629145c844ff8bee50821ddc89311721c7a17acc3d0a9a09ac43782f5073723acad542f58f9623ac2df91330b32497c6dd8e8507f20eec09e871306aa354c656839b05b20bd44168c7d0ec209b427f81b117e515362a68cd08d8f1974363486f99fe1eac3d7911d015e518ca1083b910de47a408380ed288521be3d7942128c6483c52747af8f5e33fa42dc5b51311153613588f719fe15343d548378d16122a2a6c26b0a9a1ebe0f58bf28e2b354c4f5826b9a961ebc6fd87af0e2a28fc1354715ab561ebc1358367106e20c47618714907f20fc0d2818f1dd520fe780818d1fc51c562cc852300f6284457f8a550a864ae4789838517da1c546f19632906f1ebc401826b8f5e09ac6fd88312b5509ae1358c3c860320dc71e426bab5e44e4ad58cad0ec61ebc1d695af079e06d4a10885b06020e4c135883f0d660eb4a0c483f87361ebc9ca87a72336354c3b08bf319a206c468f83cb107d216e3d783ad27cd20de470883707891f7e09391c50d151ebe3d78cfe8f8b149468c47b98b6e03dc89d468f8d1e1a7c19c47b388e2077a3d7cd4b059230f23d5c1f717211d1e1ea893e88ab0ee42cc886f08a90ad63e2882481931ef415a80c88e7f03c4013472781f2047238ac26904be18fc8a28a110cd109c613893d48ddf11a4927469b93f21f1c28385d08ceb1f34a0446718b161f342e746618d6e102c84145fd884e47cc4da45fb81f24c3409345f58b1a16bc7018a4f01ea56c41ba89c1039202ec057812f041e52c43bc45d3a9924ffa2e1c3a50b46301a14bd135244a491c1c0817502de0a5a2e0c6b705f516ee52780f502de05d4633459f8b6a326a2ceca3113ce475a2bac7cf2b1d152e1b291368a5b1c941064523876248840a485158d86072a278c0f5024513be29a9488898b0a344aa44bf8a22145425991ed2a2511a61db86a10c2e1e2a204d07f2156112478d4407876e1a8453d438f84de0f544b243259e263ac41c74279945a0e1c55542658c1e25dc07e41ff82020c92024cde100921d62008c407002217ea098c40704f204c4067801105ce152a098c011080e04c4102820315dd04c6098840704f20b54067801104ca16ec1cc81fe880f099497880ce865b184444d431982d2059c5e141ff9a6a0cb4650412d825a2d5c0a18b7a825b04fc0a08c9c819f11a418c80110262167c067812d080e07fc10281f919c232e45b5852313ba0daca108c8d0956054c66f41ff802204b4067820503f207b45b581ff1799101e3d98c4a825b033c0088265097e0f4409640cf8b3e0c640088131098a08140fc81ed0406033c6708bcd16d62bbcad88cb91c6627740b4873d11c232343f18ec321fa337a067c20300220c64262859f0262101c06784bf081237ec5738e3313ba05a439e88e115ba1f8c76190fd1601033e20382030022033c6fd8b08819f13bc0088319080e12fc10184c509e237ec89c83d10b3e2b3c35488df119e) (ReplayFast.packedGroup 6 0xd1e0dc837b036e250c077896f00664f9c02094ff1ac9076e019875b071a0dec00486791d8d06060048679071a0dec00580330eb63b1a07fc35905b21c5c3ba402180421c3404acdfb148900861e880210b6a1e241cc83ab012a262c0e280ff0302076a07fc02106c2025604a870d01fe10bca7b8346885f0af44e44347858a0af459a40ff80423964386810514b902560108e59012a060455240cf973e2e4444380ce812b008423d810907a216d43c4893d01fe0d1c282878d012a1c341cc94770a8503fe1e880210b6a1e241cc8e59085e215407f9648868f1e340108095127a16d41cc87a10e1a0d1c1b389ed0cce251449690b0868f0eac010842f0212396423d93590aaa16d4a2a826322720d1a04ac0952b0911ee010836187a216d43c4898b2b35060601e803b2c91025601087a10e1a1f42010cdfb012a562c97e802106c20eac42785b912fe11ec0e2402187a24c141d583d1012a008438692eb109206021b0c0951bf60f441d58a2b1086496c45387888043072c0108553299902561e88095260905ce78f818d1fe902560b68173202a05b40b988810e1a193c32b80952c92241c92983608ab31c540d2819b1db10d8629e839b034e0d844a287331e5606647e3409582e6195c327870d075621240e5855906ca158404a85f68ac30e6c29e920f128a1ccc01e8f2b034a418a010c1c50396456c010447b87a253f40098788830302d41e880c70b3e497c23d85530ac253340c0812f284224f41d591e907a20e6c29e90e913da2514858487390e64dacab24095812a4a925c2c883175208040f58a452b622a22535c66704cd258602487d8845b0ebc1c98961045a02f43a149c794ae1f645d68aaa918f12d4a07881f94d60ddc149474386ee231a18fc31f0e0a271c3a18001103d194e9358652802300445c24bc5802256aa2a6c0110a9901260088048928b00444a24a31802228c25e0c01117892ee600891d6976b00446694bb3802230b25d6c0112aad2ea600893a0974f00446024ba180222eca5cfc01118fd2c560088b14972700445c94af380222bca5cec0111a552c0e0088b029723004462c4b8f802233025bdc01119752dde0088cec96e700446374b71802233d25b4c0111a012d860088ce296b700446524b57802232425a8c011195d2b0e0088ac29697004461f4b3b80222e9a59cc011183d2cd60088c3a965300445b84b2580222d6a58cc01116312c5e0088b4a962300446324b0d80222e3a585c0111a952c260088bf4960b004468149c9802231024b5c011184d183e7d78fb9087a3ed2102c2052ade25ac57c83b50c1e03dc4e44a1596e607ac59a49c9820a51b24cfc7ad1739215e0ad8a470a7d0816102855f018225dc307808f10ae47943698af68f3707a45eb46d383d62ac2242c7d326f61f42102c60f01ee0812144c5ad0ba21e6c2e7420584f6183cab7820507520ebc1478289047a2c04131864512d612140fb8b95059a2a6a242cb75142a47540208b0106fa0dec24b823d160a19a424287d3063a26344d1873315323f4a242c31b0b5a1b4c2428339133e161ca97499f931a268c399899f1f463f2c76d8f9b1fa2182c31a89c8960b475402086170dba28543e985ab0b9e161c4c689a31f7d2c06047811b2ac10f5668581eb03ee2ce2102c60f011e55bc13783d5160208141498a7b00860844068877d1285081633c869700120812580d56f0c1e08f413780f7011e0054ab491d52ac21b6411192dd0c2a098a57cc26f2af2441a511c5a9149e03d451185ce955f1e9c810499f82b6268c3998fb284071d3c10147c58a6a2aba0f9c46b0b1a267c0f99247244a1f1403791730391245e48b944106ea210c1a44af5892e1e92575c9d925012b9e30a92dc8ed31d9c3b4805895cb0f749a64add86ea4c2256dc065086d2b660089590959300445c849df93be09fc1408f38958312549994abf8b1a48824a7c639129d2aee008942300912ae607c8126956f004435d8048955f16a49f04a938d062f32168ca9305a23412390c011183e0af4632444da89a316a204c721089a4cac2044aab80221ccc4a2907295530044ad44aa78022346238fc23b0e3e45124b2c5b312c92a8e1da8481120e0a4254fc1111f052a760088c7a88bf004422f4a698d9e29a254cca99153a1edc3d68d58953b34143d48d0c9533355c6ae87b11a152a4e16682c718852a460088cd0951b004461e4a158fb22852544c01117e529fe0088cac8be7348c340867f185512e62f984b88b3b00442ce4a71802254d252fc6810cfe306a52ec01118f91c2638484b894a7004469e4a4580222c5a51ec01117e1285600891d715e5284e0088d5293d700446a84883802233fa123c3750f1109162359206840b09bc1ea887f042209bc1ea887f222e091c12282130525080e0bc851283f304cc0ae41ed859a0b2456040119106004410281f903da080c5ba8bd7141a2bda4f3c7d906bd220e4f38dfb110600424f3c2032c0200440fc884f1535278e9ba88cc939718fc1a749c191722e323dec7bd164126de7c28f6b09da3de24d4c06102f9266e1e8934e931b2624647494b929634324c4c13f02862db24bec1eb17f50f0e6fd8afe87830f0463583c3197d25963cc851292a3460c36a473f84e21cfa265c57d099517063d485c0929f0f54a16436b8b460daa4a5c4e11639)) (q (ReplayFast.packedGroup 6 0x6dc2b78a7712e20b4a0b0c5b5084e14cc4fd8304819f15ac0108b850742073c0b082c703ce117c4a2873306d2376c36587a705ce51ac4648ac5019d0b9e2a1892d20c50b1e0b082e70ad508363b2856508de1fcc48d41618ad600841d081cf0b6a28c4329876307721664106842728d60cb40b082c706d20f5c333845d130e0d2449f89f1145e11bc24b8acb25a90cb62b581cf15a50b1e1d0856b004228c4106842728ee05841d0856b004228c4329820d058e51ac213859907721d8c0e785b5036e261c22b8349096a27c448d846f092e0cfcaa4870707ae24fc39a8a0106590cfe2cc83b90ec60efc22a8cc904c20cfc8ff4161874215ac0108a31041a109c32985990772073c71189c328fa552464c8160858f109c3338458841b15ac3298599074200845188b850212073c2da81b70a8624b410687a7154e3a14a00807728a24ce434985f118b65134955817712e60da477e420d8a8615ac329859907720e840108a31170a073c0db844d0a2228cc1df86890de61bdc163836907ae51a4711817725aa123443f843104190b1e3908883058e25aa288c92d0a8615ac3298021170a0e8408481cf28a22574a2a95490a2205d45538077193e3bf2288c56b00422e141d081090b6a21f4288897304763bf48148077171d25760e7856b004226ea226c92d0a8615ac3298599074200845188b85039e16d40db8e8520ce5004a28933906d21a4c2f881770899194e1d0856b004228c45c281cf12e21f544a2873312ba0da418d8177200e194c2a1892d141d194e37084e10872109c33390a921ae016c4fa86290ca641141259024941f25c43ea894527e1033e0678b728d2b1a5450781f0939305045ad456b8ad645bc1d0456b95e60e865228dfb110607dc1d08ac88a3b012452241cf839e2724577856b0a3a220c10092f116360b245614aef8a3a53dc4ba8aec8ad721642b581cf0452272657789c895f707d45c949c9948a15ae978851d95f61c9c5918afb1bf6220c28e811d0ad62c3494c89c88ad72bec6fd88830a3a04742b58b0d83ee2c322b5cafb01ea048c57d8b231bf6220c28e80f5009227241ed94370d9e51741c383792bd258242b54b2395f637ec441851d03ee2c1615d8b4295f729145768af3839e2bbe0fa884295db47c45224ac5a0560a848374aab99be02845b6495d92e21f5455547398d3e2572390d04720aa111c82b466195da2bbc57d8acd0cc22bc236bc3692a01170e0a180fe87fb4bc4579945516f60b9c5b4901b07be290489c859d1bb61e9c39085c31c8a0ff45ab45c390b245ba1fec88716ed04766fd9139134a44e43548dfb17c24bc41fe85c3160a2f8435483fd16fa37ec02486e125e21b5c89c8ac516c22d5c5948739073e04fc46b87e50382293c04d80f504e20472582cb050e4f09c407a8e03149e0e040b78175041e539c3934b059bf61aa489c8be125e20ff42e1cac516222d845828b710b862ca213cc3af052a09e414843fd87fa030407a8271149e047608e8081041d0ff6778855301820ff4ad880f516452f8606284f097bf0d8c72146a9809227aa2d3c5a70d512f6e3db8d3497b33f7c77d819520a90ce619c834a978f1d9454c82d2975b25640f589a2909b15544264911922241425d4c58b08d110ae219842b0a7d17562ea8d64974f169c6034ba5a76e2e5e59f8b9183d607dc59b411fa9960ebc06081c502921cfc08f4a15942a07dc0f08bd496832d044d04b83a66634525bfc31902ca2f825a5c7a727462a625a0c1f71381047e08f83af04e23bc40e285f700ca4b6a59fcbd703c22dd23b0c76119cd2cf65fb87b717f51d865f281e517011cde2ab927a8cb3155c32c454f8b1254ec9f043bd877a07ac5fb45219962050c5c343bd963656c458d8b0b077a33545ca816906b62c6c978937307c64edc2708757190234fc6ac8c431d861d8439e8cb106d2397439b43bd961656c459e852119aa0ef42d793731ab22e5464083df0b1a4edc17394cd1886355c291826d0afa153c6584b3d8a4212ac5ca8b0b2b6233542f3836a967312b425a815c93ab162c4ea4b3587623b8c55f901b10924a0258ecb0b1a0a1f346ab4b1781f229ca4d2c9a516720b0c5d34b1596d20b0c5cf4b038fa25632562c2c3139307dc58b49a5857e0b2458849a1963a252c67d498b83ee2de24bfc5d1134a172a1abcdfb26e626841ab8c6103ee0b245628b4886af25fc97889c913161ec49b995b1149e058c63c8c5d03ee0d5c5a78ec3189d2b169db8c02939326849b988ad18e526864bf89a113912a9651185d093934dcc0fb8b4e9343268497889c90dc2502435887d293934dcc63c49a1a5e225fc4c587b10a4212ac1b593732b6231724c5d373190d25fe9b98c68927b2d2c0248ac2920707d456248a78f520f1a444c5a3093a4fb242ac5a90f9e264a427cc4318921ea462345f38be630da421ca8900422b223d0c61b06211dd623585ab203a2064252475b8bc2545238ac58927f91c367f8905703123ee2327c7ed231a2cf22dcc5b9111206ac0d18ed08b733b847f081a11f15167e5fb8bfb0cfe2f922b0cc2f058a3002236c46d0ac21a0c481456199ae34ca23dcb3f0d022e0a217cca3174a1a045f3439993422f8a1a3cb41172e2dfa0c0c8451a262c0c5618683162903f60dc8347030203f21c6c16702d22f1a1b0c35919a9) (q (ReplayFast.packedGroup 6 0x15862a8854512b232c465a8ca70afa25142b09415276e20c465b832d0d3a32843d48ba705f6313c35992af0f2a03dc43245618aa215144ac81e116b915464a285510b1a268c2b08c131de20804570456193460b2465845518a422d722a2c0211bf62d74299c1f515c114860fb89a28a2332c46ab87171a7d08b644a822c88b327ac28e845923e1135e043877888b3116458584d70f962c240108dfb15f62c6226bc9eb08b22c2c0248a4509ae0eb49bf92ef16760af45d044d780921514ac7882a88b31aa40f48a44877f012452b4379812e209213ac47102f2161206fc099017f208c13783cf08b102662f792e90a6e22b4957809900ca39d48bf80de8133026413a80f7203a14a204cc0bf01324dec1bc801d01ee14a21bcc8ad077e02fc04c83cf28060de43e78a3f08b24dcc0bf86ad09ae15643f6869d06b2335460c8cc689af469404380811286009c1578123012639d48dc448d9ab24e4466a448981024d2a05fc3bf06f21f1c456875701321f3c1e7940326e61234420817f2c2a122405f868b128653b409244898b0e049ca768837091249243ad8898891b4b8404c83790f9e0f3ca0180bf091a250c26b8124891b22b41df93730919135ea76868b106e3624924448d82fe02640dc93bd09620e2c18740998b0e0de43e787a7079e500c2468099255e00f4a7680270372053409994fb1b12135c29b82d3061d12a686286e3219512369708041091a1f6c06b801d147e055a246c3cf01de08fc1574379879e0fdc1bc83f908b303dc49892ae86332dfc18c8cc488ab25640f092351735113e0c68ed887fb056c4129370867f0cfc5ca41a782b6069a072c76901c90f7e3da8b0a877f0d941e783f106f2276a1c3c58b00910d260f08958867f07845fb432d873e0e8c609430f8b1211ac7374305860a0e640f08346860b205c62382ef8d0634d2173c6ad176641620eac763178d05de318928c80b301642514101959a07dc545405980b20f441ba810123e6072407a81ce820301640ea848d019e01641ba810100823b8c01e85fd03aa03d400583d107b616d42708531093e159428c884702ed086e58d832d15ed040608080cf0b6a12a423889d0820301641eb83df07a2033c2da80f5020207541a485fd096a0224b1185190a62299410d85512a920da44ad82e7088a417488a93f5134608044cb42e799ba0b1e1008afc843716d402c81d5069212d428c80cf2c4604041ed88470bfa22cc29880f501120f4427091d502ef22cc177959b160e05cc0bb840b03032bc40fb8a9482ef40bc83a8b451e0d016602c8a4100b216d43d984a8814326344c48b5480b305dc02c80cf116616d489c94551c061e2419f91f3192e086c05087cf039e0ec41b4895b0e6606044cb905c83031ccc1df40a18fa600841d383a90d5a03540c0959b007e001c2938b431206158405090e08303056c44f81811f75086e701913906f20ddc0db8a6d129a4fd41e4419f827e050c5c44177915a033a082ccb1027e1482051c367061d016606780a3269e05dc0b785b521ba128c19f849f08ca19642fe91f308aa22b4283819f0f4e041496a827b116603d407d83fd06920e1c11184590a2214cc3e689ed1302016457e8117089d016606784a30b6a127c32c850702de0d2401490dd09c20b1c32680590bfe001c182821b101a45548799193113a0b9c63186e520724c4c84c45338946033c45980f501f60ff40e7451187e21814177445984460d541f8826911de256a0cfc8b30f4e128c07a80fb07fa041496a834923e6088c22c8a6d2776067c58d81cd0cc1067e100819e88b3116410081f5089e2dd404d8e0b0ae5116657e8a9b03ee2bdc1f890e904ba056c44f8a78889f08040fa8b8116ea382c8748b95173621cc5ae432d8f622c820efd30f2619028eb0c80cf116616d40db839303be380c89a8789299a03ec520816f07fa0cb4051857521ba0fc411186d92b460a442f28d60814747cc06788b31c0644d42da878901f60ff406a832d03be0fc470586ad014634bc4598b072b36097451b40a3819e22cc70191350b6a1e2407d83fd065a077c70586ad01aa0cfc89c844f1636060487090c111d61adc0514455992e033a227c0cf1c0644d42da878901f60ff4705913903ea2d0c15e82cb169911365c081f5160d0ff62c689d926b50efe82e83a18402268a18fc635063d0cfe06792b30a0e47d2196ce03039d0cae32e8ade860b428485e843d210d0b9e182863305cd0c1684f832b21310b9e212805d20720cac81f42c784a6094422241ffa3e6325a0cfc19f15ed077e0678e030c8229b40e7d1e115ee07360fb8a9a833f07d45ba4175a08e413421f8efa82c32bdc1ad8ae8819f15ac0db80cf02c229f42d0847102ea067c0e6815103be512c36084a2839b15aca108160833f15ac0678161077207fa0bacbb9074105862b580cf0b2612b401083a10212073c0b082c708e20b9c21984950926041c71181750f0e0da40eb89710faa067c1ba930f03990b9e2b58021019e12b42c983a108be05841638471036e30540e785b502ea146417387d5060a388c3a487510202125c02c81070df244ba182c7d512e22e141b4906085cf15ac01083a104020ff20bac56b0042033c256859302c20b1c23881cf02ee05d41b4810705ce0f7c22795e11246575a173cb8512e21f5483042c78b6a) (ReplayFast.packedGroup 6 0x1be4b1540b987ba02e22edc7c30bb5194e69b87ad1a69193e0c2819b1fbd16f62c6910b007a2342264c01709910e1e1c38bd8872316f41c88bae8a5714ac1634645996226cc61045e7952a079457845d380ce50ea1dfc3bf161517063eb87d50dc2194a180c26f07520f3c1c940998132032416a40998bce5024418858d1de2505418d875726f60f8c3e687cf0d5a02641808153147e170486282ef0db1170639e8c391a8e23ec2e08c7885df205c17743019aae310c69785d31a890266356831b0eae0264180869d2189026639e93911872349c6a38cab0746221c5d38d3b013231e2064c1e926f6179c71989dd11c21f8c064860e80ef01dc16346418af6217a307cae102a62c3a1ccc42f073117a614686aa8b73111424d86fe899b18f4243cac1086d0d7657b835d15c1118e0da81b70813476c2994195810201ec0134189832a062432741958b7226640c581951da50f8639192a6876f06545248fe8870f1cd40d58a7482eb05d4163437192b61fb21a2c65f04d10c0e2048463058d036606c82f5817a330a16fc49915821334384429797ae1ec45fe422d8dda415a0c4c189032e064c76b41bf996205661ae8d0481b3036427881be81b3036407a81be81c73c7c0cc8fbc81b3056407180d9037e0494043804928224edc9dd95b106d2256c7d2822d196204fc5ca422d870e0edc89390590dd21b8c82b86ef20b505660928049070e461407183b701b2449c4aa9411276e4eec13d876305d253ac392872b02b226d414b83fb0bd20b1c8e282210e3a225470f825113ee25e400386410c1e188c01a8217101a43cc50a81b320761ba481c415980920edc4aa872d024a0e1c0ac9184837f0124a088ba481c701241c383b701b22554071822d01c601241c383b701b2449c3df8955023603c444a87630e7e04cc24c8445249a16ac2b78497230a135442480f5037e4edc0ad830b069e1d440248387076e449c3df9411276e12a45c889a0837f01241db80d912aa16ac9db83870ec60b7c078873f0236225409991850ade126426a846f088a18fc0df815a85bf038c0248387076e03644aa822da30a049426a8159810e14fa071c049076e03644aa93b7111e05640718049076e25549db8763024a22b4031824d02b6387c392872b06e20fea0acc387009203642d593b70ec603c439f88490236225409989f1115a126448d846f02b6111431d860081c701249db93bb070e01244da88ad02b60c2c395830d0bd2098206cc049282209c406c93b727760e1c1db827b0ec61dac33c86a1051a0a1c00480e30f0e1efc3bb82df1602461417a8749136a056c0ac9531058e100c17482dd045a1c9c188836304a20f84159848713ee1c0c34480070c221c6410c42f580924edca0882f5172d0b7e0249411276e1de45cb40e380920e1c64b828d04e20edc3bb80e3062e0c0c4b4873f05bd038e3b1838700924eec2d586a10f7e1ddc071867900120a1c3489411276e0edc3e58645023646143d989b5068a2404214865f08891ece163853f10ae2b041b4895b02e919163228777009219e4004828d0d4250449db93bb070e1d8caed82c70806461429f88570f660da44ad89f720ba183c17980068f971cfca2180f88807493c20186688c8b0124a088777192a16ac9db83870c8a1f2c0249411276e20acad88b9090570da44ad80870ef205fc3f64645948e0da44ad8fa520ba411c0fb84c116b1038e33c800909ba1ed42b2873f01c50b7e3bb83b7062e0b7c480807b086a1914251477d972a07dc68243458daa1df495b83450ead1f2e29f85ca8f6b12c426e4551858e15448058a788f670fec25188a513791e1e9d180488bd3288499740e38bd2038a3a8c04928224edc9dd8a1505eb56c417a87788e9324143bb936e8e6b3c640cb8ee48e43002c007891502f913d602484f48df30e1c2c584f48db3205c61187cd188d0f7e4a992dc877f1b843d38bb9148a0efc1ef87a707a62ee45229133023a2f121efc6e10f4e2ee4522804907be27aa360c13f0282303a354c7bd16251a4e258896685030a0479d827f1e9d0a0613e828120251a2684f9085087a42ea330cb1f16421eb457b46538ed61162320cf771ef210f47be446188c20c92302c7050155111622e8445058d0c9619282c689eb1dac52284590dc213d4579859d22dd13d68f58a448817102c16343b18762527455144f389ea152427945f189ba259c76545efaad255ca2dac46b0b561b7420f88b3094a040c7134585932a1e9c16985848787504402442c787860b1c66e4585918216ac2c681b50b0a11ac48b81f287870f0c57f80210b690f0e1e18afc8b6b07d45bc458588d624340f942c793162a9c1638aff26e631b49db82bb185115862d493f28aa33b547d7844b1f71004600889c9164915165e881e116dd08a6114811d166514ce5e98ab08a4307945d043a182323c8a1b7c58d22160724987805f24490d260f48959014e00841a481f517110d260108717026307d45cd40a7814e1e9c4a2940916ba15144a280a703c225644a39485134637ec29940a78a8a25141d0939f16ba0d241d08545196a329c2be894506de15d40108ca118260cb40988b5d11ae0504053940687430e844a28bad0a4217d45ae43a195c215144a281e912b20e842ba913918260af462745458aa21584570854503d225622b5c9b505a5)))) (q (q (ReplayFast.packedGroup 6 0x57d44bc4357a07a16cc07b88648133271430a8663013210bc54c87d3218e037c33f8d0b0bc217943a986630fa62a641618357190a43443fa85f517211fd61ab86830cfe11cc2cf8c471aba07949db82050fe910be217825d0c2a19945108759a13610fc78e442f938a02643ac836907b2380c239867f1a1610bc04c8369138a0f647018a3f8cfe0f52518c43f11423be24fccf79046a40d24f2cecd087e3d32491c68312b910be9db81eb085d1d6630a8663077e1f6486380df8cfe27aa04cc6651bf60d940bf80990a8215345e08fee813327146fd836502fe17942f0875908e61994205825304ba186430a86170cc627e451089e5017e037c5f5853f152e248c0ad8c19013211b24f2c5e50bc21d642f185ff0dbe2792510d1c5201527964bc80070952082438289db0d0619ec02b880d112618d4316903c93b73fcc0c68f1c938b097430b86630cca179458589e5138a315c1b389790a22161c48289fa938b19942058663138a3414585810903ee2e541de89da938b2c2c30b89c4941f1efc3c140ad8e0a02b24fdcb0b06ca4b4493c848d102d279633186650816279469f8663155e2c2a4f2c6630cca102c12e86190c2e279400381251616255c07a890517d22c2c13f8c35276e07845c349f59e3240dc13f8a3b12120a7c857849b1ef52796332825d0c2a27941638f1c93cb185433286631616272674d82d304ba431c85685c7024a471426649c5920a34fa45bd2df21891f565858c4317ee4edc3ea417783d62f92048c5ab0cc6178c2f0808104ba09540bb80d707f2024404987c7094a1b7c10382ae8caf2f940f08b80884b109431b8ef9087e40ba1e1c3c311ca3b0c4e2898a878717d44fd858d1de2276c37089e507861ab447285ab224602ec92f89c9036a4d8c4fa811b01e2195c361853f0266157c3ab86d51402283c45b865e941f292c51b4a01805e50a424c844493eb47142fa88e50fb627d24fdc8e501be03dc4fad5db0a7d17d62fa8cf893cb17d44188cf887d70fac84449db9a8a27242c685f519f235243e78e0b07560fdc5f783cd0132333215ac1b5056926667fd818d1e4917d62fa899893b3126c22249d5810e54ca4e8c06904bd27269789415133233e24e2ca110a7d15162a281eb03ee2cc2498c7610d062d0c0fb81e11261270e3db8b3e93773ed4179909e9363411c77d844b20ad269650a899fa23a1ab24ccc1eb17dd263621f909c931716342914989878e32524c0c43f1fd925e684f8f21087e42124b5c44b1e41248e1928d771245259e39990c312b23dfc0e8890292bb19fc623494d88963c724a3cc230d0a339a4a1c40b17c924fe0e88fde92632e8c5498bd49247248c78b8f2908763c32491c923211a110c83d4923858e10fc853460d8c1a184c8404917800e54a401c8f06922b2eac0f28c228d034bf451580d688f750fc7a34347868e2d0c341847a829f342c52f814f1841113e2278199030a3ba2227c44f1f25053e340814f1a5d24463ce8392921b2e2c09f890b995205045af46c18d822d0a481d0ad213649747f940b3816616340ad890303323eda481c1a1058e3eba480d0b521120b1c79246538ca6339a47dc40b11d72fac0f081eb16d9217e59f81f7133d02ce401945501662e5a3b8c76109be1dc42058beb03c207ac42f47719fd6063c82444df97221a520f3c80711b2137c3b88b7481670d8c2c688030df2079c2c688030b261be45c28971125a150c05948e3934a2c2a470d16f11a356c4522488f966656c444748cb83ea2912464d057208e10f482648b1898e0b522b9c831018215ca44dc049111f476452240118e6600440ad8fc690ff3c9421f90a290fb01ac26648738b12049409380670d1616ac23581b92af51a3e3df85891c5e1a3c9fe486f85a627c2432c3752535139e4ac81e9132d138e471889b09ce138c7f6485f96da102c5b5485782323bea41bc52b106d211e0888ece908358d4973483788163c22415cf4b1ea6111c7a842cb85962a3240bd087214210fc791452d8a5a1a423f5c9b118d20b146824631953a2c2c1628b10854b144416689a283f726840fd89c080ab19ac02a8631054a1faa3f3c7e700f11fb620d84448fcf1f743f347e38a061e923eac1e117291f2e5db81e1169d1ece3d982a3053e3f6a3d9cf6905423db2272c8b109ca413c276906489cb139448847b1807a04bc0308aa302ad1ebe23a8f1c8f5b00848f54751960e2b1c3428b1e828b2c7c5838a9b161e05145634749886e111239fc0650945080e25a82028e7b426c21d908087470e941d18b428e6b07ac54446958a5633c22f3c9c52309078e0f185e71559078e0f1869483df2db459781ef15291cae4d1895903de265a393d09f210a10ec8584723887a421238ec5ab10dd1a560fd8bce88731b0c4654079887201e2224c43924d1108621c8420858f1124163444b88960b1a223c447058d103e20782c6881b1034163407580ea0b1a292c525058d110e22182c688831104163443f887e0b1a21ec43d058d10ee21d82c6883b1074163433987b20ce22cec0210b3916ce37a890a840716cc10145b18b621a52051c3a701451c660438a6a87c316441f0417782361eba02ac05502ed1c2655280ce8ddf1bc457343c19a2e0f0236cd2310091180637c86008d434ee402444f593ca13d2348c9d509e90d5e1ab811c8d13) (ReplayFast.packedGroup 6 0x6347f685070a02205c24b8635112e3de210ec61529f6185433287150a8507be817843f2069078e4c6908283af3c4487c8ef88097097430a86170cc6199441d804b0aae134c0f192c70a85012e30a93fd0cca07bc41d86630c2a037402581d683df13f48d740dd8eca1d8c1698a3501ba213a025c25d009635ea0f1c1e31e4207960c68ff683c7134c2a189db0b8e162c2c6815b06ce2664375876d1a0e3504697840b07d5075e41d825d04a61854331866510fa006464582b3024a276c16081d716361b8c84141d784ba199409282c1148a042c5674019892627dc00c41af90ca29ea0aac7eb15ee100456a410b80561994205840f08e6097430c86150c2e198c2ff8007022a0554149810b03aa206c8aa8057043a09ec49c82e920320354a96858d20160da40d789050902094c41d88af13ee0ae46458c7282ab11cc30c86150c2e1d8c689838512aa162c5d4837506f6035449c95fb16860b1c2fc883b10fa075c0868aa103ca2af2085c1150b5600ac332840b04ba186430a86170cc60a4c178810b0b0e05540f781e3203625fa0f7c587107647440f1c1e303dd05562c380070b56094c12e849b00d6055441d85c7115e1e7c54c89db1e4a4334820827f04550556205849101be05541638075215e454481b4155800e11cc78e87af1d9a09fc0aa85f2892340fc79089d32191042e332840b0056045414982530cc6124408581ae89231994331825d00560454205829305e211cc248825d0c32185430b86630cca14245398939021a2b1a284c83b04ba035400a900b02aa241406f894109b73efc79084cd830e3fda248c665081600ac08a82930b5611cc129825d0c32185430b86630b921f4c15b83c914e600548058155120a120606f83579e420b1c85841af83aa16ac24d89570932142443e850b0ac21f4c8b581af0792257c53942f183aa16ac0da858d05e2172c43e82c085e316340da81d50b560bc403584cd0b950bc630a8b1b0b1a16ac2e785cb0fa620ec80d89db0cfe2acc152c1eb1a150a4e2d5825304ba185430b86630cca178c2f0836706ca0a4c53983a914f60a942c6941500421b7c2e58dad107612544ed8c8b05822c6c33f8ad6858301dc42342a588e600542f7900b120a2c3c03b8f1d1e423b54288867f12190a4e23986190c2a0a4c06a89392bf601dc56342939dee50549bd8021151e54b453280412286402c4f0815c822b186400385ab00561994205840f08e6094c12e86150c2e198c3ac847513ca045434c827f2a5a0354406838521e617cc422890505aa01dc2928f111afa3be478c90f9056a4dec16041158cca097430a875908ea279430b89790c32001c015840b08e6094c331827b1752015c40690f3022a16342c392db002a05544cb8511054a0b1433f857718e90456332825d04a61864003827b00ae20348798099175200ac30a84730eb211d44f290190816185c33185e30bc20bc400a83b514f60a4c36f9415022a2cd49c7815317d607ac0f48af0822b026451a89790b56037c1b48905022a0c6c16a852514623c4484b89f9092e45f44128fed030e3ed2178c66504ba094c30c800704f6015c40690f301322ea430a875908ea279430b89790056198c2f185e105e20ed44bd8aa3016a29ec30386df282a1a4c06f42f18cca09741298619000e09ec02b880d21e602645d48615146a00ac239875908ea279480c861712f2198c2f185e10bca55a40aa82a52b460c0496886de82ab55a49c790e51282055424042a5854a3c4477c88a106360da2152c47513ca11cc2f780770cf62c6c33f8ae281bf0a944cb409981323c4477c93131e3d026621f898d13a640d2015c2f10cca00ac30c809906ce0d8c30b86150d12271412e86630ef2124470f80df06ae3c743ac8a99058e4d348568503262d037e33f80de89230264178940904ba1de4332840f00560ba42ff8619000e087440988bd06ce185c30a8689138a102c49183572186270c2ec42f1813200ac1b386170c2a1a244e286650cc61e9c3e983570cfe4bc449180df8c2e18543448a7301820f5204cc6650cc600ac1b381d50c2e185434489c50c321f641df8473218e3aac33f8bb3162a387c87d402b938a199412e86190c2a185c331802b000e026402480df05e2251426d912f0aa612443ac867b0cfe2d42248c049077e140c41d8a8525521242178d0c30c3e25e206fc099138a097430a86170cca037c17890c30c3f1b8c95490c885e31994331861504ba271430c8007013204f406f8049005611cc4a287f50cfe2ecc5a882f10c3d1fd61df82d31d363c7416390ad024a134c560461f8092198c1df8a730182026c56485830382201c46c956513d5037e02480df0eb1026630c800700562714332840b08e6097430a8617120a02643ac897908ea19fc34189e50fea19ec4dd861f186d26ee06c841512a91fd665480d9181d19ee4dd82f3087e3b5204cc617005624144e286650816097430a80990cfe1a0c092849b085e056c9db8385186d10be37180e2813309741ab86e725524302015c9c504a6097430a86170cca026402487830f4e00ac1abc25d1e3a1d6416389c8805717842f286170c2a01245078753070a036423984750d0619ec01588171eb658ec805402b8c2e18540248a0f12aa1e0c30c86e306ae001c31a85e10bfe082402b880d21e600ac44987051fee)) (q (ReplayFast.packedGroup 6 0xb3434a419382124e0c482852505a903a638a87c7141e228c07493831a5e42b483e840b054d03a6084800700ee03a429581ed0d2903a6856907d1e320a0cac38f508093198c5858049148a0b2c0248a450122198c07487c1080e18c2074c6150cc6117c1d48a7b03250126048866312c20f4c074802b0092186430a86170cc6001c9fe910d05ce2ecc86182ed03ae29fa074c02b0cc6258404883d301d244345858a8d035f0afc52e419396160b1452e40ad806e0c7c45b909a81230b8c30a80910bc21994056802b20b2420430c80070c2e430c01c9329101a464c8798c570cc60bcc0d78375035206cc78e843f0326240a0d9c2552076081c4488037083a22847f984e103660c6c7cb8f7e840f42b42e38e9b0f4e0b4c84d924510fa241429d8966835f00ac30a90590c32001c30b90c3210200e4994880d21e6198c2f185e107e24f9c1e7820714ca430438f90c5046e40ea056c0910056186430a86170cc61f5c3e98689070a25545d48375000e4164861871505da02b406a8e0307ca2d540f08bba815b24e41f28c0a812300ac30c86150c2e198c33280ad035e001c191871505de0dd404887d30d120e145d4837b05b60eb417682ea875b411c1418f4686f70354701893085b742141418f5881230bbc30a86650cc6185c0d783230e2a18640158c5707560ea4048837b013e024433186150c3200ac0d786650646185c38a8c5705de0e9c16d8007015a4b841d640918cc6185430c802b035e199419186170e2a315c17783a705b60ea41d58007015a035404892af075b16cc37183ac85df185430c802b035e199433183230c2e25543e9938b0e2a11b400380ad0bc6178417983f105b60f3c10383ad0d6e0bbc60443ada1920bb482d437b8fa6001c7ac8f4705da3c2c16d43238c2e18543e887d7070a01241d68ac9148a1e2c2c88539019e2b62175cc130d0632820d7c6630c2e185430c802b035e0b8c19187d30e2a001c2d588e519b63c2c16d82ed05d60dea191c6bb05c7198c3e88385113506be01586150c2e198c33281af0fa21f5c1d6878b20aa164449641af815a00ac30c86150c2e198c33280070e2a41748239055076e10ec25e8255209a233c92286e3120a416c2d9849b10ca06bc4aa85f2850711d41418c3085b71f4c702869c815b00ac30c86150c2e198c332832305c632c434487d3074e0c4416d8a651616001c38a905d208e417c697840b081e02b2171c6631616199401586190c2a185c1f580070e2a41748238d2f05c6103c23d84191df605d441d818d1fbd106612a89af204e3dcc0888401853e28ea1f5c6630056185c1748b0b0b56461466d905d0b1614421dbd04720aa0b1c77d435786ae4212191c6650cc6185c30a861900560c8a1bdc15b1f7d0c8e58580070e2a34bc1798cb105da0bac8428fbf057211d413f83e510223d64414804105ae042454f81192c7a3c82179c6892c4e43a43e941e383c63c7a178cf731ee23e0c18f8f8483df07bc77c4227821240fc81a903d05da1af43718f711962089cb1e421985720864b0e9046858321fc84442b98072015c467932904fe430a115c007122e25e4994817483af00ac30c86171e15061e890907682571a540f5852b17d5045638d918e8217336465e87b719a9012e13f8908806f0174351402b84a6097430c86150c2e1994003891703ae012c0c3897905261a64406881521e6464c425822b02163c4477c8ed5025628c487c8fd7098200dc18d829d1d9e04540158541019e567a085c66504ba094c30c800703ae012c0c3861712f2245c30a82930d322034879919304562054425843f1f6a00dc03b810a84573c1c81790751f5e013c450831b084a138498b88170e0a4b14055418783ae012c12e883b04563c1c7d781871fd108ae0eb883b0836012c28d86150cca1784095822b1206061c7dd422b84a6075c41d812b0096186412e8917000e185c33285ff0d3209fc40a884b00ee042c20c84bb0a7e140c11584c1099908ae7cf8f8d06463f02085c02b0216291210ec04f009a3f62095c1d70096186412e8917000e185430b8f1d1e423b54772869904fe0bcc260812b10263a3c3fd802b0216232c0a341d78c32097448b800704a6185430b86630cca17942ff807503ae0d5c10e8f1d1e321a6425e881510961064015810b161629143718f1f09360b0210ec1d700ea0b1c81b90ad0d32203487989d3215e126c7bd8f27046a06cc4fa831b0c6a1bac85991ed1201075e03a907d21023c1c817869904fe203487989d32106126c7bb81b30c6a14ac8438417076d01d603a907d1e0e110c83a407580ea0b1c21f909680eb3c4421d8f188097186412e8917000e094c30a86630cca17fc025821d05261a64406881521e6212c11584bb05722c2c2a084e100ea10640158a4500ee0b140eb407585261a6440691931e0e41d403a84248573012c10e822b09761864003825d122e199430a82930d322034879866301ba094c08a8e651e0e40bc83a89d31bfe078c7bb85ab092e209208ac619000e097448b86650c2a0a4c34c8815109617fc08a841884571864003825d122e199430a82930d3220348c990f30a8608ac29f42938eb24202115c4e104a60974332822b1e223be402e84248457138433286630c2a037412e825300ea07bc4e981e3084a426c73f9075022a34bc37590a30b8e) (q (ReplayFast.packedGroup 6 0xbae01087cd23d50b9e2c48c970f4e11ac2d5838f136a21bc34541f38b1216144da81f285c72bac80d42dd896a41e216dc1b9004d0b2e85d9085088e42c215bc91516850a9e49285f918610a660a289cb0cd105160029114827f027ca7b8b20813f0a9c14c8b1b074a078452287cf160e160c0de8ab115d20f442ba958d013e2b8409f814503824dbc400832716250a9e52282990a962c6a14cc3a5160e160c33f87a9250a233446d82b705f60a641538b070b060e943d4867f05f62ba43d48a4515620f444568b0f110e43a457042998f522c4ca5382988573227c7df42b783c21adc14c42a7a8aa2ac214cc8f315610a0e3c48408846f0a54563422b800a27f2048c0610121089e834904b087a414a10cc5211621081e0e8894317d500460088a4515e60862008cdfb00220ffc470411da61e108a008c01116160474522859d111e0044585811d15e62912008c22b044e081c3b59455002108ae4018218844f008410cd5b115d9081e468810915da0f5c70889ea836706cc39a94f7110500464a2853d073600420f6c54309361c9a0d9d2f129ee2bb20d5c4b70d15064e002924e81930e9c1b390e90442589c4d6938a80db29149bd8153161e29140c98b070cea06ac522939f16364dec0a480210b1a26d416a8ab1163e059c06485a507961ea4574806d0e7612743c941ab948a3bdc04d937b027a0084295840b0c82237c4058ab1035605944018ae88357291433a8193273e2c6c77b809b0cb6036c58f87a90b4e347c51c8ad50d6647e45634193948a5054590415991aa1dba095c59323d21452074c61d0bd1037e00a956902f902b60fa820116d502462c38089145614c452d404f8e7a42b2024c04f2686274a01bc6fb146e2c2a015c02d00f1009684090b7087a426a002c0050056185430b8663006e1e0c012906120b241743758f3c804b185401b8715000a185c3c18619000e00ac33183f90092431cab5827f0049012633186170c2a18640158005006e0fe43c1800707ce2a641ca804921860bb46828c9518d224ec15f8c2280930f9c13f86eb02b21912012c025032500de30c80050056185c33183bf20c22e14ab68a3c800b00ac30c86150c2e198c33285e10bfe1e9c169809100921f1c074851b0b8e001c05692f1238a037c12a808111f2001482c908120760ae40cd818f101a3eec7f9890323264b8c2708036800b1c5412a91c525e204240038a0f0b6e086413f880d102243cc8c9928f105206ac095883b10fa288445784e113ee28241788c8b0f4a00141678e1f182e24fa0d5c1ab204e228401b831b02d213840bf8fde835704241f28d0b05ae19fc67341939a16191433f8a5f13663232095c00704fe0204826909f07ca066c0c782ed1a1619147da8fed0cfe297c3d883b10ec1037e8e287a705a6049450280f703da4514149822b12f205d418d880d115622fc0d9878d0326078c3cc88170c661d02056c619009203a400380910f8e1e34332802b0c2a185c33185e1015a06ac20d80df0456203445581930256078a0c9c66b0c5e4a8a06fc1930356106c2f086650c2e1854015804901d2186400380ad01221f1c33185ff04aa086440690f3232622ac06f820709c21e643a78037044e058210cc27f0431037e12a81ab0836012407485c701221f1c30b8615141e16dc01586190cc619941038799262e128c24f831b00be1594450824909ba40fc18a80de840f09540c98615009202443e3802b0c2e198c332841f079226cc539803b231e0d3c4ad41938356106c2f086650c2e1854015804901d2186400380ad01221f1c331904702ea095483b8193204d06ae332802b01d206ac826883b04073f7c0c6864f1df63e940328248835719943d382d3009203a42e38091035607b40d2819b1e223ed401e963c83db16dc43e895709360e0c3f141ab81d206ac7bc883b031e3daa0d5c04901d202443328617005618643e381ab0366069441d818f1dc906ce0d28f108357095415b81ab206a0f9408891c8835720ec92280651412092418a895a815b146c82c90c3015a063c48140ada10200e4994880d232643cc20d829304aa40ec0568891114213847f9831b1431064e78a815482571b740aa40e9812201243e386170c2a283c01586190cc61994003871501d204ac0c983b7035609fc618895d188506ae85681ab1e39064e38a8007141e09540c988e525e20c148619059210242b481d843b0a4a065c84d831f1fe6105c862419396362b1c1648af68257199433186170c2a18640158091009203a43e38a0f032624ec095899706ba4172095c02b040624ec0d981930cca198c30b86150c32024402480e90f8e2394978807b02b607b40959054840706cc048802b0cc6199403a8433040e09c49ef8b1714aa003c10142078cca185c1ab8619036601d4219802b0326198c30a8091009203a438a87c7141e265c9c29627075e52ec16e8299120e586c89a853283db256c1ae8a47162d06ce332802b0bc206cc03a95f5070d06ce30b86150122012450786650cc6186401580e9032606cc18a81ed248a40220f6c6170cca255c03a8727132e046c53941b38c2a1c5433281b312ae01d48c2858d160229ca0d9c665230a40242c695312015064e30b88a3009103a650780e90326228c0d941d7881634fa0d9c00720aa42c417689b3014d064e3e381931146) (ReplayFast.packedGroup 6 0x13dc0e285a9130e4edc03f89732c7a41e425f896c80ff00444c3807f03961684ae641cb8022261421382dc838b00449db801b06d2256c1da84f727761e8c16a817f0eae068608f81898eae05fc0c48fe508ce0b341c6418993420b3424640c180224edc04a801b06d2256c1da84f70f46030416a817f0eae047c3ab83a104022682060c011018214d4298809500360da49dd83b50b1a097c5029451098a072a060c01101824edc04a801b06d2256c1da84f70f4616340d0846108d225dc12f8189038a175c31d83e10ea9071600885a9076a483caa6828d146655244f74189802216a416e8189275605720d0c2d502fe1d5c27240c1802216340609184823f1ef41b68fe48183030404a801b06d2114413340cf802e3532060c011012a006c1b4895b277603045f689b081830da44ad863d136102560d082ad04c900de40280108037157c00883cf28063bdc05a882326f60ed413787a30036046401b809504a208fc1778107145e27b44ac8d8a812b00443d1803717920044a0a93ad0f464dec77b87a70a2e10144178497012a1d5c9db82d50d66275c1e7803717fa006c08c80b504de151c7768beb29da0bca04ac0110b1a06d42d489630ad615ba01bc1e9003700441e79403276e2c7c00893b715c200449db882f160e16043d1937b027a0f3ca0193ad0f4e208c1aa8ab103fa2c6ca0a9565119a20cc5748011078a4f1c35488ad132d004600d80950022047c067401b86ae006c2af801b0022047c1df82f10a3a29144b089e7006e1ccc4a2853d0736434a01bc2f1148a56d401b401b802200dc08f82f1148a147400d8369138e56d417d401b806e0f4c8868357002200dc00d82f1148a147406096492b6a4e6c4a28127010e150c1654011838a004401b82f1148a088416c80c105f507161148273043200dc1d7801b023e0bc4522851d038a0304209822106c609e451685f700f6290c11d8ad10036150c19241c585f600460088bc503da0bc4522851d2582047c5818381006e0ebc06081c5060e0cea0f6c1ed006d0b661148037075e047c178851d052a1d0c3d08a2c8453047c16c82f1148a2c2c2cb822885b30bc4522883106ad09ce01b82f104e2291210cc095006e0bc452293df043106be0c28fba806f00dc0d782f1023e14743e8809511d228f210cc3cf0a3a047c5814037835e0bc4522801b023e147436e87b90d5a00da0d7ca8d023e06bc585401b812a006c129801104320f4c50d8bc48433025400d825304e506c60028668819f0b6451e401b803609741918005023e0bc4522801b010e19a431c85eb028a09740d8801105c215042a683270432033c19c432780222f040bf8fe103da2e120d8c01b023e2c2c00882f10a3a29140d8800504ba021c33481450bd618e43ad832305c22f040bf85410a9a3ff43718ffe8647047c178851d0fa20fe404a42e1823e0bc45228a0b11ea2582136c3a7062d06c600d81b10433047c1788a45000a097404382988363006c08f801105e2147452282190fa225841ec800504ba021c927814511ea06c210cc2190036047c1788a45000a09740438669028a253a10cc219023e238a10cc11f0b3628f20d8c34b019f0b844d4401b823e0bc4522851d019e0c8c00d8a5d06ae0eac12c857304320bc4522883106ce0d943af811f077e00445448a8d14fe2a441968b9d036209b44f193fe8433047c58582f10a3a24f415f8b9e80370c8c08f88e3019e0c8c193801b1592220c08f8b0b00220b0c10c401b8c2a096400d432785e2291417d80c104b20a52191c2f1255e291216cc11f05e214743e8427385e2147408f94d28037047c178851d148a006c139833a819f097c1788a45019e4f341788a45019e0b6441a811f0a3a0bec65983f885b3033c30c82f1148a08c400787de819f186408f82f1148a147416c80cf07f21f441e983f1074e122411840cf85b2047c17883bf148a25845c280ce85b302540f6c11f05e214749a2910c83670ca43cb411f823e1e9c04a910300222a241938323012a047c3d382f1148a1b8422c8831173a160453f839f152206cc16c87010cf207b4092807b0fb6170c52941ed85e2291428e935306e6046c04395e3128a1ccc0f643738f02098a16cc095023e1e9c1788a4507f21b8422c8831173a44cc0d986f10cce097412c8e1f024a2a3424d8685052506ce08f87a70dc20c8c22c875f05e2291400886ff036602545448a9103622ed40b2837b14fe0b640f08ac9226636ec1c083f914ba097412c81250676036c54683731016196c509437b8f4e440a08fc09529ee047c0de835685470494093808f2bd1047e04a8ac905e229144188b9d023e1b8422c8ac905464ffc1788a4514a656d4546411f86461b8422c809515920a8c54882f1148a20c44438a7f173a4ffc08f8a8c85470c8c5488ac91426025446688db10120bc452288431a3e059432d82a314ba21ec3ca435780222f12191c01115120c8c193c1e115910c8e2af809485f7004459940cf85e214743568bb320d9025644187350023033c00882fb0eae29c4178851d012a17044b883230a82153486a432385e2135c52242fb85e24bc4522409585e20252006c00d001600ec28f42f38a3e00ec53180d285e307d456487ad23e108160c78efa834320bc102410f8342043c7b242eb8b320bac0848c9715510bbe4bb823f004d))))) (q (q (q (ReplayFast.packedGroup 6 0x3eba26cc56f09b2169c238888a875f0ebc47795b9004d13068558f7b203e40da055c6a725ba28a2014c089059600a401f803d000e17348598fb720fa1c1426080aa8b9b14ac4df8447210e18147d745cb8dee0aac0d845c9881614ac83e444186ae0c9c52d41f3888207ca2e3c52b0d2a07dc5c445c5864e047a2e0c39903d6053a0fdc1fb0d510a9e14a82a6888311042e0907e8b87170c82342db86ae16f416d82448b87415c22390548b8310ec84c444183e6110422390748b7b0abc0dd91048a1f0d5c0d881450a1d12b625685a68b6f4154823843b209907ce83e9097087a42aa008c1f300210b8e17180108b6b1c5400840b3816600422d9c9bb002116be89480108123024400845ad8bea00421e1c3c3002116ae4c580108b53179c00845a7a5b200422d2c8750021168638e80108b3b210400845998d1e00422cac8730021164e43680108b2316d4008458d8f8a00422c5c855002116262de80108b0f4b1c00845858bb600422c1c867002115e68fa801087fb0ff40084575a3720042187c30f00210dbe1b7801083ff07fc008457394da00422b5d3f70021158642e8010803f007c008454f8a9e00422abc8f10021154e39b80108a9b2134008454b8cb200422a1c97f002115063ba80108a7b2d2c008453b957e004229cc861002114de511801085130a24008453595ca0042299c595002114c634d80108a4317f4008451d8a960042277c4ef0021145e33880108a2b505400845098aea004227ec88d002113de729801089cf19dc00844e58d9a0042269c99500211336a0f8010898b173400844bf92aa004225ec8b30021127680e801089274f840084491936a0042240d021002111b6540801088d34e7c0084467a7ea004222fc92f00210c7618e801088b31e3c00844438e960042212d6450021108e4c98010883f15e40084419926a0042209c9050021103e9da8010880f336c00843ffa6f600421f8cc5700210fae705801087c344dc00843dda84600421e5cd1300210f269688010878b4b4c00843bf9dee00421dbd36f00210ec69e58010875b4f4400843a5a70e00421d0d3b700210e6e87b8010872b442c0084393918200421c7c8ad00210e1e8ee8010870b48c4008437ba46600421b6d14d00210d5e2d4801086871714008433b8a62004219cc53700210cb629a8010865316ac00843278b0e0042192c7c900210c8e3e18010860f16b400842fb8f7e0042179c5af00210bc63e7801085df1f3400842e78f8e0042172c5d100210b862e7801085bb172c00842d98b920042166c5c700210ac62c68010855f162400842ad80222eac9db8b368557378c06c8a1c85532f2c85f422d845a418213cc5dd12a109ce8fd801084df54948d8802a84cb00448a68229023645fc8c4424f887a4272120d12b002108fe2298229802216248a5811b20390866008858905ce452a108d0871e46112c85e41fd8022162434f93fc83f3122c0cd81a19f5211ec0964189868e07d442240c186ce1f4a05cc1f5172902562b7882503f101fe00882d30f4e15e200dc01100fe0ed413781b5047a006c497809529f21d9c387839305560aa40678d6709450256008809500fe08fc11e8977076a1e8c2c680b9039200442d4914303f902e6008809500364eec03f823f12ee0ed429880c10e661b54483815d2a9902560088805002201fc00d80950f4608f40bf823f076a163448380b9023f461400840b980224eec05c80c18482084c364824f14f6084437d40b9896e0b94388936302750256008892f0685006e008807f048208fc11e897700364edc1da826f0f4606d44ad8369012a030408f85650ace0e4c1548a17096a04dc25b875d0171047e00887a3003602549db807f047a090411f8977023e1d5c0c48d670a6a02240d884448313004403f8095047a1e8c00d8977047e090408f8011012a01fc11e87570b52006c4bf411f80224edc1b4895b076a1634a908011017216a42898535011206c44d840c180fe08fc4bb83b504de0dfc1c588ff018102e60d082d4812b00441da858d0392004404a81b5076a24a41ee85ad09ee1d9403f823f047a09bc5179413120e2be48b54095802206d41da89290b5a01fc11e80b90e9a504c8b5407f8022025400d83690312099c10c8667023e01fc49042198022025400d83690312256c08f87a3018208648308a4d0566275c5ec4219802216343d392c883fb2ce4289411f80220ed42c681c900224edc04a801b06d2256c03f87a3023e14dc39984e720b9047e008858d03da00449db809500360da44ad818900fe09bc3d187a726c60b4c4d8819305660ac44eb83dd03fa14c416a875710ae047a0fec0110b1a06d429f872b158225e20f6cc9700210716a04801083130044067807f012a006c9db83b504de1e8c4bb81c50a6a14dc229845712b60da416a817f0e6609840178225018207b40ae8a2f07ba1d5c08f86d50c9a180c0c441ed802200bc03f87330f4602549db817f00360b541b4895b076a09bc060815d145e0f743ab811f0daa08440c441c5802225dc9db826f2c7a022415982af00ca07120e5cfe91fda10f47f841c580fe025400d895b06d20f7453486db21e22a640d88226819f239400840c180220ed49e1407f802202543d180c1038a033c03f94c3025e5082067c011130e4edc2988535019e022203fc011076a) (ReplayFast.packedGroup 6 0x1c2c47e95a083cb006c17884090dee00a43d382d3059a0d0c379867900120c8c19281fb040e111419d9333086611c431293630e560794796896b1e1d081e01e82492c7a1cfa0fdc679001207ec19d820708120164123d1d1086209d2103c1c90a760e544e685bf048e561c39584da83f702ac1ca89cd2a5a521cac38748815719e4004840923a21e241ba838107b60f5c3ab81fb0422017cb1e8a611ac6521c13a82fd1132127a029cef9031a3f6200dc0ab00520d0c94f801b0212172c527844500a609ec1d080d90d4e1874103828301ee046c14e83e3017e001c12782d7104e455499f80571e95093e14286e5049d0a7650a87cb05862cfa141c0ab00520d0c94f801b00a60364353861b04e2172c22282cd0f4e0b4c09184a322ce0a3c14380bf0fa61e744ff8195145e249a05fc0d905ce02fc6674207815600a41a1929f0036014c06c86a70c3a09c413d85cb088a19e400482cd0f4e0b4c0038ff1213241fc02d81d1031e061482b8fb904a240e40ca8057026620342b790f3092e454485c41d1800e11140ab8251031e415a029c0ab0036172c2228a4f0556042435683dd05de1dfc08e85750246128c238803b01ae48a414e812b1efa3fc484c818f00a6415c3fb8251104243e481c412b821204ac7bb8fe920ea07440c7862922f6411c128902e8257081c03d812a823b111407b92530bae269415b82bf0f95006e055802906864a7c00d8d770d5a1aac222861d000e047448c925300be0924111c0852c2e3d4c13e8b42823b006c356877f05de00a40558343059a15d40ec84710bb1006e05582230946231401480ab04460d0c0ec84a303260a0c19d82d5088a459c13d82cd09ba00f41248063023a00dc761828d0036001c6f28157136e05dc16581e9053e2b52141c283040e3ddc7f481d105950d460888b1a859704445584207887a3fb41038f7885073fc47be907f03a22fac2058111160d08e685d8723213d088e055802906864a7c11c861d051a088c35383dd2c7a1114acd9115032606c431f8259102e0d3c24f929d0d5108e613d802906860b3411c805f04922734165837507520a0a165c27b047200a4166805f049227345808343059600a4166805f0492273458091b705210bf6124849f245a159402c8926859757dc14842398052001c10480ab06864a7c2228615222a064c0d8863f0d4e205c24f81e30c463b7c0f783dd0eee15944bc85190e0a080c308880d0fc2177c879823923fa1ad418d848c8407245c88c8006810b080c21e8fb5010a3d32101cf4b010a3eba08bc117153505de81a843d205d055e83f9099207243d47be411d802e0054a98840902ae135417e40ab80520d0c16687a705a602ac50e82ab0c8e10d4218877f023a06dc8e8878909320f5c29f82ef07ba0d0c1668177099e07ec7fc81851f81047605582ab086228743bf82ef005210d41a182cd0f4e0b4c08e840902ef0ad40e4411d8a7e00a2055c02906860b3433c87a705a606c405586ad05de1dfc08e8a4f001209d4092806515b64b7c19d933313ee11c429484ff0d5a0bbc0bb8ff11efa063c0e8905707221d1c1b44177840605dc673420384060a1415cc40b121e07ac5f542858dca420a101c20308163ddc9a88fe884072fac0f58cee823b1ab414281b5039224649ad8019235902ae08e80ab036200a41a182cd0f4e0b4c15c81b5006e02d41da81c9051a006416587d3040639d456d8262840710cc533862506d2256c10142cb806e0a34166877712e6260c1318e7500e2140c36a899c857304740558029059a1e9c16982858812118c8e8827580d6121a08ec0ab00520b3433c87a705a60e8452780d900121f4c08e93df0246049401d8adb09f229dc4fb8275050902ae01482cd0cf21e9c16982e72b1602ac05f83a10012206408e8c0d050b1c7c64587ca83033fc40c28fb882e314440828fbe823b03c424340ab85de439c1d481b100520b3433c87a705a63034004811d015639d421b826304ce005c14283ed0ca902ae33c8009158227dc05591f90e3e290a08ec67900120ea41778029059a1e9c169806515b6092419d8ac1261e047452880c9241a265c15c402982e20bc417382ef0d5a287487381b1030200a42a6830315b60ca41a840298302105c037817105e20b2c1778a1d03620c0c2e28a5100510b2e0b882f105de28740d886ad07420ca42038a51059637ec064838788aa029a1a8c513181a1d520c0c17105e20bbc50e81b103e505c60b8818106a2185488a81b10c7a28742a680750df2143c1c382d509c61024971942086a307cc0c0817106a20ac4181897307590d460c0817103e61714528839b00d60c0c014835106ae150c4f98408873706042e28a5103e605c42a6854b0606019401483510a1a0d5c90e89650a8506060b886f70de6176c0f980650b8a0224987800f0b1207cc2e2840922720404aea80ad073606041008aab10550e6e295840b073502b60568b06873740c4150908e82e3172437b86f30bb6152c0f985c50652047c067841107364fec475876109be03ac205908f0bc22b6c2ee903104a208ec0ca81710ee117860f9864b2062177615087ca8b93171419480cf0a864bc42e445db8dee0c0a2ecd35b0811175e1d0899e8ba348a402c4101820207d41008b468b9f016420445cd83363eda2e4c7610b9223aa2d3cfb5087a)) (q (ReplayFast.packedGroup 6 0x264060849f088a1594925813b044209641bf910d06e1030613a8431093202fe258853e8133231c29f84b1103e4ef2037c00f0bf5011e078889501ea03ac166801b0f4e0b4c0098027026e12640148047028a0a4c04c806f0dc6078a04ccbdf150608840bf80c11c3e5462037d11312f213742884047803628dc1d0833e80530e8408d829515ba096c12b8a37221a285200dc7a705a619e401482cd0686006c04b804700de0aac2e5800924ba1114030808508e2009c09a812f02c6026423886790012125c294812301b202fc143828f12221f4a04cc01b012e01bc2e5804700520aac92e84450f4e0b4c16683430cf2002404284710cde159447384a30236004c2eb829b0472137404c86ad1c8e0e1a04cc029003601bc04b85cb0556497425188e701b20bbc08e40858ade140409b81ce80df011c04b801b00520b343d382d3010a4974282806f22fe28746cb82ef0eee055429f81630f6a1a9420480fb004d0216023801b231e025c22281931aee06c431f81e304f617ac50e81ef0eee25e41508085103620748aa8829040603a412c959b02ea0f94167408583de078c04c89d31e0d011e04b801b0052011c17382ef0d5a28740d8925d010a111492e83a9007600fc6068dcd143217449204085812e011c17782f50d59011e04b801b0052021402382ab0b9649742224047810a002c04b801b00520b343d382d308c6011c0228041000e08240aa84450c2a44540c98d770362205c0f1827b006e188c50e83dd0eee1dfc4bc8dcd0c221c141018101101a224c35a86b9163607d45cc41558a0a45cc29f84cf0931011e042800b012e006c01482cd02aa058c0238445136214140cd855082c750844e686ac808f118c007840902c6011c005800f088a497428295031bc60cbc1eb828a82c70354146844524ba1414121950282ab025c042801b00520b340c98d77036218fc41d80e3139a10240f782a1140e04020a8c19b1da9021604b801b005200f401d803f072a021430a91150326172c6bb81b10c7e20ec12e8409143a1dfc14881dd00b22862042c00f012e006c014808524ba141436282ab022f44e40aa40a79f72066c82b4085807600f41ca801b00520b343d382d3014e0cec38d8151010a585c08b8f5282a300ec27840a78cf2002401d803d072a00fc29f8501014e020420440a7872a13c402c94552272125c97d8085000e3d4c13e8156812f006c01482cd0a3619e43d382d305e21bdc19183250de6002404b8151067614042228061014e247498783950b9d029e2228059094625242388081088a046c06d817900260e5447583d502c61ccc11c8717014d058e3b0840b0af60f04222867902c62cfc3e582bb056d058e030807302c60ebc72383550e261dbc46688d310121ff443581ad098605042a481d3166d054604b867900121bcc19286f705e2006c0148343059a1e9c169853f088a02c40ac81510e42073c09b87b50ade186c33786af09462f7c7cb41cfa36a03b44d44151888a05440acd2e31b3a00f40a34151888a018429f8151074210e46b188690f6905464738b96828f0f5c0b684788163006c37b8097088a0184178891d261e0e540e7409780520b3400d806f064a4974a4385050a7e025c25d827b114a106c19182f10dc2058c28d87a705a602c408482710e4205440138073025204bc3da886905d20ebc1848bdf06aa001c0a38b8d03ee33e20a3c15909e621e43ff81ad006a085c408881310521fec16b81f7028d056645c81f7129502c601482cd003601bc192925d290e141429f809701570bc40e74097939a052c4ce401b8156006c17883250f4e00a416686f70de6025c0ac80b1067607ec4738b3e83f70e849328239134651142d54159816205620c1c01d015e16220acc1f703d601644a48bb705760ab2058c33b0cf2002428d82d30a064ccc232847108662b042188125032a048c04d8a4f0cf202c41d0862502b20ae45278c31030607ec0f58ce683f72fac5de8bcd110e0aec5e18277176105660ac8183040e07ac5f581fb1779081e66f8c8d03f7050c2654183854a2f9a0acc15912fa342a0acc58108fe218c46a81830ee502c6091809b0cf223ac294876107aa102c2bd821308fe1b54431871302b1025e055801b064a1bdc01482cd0f4e0b4c29f809702a2111204bc7a705a600a4166801b05e21bdc19286f3015614fc33c8009068602c404b849901d612c40ca40978f4e0b4c01483430cf2006c004853f0dc20bc437b83250de602ac058811b00be04f4473811b02121d842a283d5012e07960e5818503b3169c7dc409780be00241698825007a13542328097004e58540ec81cb0b021d7c0c78167164e1dcc46a88d710c608e423b81e5209a426484e825704a205dc00382a11afd079621e84eb09d23a543fc41d98b023cdc0b38b270ee62354431847c827b0e541bc851e8163048c0ec80b1290e2b6c25140b187421d846df82b307420f542c0828d0a8a02c404d853f0cf2065413084b12c2a0da4925813d0f961ecc0b38b270ee6235c3f28563166d054633c8009024a03c424c827509622ae4a4340ab8cf2006c00486f3064a0c8c37b82f100520d0c16687a705a607ec103844502a24744123806b0a7e0ad4055415180361bdc01487a705a60b341a182f10de60c8c19281fb040e111420481e50a7e39d40a88ec304c6) (q (ReplayFast.packedGroup 6 0x42da08ecf1d21020b1c856883b13b5038607084cf06760ce41938e9b00fe0474012849913b60194124917f065207b425286fb00020ad423880d90a5104764ed8ff3031e097482c40e1835e3fca06dc06504c902ce0fa8b6481170d0c240404f8e66144411c404b8212426c788909d009640d2018c0b301160384172811d011602cc018811b0a9e006c2fc8d2f01b6013c0808a58806304740188f7a823b022c08e863d028201d208ec0b30362022a070c12b00e9036e059812b0117022c08f82b1064e06a40ce85c30252056c1b385c6811707cc181803101663dec855811b09360b942a790af00361b942fc8d2e8063036c018808b0c7a48ba045c11d006300c409a829f0466036c08490ab098218ac40e8829019e45ec0708273011614a40f59354826b036c0928135029606747d7414b826a052c21d819d016604ac7da414b826a067409441358062042401e813503e601940a58417025e009c0458155088e42f431a80e082ab00f40f98065025e009c0458031021241fc31580e08297052c0c88fe8829704d422381911fe104d609a814184ba06a42db4135816604aa08ec0b3036100c606d8031026a02cc0a0902f088e10ec81c90350c7a491408e80cf033a3e7c01e825d22f2409c0cb8fd8828340bc1638ef8826b0494031825503e639d419480cf026a04a401e82510b86065c74f803d03e6052c2238e9902823fc20a5c03d1cce3fa40a0c50b22f248dc19384d8826b068c12885c282533ebc2238fb88063036c0949037024a192c05981b1049a39d412890ab019e3a4474985c3031e3fbc286850b21660c3c313803100760e3c8bc85cc8063001c855907d0c2604244158de7267e00c48aa85f9113a006c32886ed216904ae31e81b0825307cc05990370c7e06c2059c12b019e17142a582e50dee161c37a82f10b8e04a403a81251442047c20880f7026a1d8441b840b033206340598fb10da23faa095c11f05620c9c172830303e60194157801b0df645fc367812b03ee2e442dd8b4305762d3a095c30303e6019417282af00361bec24d812300761a843d382f122fe1b3c09a86e10b8e04ac3218571167e342c091809b149e16ec70184e72a9645e41d1837f2a020da45ba831702821c4c0f381c0826b23ac2dd8cf103ee2c145a4412b824600ec06785c5049a095c0959179206e029c7bd8dd10b8504ae0678a4f0ee104a62a582e50dea15e42c380650c7a096c18980cf16020a9a08ed32f0825040631c81b081d317041d08761147e2852066cb3d17ad02962d6854481330bcc02ac2e505c20c9c29f401981b21be40938125011e006402a84cf09aa111403585f080ab006419d8127024a023c06c942101ae11140218e75118500660938125088a006429f85d50131006604780d90082035c0da80990a7d004e1ee81c3015e06d406c8d6d0df21d8c26a811b0a7e0d5c2b586b10db2006c06680a500f606542d58133025e4ce4074801900260152074c01b06ae009428c84a32aa61b7c11e812b213241fc81c80071fae3df2052c4d5014903360d880a5a8a201ec27f40998df21d8c56040558df628dc621402989aa0cb4399815b22361dac37c94010ef606f49ad810907860ef458e4013946e1bec26a8d2f019a075c84040018026000400284028003004c0928343094a048c049803b003600a406b84a3024a01941a184a50246024c01d802725be000402a8221044a026428289bd07f5026625184370a7e20b435240558686387c04c90ed0f4a14140bf8c0d0fa5000609281230076128c032827b146e0d0c2528093004e4b7c084812f149e015470f913d0f4a1f4c1f18c0d21d208ec0ad833b000e123486282d7104e455434c90770002424c8198de92129015612b824d04420d3c658815b06760d8450a82e7091a43147ba907100aa40b2014c01b146e004c251812500ca0d0c2528123012600ec01392df0b5603a49b18cb1025e052c36a853f0a220fec3108c55049a0d3c66a835920b9004e00d80f50052004c052811d004a04041ff85c0823b004c0a280e9005203d41828013028a03a40d8863f01d600a40528343093e159486e80f501e2006c14990c50236096c12e8195013a04d408e853f10e2138418a81f903423e847cc831f1f9504760d885ed000a0b3419d84dd02fe444c2ae80a30fa5040600d83050049029600982cd0f4e0b4c052849912de1752052c01300520b343d382d30ad2030405240e986860b3424295dd0391029616687a705a615a407884f9092a03d4075801b004e2e0c21c871b19862c04182844e802703c41a182cd0f4e0b4c00985650ad204cc2678b83093d004e01480f501d603c41a182cd00361e9c1698047007a25bc08d80270026126404e8025073217040f083bf068d027609481b1028a096c31f825d000a146414c853f0976147cb0a80e9013a0c640038ff31fd218340c3409d88f624e4870818f1686029404e8fd91fda3fd4150820a81d334bc658836108f5011e07580f1024e2124020802701ae06e40a584990a7e11140a2891a805303d407580f1059a006c3d382d3112a01bc0138047005203a40998499003603ec1a18133088a051428c81b10bda09ec166810104b2387c11589fb0fa503ee07d81e28203006c41f87d501f71b8c14940e9803603c407a802900de011c0758027112a0d0c16687a705a6) (ReplayFast.packedGroup 6 0x56c76d8dfb070d0a0e58380771da90a0604c87a703ba111418185b90c864974975816307f209f604c836517ca059466342778f4e09c429f82e484eb506c04c42718f4e1202106d4f701331e9c1308653060e0834050876103f60262106c2610ca61e9c6ed82750ca60984138888503f6117ca5b959908c61b2c29c94ff034606048f98319000a083213acb070f4e0b94138883b0f4e09843298ddb03f601dc29c81d325be140c18c8ee484e3194c13087a7294102664ba809884d71bb47f842659a6e1ea469a42619a5e2f6c673410f821e3c9a12fc101097905160a2810125e909561628b4e849f1be42b5424387860b5211ececf1eee10fc7bc42358562019c424813d11b900f61b7803d123a58f48e84231896612bc29f40bf896a02fa112c33b0881087e29f8030843b1bd42404133852a04ca10bc2170dea120410e80d9257e085c37a86390386030c350421d8df2085c37a856a842f036495f86f90c7206c410b825d156e0cb419c809b0d1218042d7830b06c61c941a19421024e049404780d70d02003c6b294b2842f18e40d886f9092218e40d880d9257e0f2c10b86890c0216bc396867305f6021c10e825f043e0ca42a1421f8766036437c8343024e04941c4808f00d213fcaf4421d87661a2406c830d05fe5084151421781b24afc31c81b101362ada099c9df0265082e3d382e4841314fc103c5050889080e385809b060507fe0b38ab083fb0ce408f41218b7204820fdc3b106461b2c47681fe83f3365441e8bee83cf305c61141dd85e21bfa0ebc4ad0062264448e846083a70c8c1cb41c9803603720e3c425032612f20e1c52d0b5d070615882f10ad5036e56d80db1439034e4e680d3072906fe4958248837b06a409781ce835b08a40d641af80be127206dc06501b606b6987836c8353066c0ec403b8dd600ea0d1cfe913023b920d0c1e903ea45c43dd8b2c833f3f0c3768fb8833b3ebc76a843f1f69065e04f8b2083230ea4043825b04ba4e2c00d83f882a305540a841818652127a0b1cee51fe2112c7f4409f9536027c58f415f85e60b820aec11d088a001c48b81e30412183413f862d0f561a1c3818705115225e43f08617043e1cc20a7c6fb000104ce23d8c3081f719bc35740f381b645fc079801b0df503ce922917f0dfd037637881fe81430ac4170406f94de108a001c00300de28dc4ec812480df026c00186e1020206c431e80fa80071b8404d800300de09740a281b104b6095482c90c528a2001c81d90c30a7e138418f406f9d36009451b803b00ca45fc86387a7059a0b4c4fb403b8dda42da001c09b01421ccc09986e101ba1ba437582a9059a0d0c51b86e101e6000c030892b0301000e001800f007600f403785890916585c1a340038136095c003827f1d2e050483f810904a2055c83b811b092e20447a988f7012a1fc4b0b800281e7029c01e80f2828301944fb917e82671b8412e81450202096c12a84a90a7e001c27086e320b6432418f903c81431b8404d83cb01b204cc12e8255028a04040d89451097e28cc1bb837502b60d2c4ad86e301423eaa099c6e9146e0f2c040907f01e6095c1288369000e40e418d9077101a43cc45082352132126c7be40f3a0ae029c0c7920f1fe1030e29f809b810e00a2026c6eb1e4900a6092812702c605041968339009a04cc0ad8041038603cc0da82b10742030c04d814f005212fc288409b9afa1bac3718f2501363c7a099c339065a05040b1804d026604940ae8007085e3b540a88191006a126c12986991e223be4406863700ba1f720aec32d0672065c0ce4133891204cc0af815d032206760828ed483231ba478d415f84b205460a88efa809b0ce402684890266057c12c815482bf0ce4196804d091204cc092812702c605040ae8445011e0ce424d8a37033e036411881fd01ad0576092819708ba126c51b4133824a056c0ae813302be0ac41d08a0081370d0c24b8094809b0644092812702c60504196810901360104079814f0dd2001c015804d00a23fc42288fec829f0ce40ad80c307420cb41e181bd0386050408483bd005212fc0a793e7088614541c6848d0eae401204dc1270136058c0a0832d067206640ce8cb1032e06841e580d9172a34fc0df857f073a310c0e0827f05ed068619681970672067e3998170832f04240de83c307fe50841d081c7077a053a0c8c125024e058c0a0832d067206440cc8197033b04940848007085e00ac24d80511f69065e28883cb28421df20c8c71302b6010407983a1018628cc34e851102121ba400382ed0056013410e8fdf04a63fc2016c095175a4e5a015c02d0d32203c0154155833206947d2414b833e242a0a0c141010e049c092832d008203cc4ed4141810e049c0aa814b032205040438e9b024a1564227808f06d256740338027066604dc0cb82cd0fa60d0c45a8af50add065ea1e8a991e5e06647e6414b810e0cb40a58dfb07fe0494227841f0b2a023c0bf893701ad0646043816384d604920aac087065a1de438d844e8283021c1968141089e1c8404381250282113c0339421024e023c06c87631d36009c06b8137061d050619c808702810286050810505921b020a5c339065a37ec0a08559089e0fbc9f3817e8283049c020920f13b504d614a8281158d047608e829282532ad4559809f150d047608e9081129a)))) (q (q (ReplayFast.packedGroup 6 0xa5c5fb408da1be07ca03bc229088901a6222806903e614fc169800b21460204114844512de07cc1a1832700361bec24b8825010a0792034c00b2146111402f80532c7a4c3c058803f0269014e1b681af261d005e4ad83691191002e05282d5002e002c052841b0a4a014c29f81f304b6167402f930f023e47cc37882a680a7029402980ab0901014e193801700160294029811f038a0c9400680372c7a463c04b920d0ea1014e052800b064e106c194841d002e561c987827b00c6017c03084a305c21bd40e58167031e232412b80070836055c21e81771eee0116088917a802f002c20d83292472005602f81ac8017106c3f681c70fda029420d8075000a0b54005856504620fd40c0400b8fda029420d800b036a15b40ed8181002a1bc4a378d5f160d002e19487ed083601d4002865d0ed214fc19380a50ade11bc195800b09aa02a4383881703a6005c35480e3058219844998196802f106c40b84ed0346005c02281110479011603b841b0fda01d4237832b0e0611c429f8327014a1b8424b81c9072a034c08e804314563c1c0a881e302ba0c6c2068253011a07ba00bd59b0836205c27681a300ea14fc19380a501be0fac8f0400b883601d429f832706521fb4002865d0ed215bc20e80a509ba011400b800b002a0432005c41b00ea14fc19381ed00160ca43f6841b00ea001432e8769014a1b8405886f52c6a08d408e806902e61fbc02940178016005c237832b01a211a40a9835d02ea0da497b83352b3a0fcc0ff81a281a325e4237832b0e0612ec00284c9002a13d40e482e9160e0474a468609158e034433e891f0775034658380fb158e1a1408e4045883601d429f832709ba0ca43f680050cba1da42b78471014a041c02280d1004e053409781a302ce058c094835d02ea0964096841b039104a6a7b83eb07e204a20b1c41b0fda04360e48077014a106cafd810d04ee0b02086c2f10159011620d80750a7e0c9c26e83290fda001432e87690ade11bc05280450082119c0b18077021a0724afd80ac821b01dc1f582f105820434026937d2bf613f4357416388361fb405281c9025b24e411b40a5814a106c22280a5021203e407180a5024e0494096841b109206340d1412d814a042410f812d0902038e20d86e10dea1bdc0718151023a0964129800703de09fcb1f412d814a03e420d81090dc21bd437b8125024e078c08e88490346081402d825904a6001c41c81ee81c3087410f40a58836087c096821d09021bcc012813b1192095c070800704fe0944052815681c303d407040a5843e106c096821d0276232412b800704a212041788109087a18a40bb8163149e072c07080a502ce45ec7bb41639cca087c10e84810de6009403f803101020c9c04581090dc2056404281d9092e00d42008f76827702040c781bd039504b620d88e70946038610f848105e201fc018808b12de01ec08d813d172d025e19c809701c104660fd8323051103e6240821e819f03e40678b3681f313340fb8bd681cb06e4019868b03b50356194851713da00a41f680d501e2225407c8b0105e20ca428b80e501fb03240ad40e5875204ec54b940f04da159c45d80c281ab0ea4580802905e20ca428b808f01a255a4a7880410086208c2bb8099143a439c00d840501fa03941bd8e1b0716186c0b1402987f200a41bb837f07ed00a60f682b116020c9c17283290a2e023c01483a707521054399963b01ae003c06a811902f90356194851703da0c9c39982b1028d00a60f682b116020c9c1948517011e04b406a80d7045e010c1fb83cd248200a4932816384da051e1c384da80530f3492081ed064e0ac417283290a2e27b41b38029000605c437e849b034606140ce412d83da0ac458093ad29e203c407c83f7079a07b419382b10ab6155419482e50aa6107c28b89ed06ce0ff409d817f0233155c282838712f103f607e95a30601039607e83cf2b460392087c329253e0d4c22240998dde276203ac45b00e901360878d2f01321e9c02683f904ba099401d840f0d5901360878d2f0232051c5838077009a04b20a3c119021e34bc3d38481006214fc1328145040e04b40c681628233043c69780990f4e046458382e509020994196840f074a1ab41d380c28233043c6978147023201363d3804d0dce3c743778f1e828f043c6978119025b1bb478d410f813204b40ee86b30f4e1c040a38275041a34dc0c5823302f609a41aa836526a6331c975812503662c1c08782d48317098c133861d06ce482c3858509077e195a0bdc45d0c3a092cb029131241504b63338274821f043408481c1065a0edc4a080152ad23c9c0878ed5031604b4772859b02f5051e04c814704ea1e9c26684530aa615d20a3c275041a02643d3827d099a120408d8083065a115c1df81dd0d66349469b8d270cae151c179958b028e331a13ec2750f4e0c7404c87a704fa0fe41b3846902b509f604c83ff089909d604c87a704ee0d5c0e083b704ea09f402f8b0100660f8412e8367083e154c1fe81dd025a126c0ec427d84ea02643d38277076e070437083e325d60a0408484cd07c209741b3825102b604b40ec850504fa3e447c493111ec50a0613a8099050209da141d53104910a0658381c1144d09d604c827703821e9c1db827506ce04b40ad89ed05020a0c2668285033a20ec0c68f8c850b) (q (ReplayFast.packedGroup 6 0x1142228081009645e40ec84fb006a1e9c169803300c6041400b800302f216f400d403b80621114029833b008a0204025917903522324031851706ce1ccc01d404b808a00c42228035059a01ec04080530676060c312817908320ffc00b40458062111401a82cd00f6014c19d803303ca072c0c788c9008a060c31280132736013c11c8003003620c45068076802700c40c1807b059a1894a12911d0026006c2d9404580a600c40f2833b0396063c464815b06160d9c52782390062111401a807b00a60cec03b804b0d1100ce0228053088a00d403d8033023600c4178832501020cec2ba847110b601dc11c80710e6500ce0228445006a014c019804b8432006a019c045088a01ec0198031006a048c3d382d3059a0204029833b00c61bec24b808513e215bc0f285892c49011602282f10dee012c12e825b00de022c14a803f0a4e0f94611408b8096022c022406f84b6001a025c125024e012c1298175031e066c0d188490339012e02286f7023a1bd4084804b03463b7c0c7817504b205cc0f78649000d012e0928127109201bc0ba8259009501be1aa81508097011437b86f50212001c071804a808b037437e80e1006a047437e82c1008a05d412c8063014200c419d806f011a27b42c583670b1e049c4bc822f0eda052c0ce406f80de085a046d3e3006a0b0403180a10ef201a2045c11b2c6901de5d680718b562e5a031c03106ae022c10f403f891604ca01ac2e5010e120429f8357014200d43848b96806b00d404382e507f2120429f835703821b64040910304ba27b40ad803b0a0a266c1c38ff7030a3efa01dc15b03ca08e41c392eb02de03b201ac481007600d404382e500c614fc1ab80a1007e2a645018a14807700d404382e507f21204881853f06ae028428b815b13da05c201ac08705ca018c0228077007608b433c8257001201c424095472206154c20f853f06ae028428b842307fa27b415590e70d5a103c003819f0eaa00d437689be80e3018c043807700e20c1c0508063010e1bb4978848120fe108c1ee88fb04c101de022825d02021b9c82d407180c62a6437c80870ad603e2034c85f07a9018e17280872112017c03490a3087a42fc031805f090214fc1ab80a10102066c8bc8fc280d3141407c405f80be26647fd8185031e418412e806900ca09247e1406983ca00541db856b05620a0a02fc99900be154c01884810a7e0b4c034896f26660ac403b899b00e101de018853f0a6e2e5a02fd1d100bd01c601884810a7e0d5c2b586f9014201c41fc405f8062120429f83570ad61be4050805f172e01c688189ed070e433a02fc0310902017c29f406981f20d5c050899905a63fec2b585530ab606140c7806303b2089c1fe8367149e2e5a031c25d20c10186269802103aa06d4158805b007a11140c9805880b7141412340458f4e120402d846700b6011410f83550f4e55544ea80870cce1c6433c861d005e1bfc0048729024211141468071241606ac187405b86aa016c3d383f915320c1c05092f1172d016e02283550f4e1be406c821f010e016c348806102be0d543d383f9172d018629d85231ada2744092405b808a0d5406c86f90f4e0fe410580c307d22aec0af809703c22dd41dc8e851b622caa022c7a7049e1e9c02d804506aa0fe454c405b86aa1e9c1fc806128aa016a030c061065a021c333830280c31e9c018853706aa1e9c1fc895b00c21b1c0e14061808a1e9c1ab80a106aa0fe459f89a706b6287a02fc3f900b70d5c0508b96808b1e9c17287a706be0d541fc8357008a1e7ca1e85351bc20e0c0e9805b01b2079c1f38c71057e31a202dc7a7065a05141af835507f21d9408580cd085a059401d826b07be13ec1874045865a1e9c1af835506ae1d142818507008a016c19586bf21b9016e22f835f06821c044a987f2808b4a041aa87a707f205140e583e7197a05945eb403f8df20b8201cca15126203640744015811a00e4012801b093a0054222403980a607cc29f84450cf200e402f963d261e092401f800d03be088c00340398cf2014c16a804503e614fc02d806902222c6c01c86e9083a53ec2228b0711ee4c3c03180612072072c0b3917a80d33de421e8f7c80b741fc7bb86e906a1014e04687a705a607cc1a1853f064e1114084808100ee006c01280691192094412b805b02b2073c0ec87b503721344003827f00a600d483a907f205e1ba402e83211476420c14f84971eed016e0f9808d03ca072c22280691192095c12880770036009408487a705a60d0c29f800704fe014c732907520fe40bc412805b0c5237a4841849724ce3dda034c13b0889014e0f9808d021201dc00d8025088a14fc1a187a705a60114029811b007210f410a827f02ae074412881cb02b2029a01ccf79088a42643748069000e1e1401c83e504a22322034c44504ae09344648dd102ed014e01281f3088a014c7a684751a5e1ba484c405380f6123c091860b01020c9c25d843d11ee34bc0c38a37000e125c12b8825010a1c32022c445008a01dc0294045811a0bc40058445003600940348045007a28940568f4d08ea41d2034c08d0036009400586e10f4e1114084813b00d223247bc825104ae001c01cd075206a00e42004045811a07cc178800b0a7e111416a8409022a00340e5963d0112059c7bc8063213240d49088044812f) (ReplayFast.packedGroup 6 0x40c0845306f6001437d8385005610a400e926503720b841788a11002e1da42b78095026e007e03b84da803b06e410986970d1a09e200cc329000a000450882e105e20b7400b86f3000f01c404d40058056001c00283dd003e006400b8035024a049c0148b968033001c002801705ce0f7400f8b96800f00041968557084e14842d485a50a9a152c03a93070b4203dc041817924e50016015800106520dec00b8007006a0284092812701d600a429e8005003208bc06b8721150900660008329005600d40508127024a03ac00c80f703da156c20f855305ca284400b801d07fa026c542828f10a60cf40bf401da43e08841b18a4b0476060200cc00104c6010c0128202800b00ac00b8007006a049409380290a7a03dc19480a10f0e07b4172800106f62844228800523e6043c938872f00ee00e486c40078026049407b80eb024e001c3e980d90df21d8c1948543005600041bd8a11006216ac11780d7001e1c846b280190d121c9416f84451992085c9bc865e803300ac000832906f6049c06c8a110b5608bc09280eb01ae1c846b2800f0df2294400c8495003a185422240318fa603643b183290002026c33c877f0e16214c00480310c2a11444c7403184d2098c1988368800f00ac00b82ef000e05fc0188c0d0d5900c6177800106520dec00b800702fe200c00f809b00260d940d340078002021c177801f0f4e00ac000832906f6049401980070d5a0264087803108a203f454b400780020ca41bd8017007e200c3ab803b000d00fe000832906f6056c04d8a96807727040f08beb17de2ff4a828bc8800f0494254849b000d00ce1778033003f00ac0008a1106520ac41d0801f0a461ab404d4033802e0cfa018c12501d6049c015800106520dec5088017146e1ab44d6828d051e0e8405e803112d20354188403182b6051a015c0010652284415780e509261634211914b0d1600ac09280f70062114421493fd10a600cc0f88739007604dc09c8041079200fa020c597002e2e5a01fc7530fa600fc131826706e60fb417c403f847658141b2834c807700040188429055e0ca424993fd142203948a5868b00661ce40f8802b024a114407b8423061e129c1be802f0fa64f9c76240338ece12dc187403186520004249802b024a03dc50882af06f6452c34580c508d6108c0c082af27fa11743798f6f1bca19b436a865e805708fc0004025a65a035a00cc6ad0ec612e42b7401789ae0002003c0012346005c00c800700263b94019802b1df6000419c8025030a3b541b18030804b005c00c800700263b94019802b1df635f40008339004a0d0c1668127030a3b5402083630136056c04a8483088a18541d0866f0dee1aaa019c355040900ae77d800106720cb477281851daa00ac3ab8f2309da090c0ad8367168100ae77281851daa049400081fb07ba4a049cd8f21005654c407783a1048614540b3839080570f74093812500ee0b9c2c18028800f0004003808712260542003c019002e00ac0008457024e000412c845704a63be40008457122e001c02e86371e0e04944248ed50066214421040338c2621dc8aa8d9b089100aea3d8000804b00040dd81b900fa35ea00cc01700e60064012844504a609640398127024a2124019863700a2000408495290fcd009600c818d002e01440128259000e54a4129802a806706647cf402b8002042403c87e922aa3fa47ec802b04de015c0248ff308e609ec95f8ff4806307140ad402580e6111200cc1a50031007606c95810d1100660c68fdf00e60494093884902a9005e0098f11024a049c0c681991fda21247da4013810e0002001c6fb0db2358a000c0310006006401a808100f61e9c16682d3003a06540dc80bf02820304187801b002628840798adb0002036400b85288027006401a87a705a600740ca81b9006202fc187801b059a000c06081230282020419d801301ae036400086fb0322006400e8195000600c401a87a705a60b340dc80c101020cec009885b172d004e00c80350f4e0b4c00e8195037200c405f830f00360b34031856f08de000c0a092df00f6148c009873300021b5419586fa8027006401a80132841007600c80350f4e0b4c01882cd0006018c0dd80eb08e205042524019800600c400c81b5056201fc0938125011e02ec03580c1004d0066001812500d6049c03f803100320abc07280c10d15006600e8003024a126c0188019004a07b400d814e804b049407a801d0006126c0938031064e0b3429f82090052017c2dc850313d214f200ec003024a049c03f8031144203d410c802510fa0b34014801c804b000c510812500d60864018833b024e225411785d4803b000c092806b006204ac24d88af0b0a03d403186d9107601a402f40178df2148c88e83b9146602bc5ee4003806200cc00181b1002e0aac00e83cb01b2040403188e70946060407880eb0aca009412e825b0236065401f911d013a066c01c812f1f7500960188033000604040c085650946239c0d88017055600741e580d90df21d8c08e8047284200e200ec017006200cc001810100c647cc00082e0802f00cc12f800380a608640298045088a02040188035059a1e9c16980330676012c8bc81a91192000c1b18017041e00ec00d80390049005e0408063006200740dd94c3010a039c0498122800700ec01880530676))) (q (ReplayFast.packedGroup 6 0x400581bf0192561a002c49100fe06d4235801104e6007c9999441003208c400b83ff077e26bc002401b8046003c00d8beb004208046784023801e047c0f6801b0a36090c0118025004e0bec1008d0c804f002c00787d323c6002c00782e305a10096121811f0a36006c01184ab0f1a0dac01383b9004a139465e8201001d00968f1800e8047003c25582eb004214545fd8bfd078e0dac5df88031791006e0f4800f8652000401180290f1a0094007801b05de065c158849106f600d200dc3290002008c012802900361314019401b8652009428b83290002003c236832d0069003e19480250a2e002c000802500521e340118b07163600b40188b130b4600dc25d8197163e00841ff83ab23d219fc558800f0c1e24ccab2839f003623345d3811d11b62b544d48790806f000401880359626002c0008023004a00a43c68b1b032e2c7c587806d114e2b82018c00100520094011878d160e00c419d8197161e01b42058733132e4212018c329000200a40128023006200ce27b809e80630004011801b006200cc08e8225161d00ce000800b00462c1c0198b1a80630004005802300362c1c58d8031006719fc58f40318002008c583840b0a564232014c0011642002c000802505ce14548cd83d300462c1c58d8b1f0cfe51b4940853105122c4c18e8b0f098e5634570402580022bdc012800b00020f8c08b402580021b4a00ac0250029000e000800b00050076005825f00290066000853f08d60abc00c933328821644a5b801c802f0ca400580010a7e0abc17087d328c658f400b40238052000436980228053000400881cd00470004011802915ed00be194800b07b20ce4115846b0b321d9441284d12492161c00a8e7501b6098c13383630e1500a60008c0d158e0d941e68029143651b2014c00b00022c6c89c82bf15a9008e01480230002160c590402d801600040178b1a8053002c0008b1b0052008c2b9802d005f1ea458f402d86520004ac592eb00ce00841e8878d055e11ac139802d071600bc169849106f61d5c354915b1bda028c44f402d865206dc28089b8805300c4016878d001e1634169800100160ca42c6846b04e60e3c014937d2c7a0db46d69209295e126c00e85d280530ca4005800108d60abc2508541288213e421592b502d6032c0144031805a1e341398023001e1634169802b065211ac15789f1036a22040819440805b002c00083290f1a2c6c3d4821b0a2e2c7a015c00128d9003e00086a9001d00a615782da804f002c29940258676075a00fc2af0489006615784a68017000419480190016119c01482d5003e0f84178851d06ce0b84012955503ea0ac4193867916ce2d4c2638b62803f0ca4000802908ce0b54013800b005a0ac417087a71a16007c015803106f6006c01e811d197a164c4a34031997a15844c48cf0803f009c016801f003100b68f08018805300a428e945500570064013879a8053009c0058029038232f2014c019001602ca013c20100310096194805480330004005801915d1008e0008af68033000428e8af700021b4c000851d15ee006400081cc8033000401184670a3a515408c866105aa00641c985610a362c3c0898ae080470ca4000846707ae40443c4816d299a06dc193840706f60b8403f81f71536164c01e813d016e1d4400340198002119c58f400b8652002c17882e107c2119c19389ed083e156c15883670aa60ff400c834903ea2e245ae81431f7d0066194800100160bc417082af0562119c58f813f1535002e00083290636119c00c816115ee008c16a81190d5205a43308b21111207dc5878a9b0016101a011c3290002006457b8023153606d415882dd092201fc0f58ab1007a016c22283290562124403f82dd036a016c17086f500b1008e00081f715ed00668f083290402006468684671a160c6c15882e10f4e008c64a83291d860ac417082dd03d22f5c89c8c69057a308c4e68037018e02d422c83810c4a21640a489ab085614bca5886f70889008e00089dd110e0b541c78cf0803f07a40088bd680170ca400081190eae0ce4761800b06d241447f2883b0122084200cc001078a0c8c0fd82b105ca0a245018408801304c40fa8b89000200240fa8019009a51b45ca94550cfe22c200cc00100120f1c16a945523ed002600480b30afa050c1cf81a101fd0026000857d02860e7c1e881f516ca03fc44381890f4e556a002c019000a002433c85b4800b13bc23582af06520c3c0028767002d00762598017865a005c25e4019896612f403a832d002f111431c846b0b0e11142d881b0802705fc7fd805f0672059c5f5400f83f205fc3ab8ff8800f006c08e4005939e0b62001c32d00c1000600082b1000a005c5c8800305e20b345ba81e1019d000e00082b10056005c01a8125024e00a459f400180020ca40028a11002e0b8416e82f100061bdc003400386520b74009800505c20bc40008a11002e000c0078083024e1b0c5cb401386520004075847123160492001c00300260004092849508b9000e0008a11004e06e4002832905ba00ac00c81810df6114c2148127003a035c29180250bc60ca416e80010302114c1bd81270406001437d838500564994001842927f60b841788a11002e008c1a29145066e00b4002832905c20bc40008329000a0e141bd8a11002e007a012c32905ba) (q (ReplayFast.packedGroup 3 0x7d40074001801e00041588005227247da002c00f000a000415881f504a90016007800b00020ac405c4003a3c2003a000c00b001e0004015913903ea09545ca40018652002c0da80031d8607f403f800122b220bc2358da104e61094a7d8241104a1c2c1ff94210fa600743ad8591005e04ac36b4001800a00040058003001a0224032963d002a040425140058652000c1c7801105ba090c25d8005002e001c2af8012802300040058021022d000e194800305b90016005800f03d2005c175859e8007006c0018491000a07b400883bf002d00460018011002f479400740118016003c17583ff0022001c0f4859e8023) (ReplayFast.packedGroup 1 0x900021e9c21281ed0df20ac4001802b000a0f44003958d16b900261388000800f002c004800e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36297 : (runProg 6 (evenMask 217) (s36297,get4 s36297 0) p36297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z7381,(R u1 Z3 1)⟩,⟨(R u16 (R u12 Z794 12) 16),Z4536,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5422,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6272,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3737,(R (R (R Z7743 u40 40) u98 98) u104 104),(R u84 Z179 84)⟩,⟨(R u24 Z1111 24),Z4730,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1950 u40 40),(R (R Z5581 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2749,(R (R Z6572 u40 40) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u103 Z344 103),Z4007,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1343,Z4869,Z1343,Z1343⟩,⟨Z2222,Z5745,Z2222,Z2222⟩,⟨(R (R Z2892 u88 88) u104 104),Z6835,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z562 u76 76),Z4227,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6006,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3201,(R (R Z7148 u40 40) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R (R Z7545 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u84 Z920 84),Z4576,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1788 u39 39),Z5460,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2574 u98 98),Z6392,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z262,Z3797,(R (R Z7774 u40 40) u104 104),Z262⟩,⟨(R u24 Z1155 24),Z4769,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5622 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2778,(R (R Z6616 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4043,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1370,(R (R Z4902 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u12 Z2246 12),Z5796,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2972 u60 60),(R (R Z6860 u40 40) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4314,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1508 29),Z5209,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z6066,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,Z7222,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z7611 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u84 Z969 84),Z4619,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1826,Z5502,Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z3854,(R (R Z7808 u40 40) u104 104),Z287⟩,⟨(R u24 Z1209 24),Z4806,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨(R u103 Z2816 103),Z6692,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4152,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1403,Z5098,Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u124 124),Z5848,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3021 u60 60),Z6954,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨(R u29 Z1557 29),Z5247,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2454 16),(R (R Z6140 u40 40) u104 104),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3294,(R (R Z7270 u40 40) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3674,(R (R Z7711 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4703,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1869 u104 104),Z5535,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2666,(R Z6533 u98 98),Z2666,Z2666⟩⟩,⟨⟨(R Z323 u39 39),Z3883,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4835 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨Z2840,Z6768,Z2840,Z2840⟩⟩,⟨⟨(R Z511 u76 76),Z4184,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1440,Z5127,Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z5958,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7030,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4454,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1604,Z5279,Z1604,Z1604⟩,⟨(R u113 Z2506 113),(R (R Z6202 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z7346,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R (R Z7493 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4543 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6288,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3758,(R (R (R Z7747 u40 40) u98 98) u104 104),(R Z189 u76 76)⟩,⟨Z1138,Z4753,Z1138,Z1138⟩,⟨(R (R Z1972 u98 98) u104 104),Z5586,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2762,Z6586,Z2762,Z2762⟩⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,⟨Z1348,Z4874,Z1348,Z1348⟩,⟨Z2229,Z5749,Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R Z6841 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4236,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6018,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3208,Z7175,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z7581,Z35⟩,⟨(R u84 Z924 84),Z4584,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1797 103),(R (R Z5470 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),(R Z6412 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3817,Z7795,Z270⟩,⟨Z1191,Z4773,Z1191,Z1191⟩,⟨(R u103 Z2029 103),Z5636,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2782,(R (R Z6624 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,⟨Z1384,Z5062,Z1384,Z1384⟩,⟨(R u12 Z2255 12),Z5807,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2989,Z6864,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4328,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1528 93),Z5218,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6082,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3266,Z7243,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z7690 u98 98),Z88⟩,⟨Z988,(R (R Z4663 u60 60) u124 124),Z988,Z988⟩,⟨Z1833,(R (R Z5507 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z6494 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z291,Z3866,(R (R Z7812 u40 40) u104 104),Z291⟩,⟨(R u24 Z1216 24),Z4811,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2160,Z5693,Z2160,Z2160⟩,⟨Z2820,Z6704,Z2820,Z2820⟩⟩,⟨⟨Z491,Z4163,Z491,Z491⟩,⟨Z1407,Z5108,Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3041,Z6987,Z3041,Z3041⟩⟩,⟨⟨(R Z720 u80 80),Z4384,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u104 104),Z6148,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3304,Z7280,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7722,(R u65 Z126 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4710 u60 60) u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5539 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2675 u124 124),(R Z6541 u98 98),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z329,Z3979,Z329,Z329⟩,⟨Z1307,(R (R Z4846 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2204,Z5723,Z2204,Z2204⟩,⟨(R u24 Z2853 24),Z6774,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z522 12),Z4194,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5138,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7055,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4472,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u16 Z1625 16),Z5294,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2510 113),Z6220,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R (R (R Z7354 u40 40) u98 98) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R (R Z7531 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4548,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1729,Z5439,Z1729,Z1729⟩,⟨(R u49 Z2531 49),(R Z6362 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R Z7753 u98 98),(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),Z4758,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5603,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2769,(R (R Z6602 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4030,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1355,Z4888,Z1355,Z1355⟩,⟨Z2237,(R (R Z5758 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2942,(R (R Z6848 u40 40) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4243 u60 60) u124 124),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1498 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6028,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3232,Z7182,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R Z7590 u98 98),(R u1 Z41 1)⟩,⟨Z934,Z4604,Z934,Z934⟩,⟨(R u103 Z1808 103),(R (R Z5478 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),(R (R Z6420 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3825,(R (R Z7800 u40 40) u104 104),Z276⟩,⟨(R Z1196 u88 88),(R (R Z4781 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5647 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,Z6638,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5067,Z1391,Z1391⟩,⟨Z2269,Z5812,Z2269,Z2269⟩,⟨(R Z2994 u124 124),(R (R Z6893 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4350,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5226,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6106,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3273,(R Z7250 u98 98),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,Z7703,(R u1 Z92 1)⟩,⟨(R u84 Z1023 84),Z4688,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1852,Z5520,Z1852,Z1852⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6504 u40 40) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z295,Z3875,(R (R Z7817 u40 40) u104 104),Z295⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4819,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2174,(R (R Z5699 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u103 Z2827 103),Z6748,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z503,Z4172,Z503,Z503⟩,⟨Z1411,Z5114,Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,(R (R Z7009 u40 40) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4411 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1582 93),Z5262,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6164,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨(R Z3311 u124 124),Z7290,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7728,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z4716,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5568,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2714 113),(R Z6548 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3990,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1325,Z4852,Z1325,Z1325⟩,⟨Z2212,(R (R Z5735 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2867,(R (R Z6798 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z554,Z4200,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5143,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z5989 u98 98),Z2329,Z2329⟩,⟨Z3181,(R (R Z7099 u40 40) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4502 u60 60) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5303,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6244,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3375,(R (R Z7371 u40 40) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R (R Z7541 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R Z905 u20 20),Z4552,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1737,Z5452,Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R (R Z6372 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3774,(R (R Z7770 u40 40) u104 104),Z244⟩,⟨Z1146,Z4764,Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z5607,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2774,(R (R Z6608 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z4038 u60 60) u124 124),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1359,Z4896,Z1359,Z1359⟩,⟨Z2241,(R (R Z5780 u60 60) u124 124),Z2241,Z2241⟩,⟨(R Z2968 u60 60),(R (R Z6856 u40 40) u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4248,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1504 29),Z5189,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z6048,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3242,Z7210,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R (R Z7606 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R Z959 u20 20),(R (R Z4612 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1818,(R (R Z5496 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z3842,(R (R Z7804 u40 40) u104 104),Z283⟩,⟨Z1200,Z4800,Z1200,Z1200⟩,⟨Z2133,Z5654,Z2133,Z2133⟩,⟨Z2802,Z6664,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z5071,Z1395,Z1395⟩,⟨(R Z2289 u124 124),Z5816,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2998 u124 124),Z6948,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4358 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1536 93),Z5234,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6128,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3280,(R (R Z7266 u40 40) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,(R (R Z7707 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),(R (R Z4698 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5527,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6520,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z299,Z3879,Z7847,Z299⟩,⟨(R u29 Z1255 29),Z4825,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u98 98),(R (R Z5705 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2831,Z6759,Z2831,Z2831⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4179 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1416 12),Z5120,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2316 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R (R Z7013 u40 40) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4432,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1592 93),Z5266,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z6192,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3316 u124 124),(R (R Z7324 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3724,(R Z7735 u98 98),(R Z164 u20 20)⟩,⟨Z1091,(R (R Z4724 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1946 u40 40),(R (R Z5574 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,(R Z6560 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z340,Z3996,Z340,Z340⟩,⟨Z1335,Z4857,Z1335,Z1335⟩,⟨Z2217,(R (R Z5740 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2887 u104 104),(R (R Z6810 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z558,Z4212,Z558,Z558⟩,⟨(R u93 Z1486 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5996,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3196,(R (R Z7137 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4520,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5308,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6260,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3403,(R (R Z7375 u40 40) u104 104),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,Z7392,(R u1 Z4 1)⟩,⟨(R u16 (R u12 Z795 12) 16),Z4538,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5424,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6278,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3738,(R (R (R Z7744 u40 40) u98 98) u104 104),Z180⟩,⟨Z1114,Z4731,Z1114,Z1114⟩,⟨Z1960,Z5583,Z1960,Z1960⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z345 103),Z4008,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1344,Z4871,Z1344,Z1344⟩,⟨Z2223,Z5746,Z2223,Z2223⟩,⟨Z2893,Z6838,Z2893,Z2893⟩⟩,⟨⟨(R Z563 u76 76),Z4231,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1491 93),Z5163,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6008,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3205,(R (R Z7149 u40 40) u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z7547,(R u65 Z31 65)⟩,⟨(R u84 Z921 84),(R (R Z4579 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1789,(R (R Z5461 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2575,Z6394,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3799,(R (R Z7775 u40 40) u104 104),Z263⟩,⟨(R u24 Z1158 24),Z4770,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5623,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2779,(R (R Z6618 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4044,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1380,Z4903,Z1380,Z1380⟩,⟨(R u12 Z2249 12),Z5798,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2978,(R (R Z6861 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z581 12),Z4318,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1509 29),Z5211,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z6070 u40 40) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3261,Z7224,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,Z7630,(R u65 Z67 65)⟩,⟨(R u84 Z971 84),Z4620,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1827,(R (R Z5503 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z288,Z3855,(R (R Z7809 u40 40) u104 104),Z288⟩,⟨(R u24 Z1210 24),Z4808,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2157,(R (R Z5669 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2817,Z6694,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z475 12),Z4155,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1404,(R (R Z5099 u60 60) u124 124),Z1404,Z1404⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5854 u60 60) u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3023 u60 60),Z6956,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z714,Z4376,Z714,Z714⟩,⟨(R u29 Z1564 29),Z5249,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u40 40),Z6142,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3298,(R (R Z7271 u40 40) u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z7715,(R u65 Z117 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4704,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5536,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u84 Z2667 84),(R Z6536 u98 98),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z324 u39 39),Z3885,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1293 93),Z4836,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z5720,Z2197,Z2197⟩,⟨(R u24 Z2844 24),Z6770,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨(R u84 Z1441 84),Z5131,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7037,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4458 u60 60) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1606,Z5281,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z6204 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z7349,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R (R Z7514 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4544 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6350,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3759,(R Z7748 u98 98),Z194⟩,⟨Z1139,Z4754,Z1139,Z1139⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5595 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2763,Z6588,Z2763,Z2763⟩⟩,⟨⟨Z354,Z4023,Z354,Z354⟩,⟨Z1349,Z4875,Z1349,Z1349⟩,⟨Z2230,(R (R Z5750 u60 60) u124 124),Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R Z6842 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4239,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),Z5176,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6020,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,Z7177,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,Z7585,(R u1 Z36 1)⟩,⟨(R u84 Z925 84),Z4588,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u103 Z1798 103),Z5474,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z271,Z3818,(R (R Z7797 u40 40) u104 104),Z271⟩,⟨Z1192,Z4775,Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,(R (R Z6626 u40 40) u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z4123,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,Z5063,Z1385,Z1385⟩,⟨(R u12 Z2257 12),(R (R Z5808 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2990,Z6866,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z585 12),Z4332,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1529 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6084,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3267,Z7244,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7696 u98 98),(R u1 Z89 1)⟩,⟨(R u84 Z1017 84),Z4667,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z6496 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3868,(R (R Z7813 u40 40) u104 104),Z292⟩,⟨(R u24 Z1217 24),Z4812,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2162,Z5694,Z2162,Z2162⟩,⟨(R u103 Z2821 103),Z6710,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z492,Z4167,Z492,Z492⟩,⟨Z1408,Z5110,Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3042,(R (R (R Z6993 u40 40) u98 98) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R Z721 u80 80),Z4402,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1569 29),Z5258,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6154,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3305,Z7284,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,Z7724,(R u65 Z127 65)⟩,⟨Z1042,(R (R Z4711 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5541,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6542 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3980,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,Z4848,Z1321,Z1321⟩,⟨Z2207,Z5724,Z2207,Z2207⟩,⟨(R u24 Z2855 24),Z6775,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z524,Z4195,Z524,Z524⟩,⟨(R u29 Z1469 29),Z5139,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),Z5980,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R (R Z7060 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4476,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z5295 u60 60) u124 124),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7355 u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z7534,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4549,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1730,(R (R Z5440 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2532 49),Z6366,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7757 u98 98),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),Z4759,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2015 103),Z5604,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2771,(R (R Z6604 u40 40) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u16 Z364 16),Z4031,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1356,(R (R Z4891 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2238,Z5759,Z2238,Z2238⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4244 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),Z5185,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6030,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3234,Z7183,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7595 u98 98),(R u1 Z42 1)⟩,⟨Z936,Z4606,Z936,Z936⟩,⟨(R u103 Z1809 103),Z5480,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z6422,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,Z3826,(R (R Z7801 u40 40) u104 104),Z277⟩,⟨(R Z1197 u88 88),Z4782,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),Z5648,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6640,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4134,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z5068,Z1392,Z1392⟩,⟨Z2270,Z5813,Z2270,Z2270⟩,⟨(R Z2995 u124 124),Z6912,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4352,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),Z5230,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z6108,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3274,(R Z7254 u98 98),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,Z7704,(R u1 Z99 1)⟩,⟨(R u84 Z1024 84),Z4694,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1853,Z5521,Z1853,Z1853⟩,⟨(R Z2651 u20 20),Z6508,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z296,Z3876,Z7831,Z296⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4822,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2175,Z5701,Z2175,Z2175⟩,⟨Z2828,Z6753,Z2828,Z2828⟩⟩,⟨⟨Z504,Z4174,Z504,Z504⟩,⟨Z1412,Z5115,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),(R (R Z7010 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z750,Z4416,Z750,Z750⟩,⟨(R u93 Z1583 93),Z5263,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6170,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨(R Z3312 u124 124),Z7291,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7731,Z141⟩,⟨(R u93 Z1077 93),Z4719,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R (R Z5569 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z6552 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,⟨Z1327,Z4854,Z1327,Z1327⟩,⟨Z2213,Z5737,Z2213,Z2213⟩,⟨Z2868,Z6803,Z2868,Z2868⟩⟩,⟨⟨Z555,Z4202,Z555,Z555⟩,⟨(R u29 Z1483 29),Z5144,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R Z5990 u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,(R (R Z7120 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4503 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1654 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),Z6252,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R (R Z7372 u40 40) u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R (R Z7542 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),Z4556,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3793,(R (R Z7771 u40 40) u104 104),Z247⟩,⟨(R Z1147 u88 88),(R (R Z4765 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5614 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,(R (R Z6610 u40 40) u104 104),Z2775,Z2775⟩⟩,⟨⟨Z380,(R (R Z4039 u60 60) u124 124),Z380,Z380⟩,⟨Z1360,(R (R Z4898 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2242,(R (R Z5783 u60 60) u124 124),Z2242,Z2242⟩,⟨(R Z2969 u60 60),(R (R Z6857 u40 40) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4250,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1505 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2381,Z6050,Z2381,Z2381⟩,⟨Z3245,Z7212,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7607 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4614,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1820,Z5499,Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z3843,(R (R Z7805 u40 40) u104 104),Z284⟩,⟨(R u24 Z1203 24),Z4801,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨(R Z2808 u39 39),Z6668,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,⟨Z1396,Z5088,Z1396,Z1396⟩,⟨(R Z2290 u76 76),(R (R Z5840 u60 60) u124 124),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2999,Z6950,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4359 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z6132 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3284,(R (R Z7267 u40 40) u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3656,(R (R Z7708 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),(R (R Z4699 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5528,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2660,Z6524,Z2660,Z2660⟩⟩,⟨⟨Z300,Z3880,Z7849,Z300⟩,⟨(R u93 Z1281 93),Z4827,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u98 98),(R (R Z5706 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u103 Z2832 103),Z6761,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4180 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1419 12),Z5122,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2317 109),Z5871,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u124 124),(R (R Z7014 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4434,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1593 93),Z5267,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),(R Z6194 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3317,Z7328,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3729,(R Z7736 u98 98),(R u84 Z173 84)⟩,⟨Z1095,(R (R Z4726 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1947 u40 40),Z5577,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2737,(R Z6564 u98 98),Z2737,Z2737⟩⟩,⟨⟨(R u103 Z341 103),Z3999,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1336,Z4858,Z1336,Z1336⟩,⟨Z2219,Z5742,Z2219,Z2219⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6831 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z559 u76 76),Z4216,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),Z5158,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R (R Z5998 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3197,(R (R Z7145 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z791 16),Z4527,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5310 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R (R Z6262 u40 40) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3417,(R (R Z7376 u40 40) u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,Z7395,(R u1 Z8 1)⟩,⟨(R u16 (R u12 Z796 12) 16),Z4539,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6280,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3739,(R (R (R Z7745 u40 40) u98 98) u104 104),(R u84 Z183 84)⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨Z1970,(R (R Z5584 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z346 103),Z4012,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1345,Z4872,Z1345,Z1345⟩,⟨Z2224,(R (R Z5747 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u49 Z2895 49),(R Z6839 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4234,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1492 93),Z5173,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6014,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3206,(R (R Z7150 u40 40) u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7565,(R u65 Z32 65)⟩,⟨(R u84 Z922 84),(R (R Z4580 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1791 u39 39),Z5463,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6408,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z3800,Z7776,Z265⟩,⟨Z1167,Z4771,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),Z5633,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2780,(R (R Z6620 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4047,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1381,Z5059,Z1381,Z1381⟩,⟨(R u12 Z2251 12),(R (R Z5799 u60 60) u124 124),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R (R Z6862 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4326,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1510 29),Z5213,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R Z6072 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,(R (R Z7240 u40 40) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,Z7631,(R u65 Z69 65)⟩,⟨Z979,Z4652,Z979,Z979⟩,⟨Z1828,Z5505,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6446,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z289,Z3857,(R (R Z7810 u40 40) u104 104),Z289⟩,⟨(R u24 Z1211 24),Z4809,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2158,Z5674,Z2158,Z2158⟩,⟨Z2818,Z6696,Z2818,Z2818⟩⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,⟨Z1405,Z5101,Z1405,Z1405⟩,⟨(R u45 Z2298 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,(R (R Z6963 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z718 u80 80),Z4378,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z5253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2467,Z6144,Z2467,Z2467⟩,⟨Z3299,Z7273,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3677,Z7716,(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),Z4706,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨(R u84 Z2670 84),(R (R (R Z6538 u40 40) u98 98) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z325 u39 39),Z3886,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1299 93),Z4837,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z5721,Z2198,Z2198⟩,⟨(R u24 Z2847 24),(R (R Z6771 u40 40) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u12 Z518 12),Z4187,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u84 Z1444 84),(R (R Z5135 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z5966,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7045 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),Z4462,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5282 u60 60) u124 124),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2508 113),Z6210,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z7351,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z7517,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1724,Z5434,Z1724,Z1724⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R Z7749 u98 98),(R u1 Z195 1)⟩,⟨Z1140,Z4755,Z1140,Z1140⟩,⟨(R Z1974 u104 104),Z5599,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,Z6596,Z2764,Z2764⟩⟩,⟨⟨(R u24 Z356 24),Z4024,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1353,Z4885,Z1353,Z1353⟩,⟨Z2235,(R (R Z5751 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R Z6843 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4240,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1496 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6022,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,(R (R Z7180 u40 40) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,Z7586,(R u1 Z38 1)⟩,⟨Z926,Z4595,Z926,Z926⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z273,Z3823,(R (R Z7798 u40 40) u104 104),Z273⟩,⟨Z1193,Z4777,Z1193,Z1193⟩,⟨(R u109 Z2110 109),(R (R Z5644 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,(R (R Z6628 u40 40) u104 104),Z2784,Z2784⟩⟩,⟨⟨Z429,Z4124,Z429,Z429⟩,⟨Z1388,Z5064,Z1388,Z1388⟩,⟨(R u12 Z2260 12),Z5809,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2991,Z6871,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z589 12),Z4334,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1530 93),Z5220,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z6086,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3268,Z7247,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R (R Z7697 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u84 Z1018 84),(R (R Z4683 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1838,Z5516,Z1838,Z1838⟩,⟨Z2626,Z6500,Z2626,Z2626⟩⟩,⟨⟨Z293,Z3873,(R (R Z7814 u40 40) u104 104),Z293⟩,⟨(R u24 Z1221 24),Z4815,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2165,(R (R Z5695 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2822,(R (R Z6723 u40 40) u104 104),Z2822,Z2822⟩⟩,⟨⟨Z495,Z4170,Z495,Z495⟩,⟨Z1409,Z5111,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z5864,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R (R Z7001 u40 40) u104 104),Z3043,Z3043⟩⟩,⟨⟨Z722,Z4406,Z722,Z722⟩,⟨(R u93 Z1580 93),Z5259,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2484 u80 80),Z6156,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3306,Z7286,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,Z7726,(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z4712 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R (R Z5548 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z6543 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,Z3983,Z331,Z331⟩,⟨Z1322,Z4849,Z1322,Z1322⟩,⟨Z2209,Z5733,Z2209,Z2209⟩,⟨(R u24 Z2858 24),Z6777,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z550,Z4196,Z550,Z550⟩,⟨(R u29 Z1471 29),Z5141,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),Z5986,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3169,Z7064,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4479,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1639,Z5298,Z1639,Z1639⟩,⟨(R u113 Z2512 113),Z6228,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R (R Z7362 u40 40) u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R (R Z7539 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z883,Z4550,Z883,Z883⟩,⟨Z1735,Z5441,Z1735,Z1735⟩,⟨(R u113 Z2549 113),Z6368,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3769,(R Z7764 u98 98),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z4761,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z5605 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R (R Z6605 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u24 Z365 24),Z4034,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1357,Z4894,Z1357,Z1357⟩,⟨Z2239,(R (R Z5771 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2952,Z6850,Z2952,Z2952⟩⟩,⟨⟨(R u12 Z574 12),Z4246,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6038,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,Z7187,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R (R Z7597 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z4608,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1810 103),Z5490,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2590 49),Z6424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,Z3827,(R (R Z7802 u40 40) u104 104),Z281⟩,⟨(R Z1198 u88 88),Z4783,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2791,Z6656,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5069,Z1393,Z1393⟩,⟨Z2273,(R (R Z5814 u60 60) u124 124),Z2273,Z2273⟩,⟨(R Z2996 u124 124),Z6916,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4354,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5231,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6114,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3278,(R (R Z7257 u40 40) u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R Z7705 u40 40) u104 104),(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),Z4695,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨(R (R Z2652 u20 20) u60 60),Z6512,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z297,Z3877,Z7832,Z297⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z4823 u60 60) u124 124),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2178,(R (R Z5702 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u103 Z2829 103),(R (R Z6756 u40 40) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z505,Z4176,Z505,Z505⟩,⟨Z1413,Z5116,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z5868,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R (R Z7011 u40 40) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z767,Z4420,Z767,Z767⟩,⟨(R u93 Z1590 93),Z5264,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6180,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3313 u124 124),(R (R Z7312 u40 40) u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3719,(R (R (R Z7733 u40 40) u98 98) u104 104),(R u12 Z150 12)⟩,⟨(R u93 Z1082 93),(R (R Z4722 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z6554 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3992,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1330,Z4855,Z1330,Z1330⟩,⟨Z2214,Z5738,Z2214,Z2214⟩,⟨Z2871,Z6805,Z2871,Z2871⟩⟩,⟨⟨Z556,Z4210,Z556,Z556⟩,⟨(R u93 Z1484 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R Z5992 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z7126,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4504 u60 60) u124 124),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R Z1655 u80 80),Z5305,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R Z6256 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3385,(R (R Z7373 u40 40) u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R (R Z7543 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R Z907 u20 20),Z4564,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1773,Z5458,Z1773,Z1773⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3794,(R (R Z7772 u40 40) u104 104),Z256⟩,⟨Z1148,Z4766,Z1148,Z1148⟩,⟨(R u103 Z2023 103),Z5618,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2776,(R (R Z6612 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4040 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1368,Z4899,Z1368,Z1368⟩,⟨Z2243,(R (R Z5786 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z2970 u60 60),(R (R Z6858 u40 40) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4251,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1506 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R Z6062 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3246,Z7214,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R Z7608 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z967 84),Z4615,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,(R (R Z5500 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3847,(R (R Z7806 u40 40) u104 104),Z285⟩,⟨(R u24 Z1204 24),Z4802,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2150,(R (R Z5660 u60 60) u124 124),Z2150,Z2150⟩,⟨(R Z2810 u39 39),Z6680,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,⟨Z1400,Z5089,Z1400,Z1400⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5844 u60 60) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3018,(R (R Z6951 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4363,Z671,Z671⟩,⟨(R u29 Z1554 29),Z5238,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6134,Z2435,Z2435⟩,⟨Z3292,(R (R Z7268 u40 40) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R (R Z7709 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),(R (R Z4700 u60 60) u124 124),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5529 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u84 Z2661 84),Z6525,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z308,Z3881,Z308,Z308⟩,⟨(R u93 Z1286 93),Z4829,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2187 u98 98),(R (R Z5714 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u103 Z2833 103),Z6763,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z509 u76 76),Z4182,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5124 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2318 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R (R Z7015 u40 40) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z774 u80 80),Z4442,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),(R Z6196 u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3318,Z7344,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3733,(R (R (R Z7741 u40 40) u98 98) u104 104),Z174⟩,⟨(R u24 Z1107 24),(R (R Z4727 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1948 u40 40),(R (R Z5578 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2744,(R Z6568 u98 98),Z2744,Z2744⟩⟩,⟨⟨(R u103 Z342 103),Z4000,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1341,(R (R Z4865 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2220,Z5743,Z2220,Z2220⟩,⟨(R (R Z2890 u88 88) u104 104),Z6832,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z560 u76 76),Z4219,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),Z5160,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R (R Z6000 u40 40) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3198,(R (R Z7146 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z792 16),Z4534,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5311 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6264 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7378,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3458,Z7396,(R u1 Z11 1)⟩,⟨(R u16 Z797 16),(R (R Z4542 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5427,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6284,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3756,(R (R (R Z7746 u40 40) u98 98) u104 104),(R u84 Z186 84)⟩,⟨Z1131,Z4751,Z1131,Z1131⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5585 u60 60) u124 124),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2757,Z6580,Z2757,Z2757⟩⟩,⟨⟨Z347,Z4015,Z347,Z347⟩,⟨Z1347,(R (R Z4873 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2225,Z5748,Z2225,Z2225⟩,⟨(R u113 Z2921 113),(R (R (R Z6840 u40 40) u98 98) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4235,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),Z5174,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3207,(R (R Z7151 u40 40) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,(R (R Z7580 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z923 84),Z4583,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1796 103),Z5468,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),(R Z6410 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3813,Z7777,Z267⟩,⟨Z1190,Z4772,Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5635 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2781,(R (R Z6622 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4048,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1383,Z5060,Z1383,Z1383⟩,⟨Z2253,(R (R Z5804 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2982,Z6863,Z2982,Z2982⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4327,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z6078,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3264,Z7241,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3633,(R (R (R Z7689 u40 40) u98 98) u104 104),(R Z87 u98 98)⟩,⟨Z980,(R (R Z4662 u60 60) u124 124),Z980,Z980⟩,⟨Z1832,(R (R Z5506 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6448,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z290,Z3861,(R (R Z7811 u40 40) u104 104),Z290⟩,⟨(R u24 Z1215 24),(R (R Z4810 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2159,(R (R Z5677 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u103 Z2819 103),Z6698,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z484,Z4162,Z484,Z484⟩,⟨Z1406,Z5104,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,(R (R Z6984 u40 40) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z719 u80 80),Z4380,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1566 29),Z5254,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2473,Z6146,Z2473,Z2473⟩,⟨Z3300,Z7275,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7717,(R u65 Z125 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4707,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u45 Z1879 45),Z5538,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2673 84),(R (R (R Z6540 u40 40) u98 98) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z328,Z3978,Z328,Z328⟩,⟨Z1304,Z4840,Z1304,Z1304⟩,⟨Z2199,(R (R Z5722 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u24 Z2849 24),Z6772,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u12 Z519 12),Z4188,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1450 84),Z5136,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z5974,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7050,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),Z4471,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u24 Z1624 24),Z5283,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2509 113),Z6212,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,Z7352,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R (R (R Z7523 u40 40) u98 98) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4547,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,Z5436,Z1725,Z1725⟩,⟨(R u49 Z2530 49),Z6360,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R Z7750 u98 98),(R u65 Z221 65)⟩,⟨Z1141,Z4757,Z1141,Z1141⟩,⟨(R Z1975 u98 98),Z5601,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2768,Z6600,Z2768,Z2768⟩⟩,⟨⟨(R u24 Z359 24),Z4028,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1354,(R (R Z4886 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2236,Z5752,Z2236,Z2236⟩,⟨(R u113 Z2934 113),(R Z6845 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4242 u60 60) u124 124),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1497 93),Z5183,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6024,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3216,Z7181,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R (R (R Z7589 u40 40) u98 98) u104 104),(R u1 Z39 1)⟩,⟨Z927,Z4603,Z927,Z927⟩,⟨Z1800,Z5477,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R (R Z6418 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z3824,(R (R Z7799 u40 40) u104 104),Z275⟩,⟨(R Z1195 u88 88),Z4780,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z5645,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6632,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z5066,Z1389,Z1389⟩,⟨(R Z2263 u60 60),(R (R Z5811 u60 60) u124 124),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2993 u124 124),Z6877,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4336,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5224,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z6092,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3272,(R (R (R Z7249 u40 40) u98 98) u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z7698,(R u1 Z91 1)⟩,⟨(R u84 Z1019 84),(R (R Z4684 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1840 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2628,(R (R Z6502 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z294,Z3874,(R (R Z7816 u40 40) u104 104),Z294⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4817,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2166,Z5697,Z2166,Z2166⟩,⟨(R u103 Z2823 103),(R (R Z6740 u40 40) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z502,Z4171,Z502,Z502⟩,⟨Z1410,(R (R Z5112 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2308 45),Z5865,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3044,Z7004,Z3044,Z3044⟩⟩,⟨⟨Z724,(R (R Z4410 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1581 93),Z5261,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6160,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3310,Z7287,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,Z7727,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),Z4714,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5567,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2713 113),(R Z6544 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z3984,Z332,Z332⟩,⟨Z1323,Z4850,Z1323,Z1323⟩,⟨Z2211,Z5734,Z2211,Z2211⟩,⟨(R Z2861 u40 40),Z6778,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z551,Z4198,Z551,Z551⟩,⟨(R u29 Z1472 29),Z5142,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2328 109),Z5988,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3179,(R (R Z7087 u40 40) u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z785 16),Z4495,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1645,(R (R Z5300 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2513 113),Z6242,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3373,(R (R Z7370 u40 40) u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R (R Z7540 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z904 u20 20),Z4551,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1736,(R (R Z5451 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2550 113),(R (R Z6370 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R (R Z7769 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),Z4763,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),Z5606,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,(R (R Z6606 u40 40) u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4036,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1358,(R (R Z4895 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2240,(R (R Z5776 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2965,Z6851,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z575 12),Z4247,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1502 29),Z5188,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6046,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,(R (R Z7207 u40 40) u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R (R Z7605 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z958 u20 20),(R (R Z4611 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z5492,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,Z3830,(R (R Z7803 u40 40) u104 104),Z282⟩,⟨(R Z1199 u88 88),Z4799,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2796,Z6660,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5070 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2279,(R (R Z5815 u60 60) u124 124),Z2279,Z2279⟩,⟨Z2997,(R (R Z6924 u40 40) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4356,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6118,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3279,(R (R Z7265 u40 40) u104 104),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R (R Z7706 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),Z4696,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨(R (R Z2653 u20 20) u60 60),Z6518,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z298,Z3878,Z7841,Z298⟩,⟨(R u24 (R Z1227 u20 20) 24),Z4824,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R Z2183 u98 98),Z5704,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u103 Z2830 103),Z6757,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4178 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,Z5118,Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R (R Z7012 u40 40) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4427,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z6184,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3315 u124 124),Z7323,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3722,(R Z7734 u98 98),(R u12 Z159 12)⟩,⟨(R u93 Z1083 93),(R (R Z4723 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1945 u40 40),Z5571,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2731,(R Z6556 u98 98),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z336 103),Z3994,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1333,(R (R Z4856 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2215,Z5739,Z2215,Z2215⟩,⟨Z2877,Z6809,Z2877,Z2877⟩⟩,⟨⟨Z557,Z4211,Z557,Z557⟩,⟨(R u93 Z1485 93),Z5147,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z5994,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,(R (R (R Z7129 u40 40) u98 98) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4519,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5307 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6258,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3388,(R (R Z7374 u40 40) u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3503,(R (R Z7544 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨(R Z1786 u39 39),Z5459,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6386,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3795,(R (R Z7773 u40 40) u104 104),Z261⟩,⟨(R u24 Z1154 24),Z4767,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5621,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2777,(R (R Z6614 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4041,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1369,(R (R Z4901 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2244,(R (R Z5787 u60 60) u124 124),Z2244,Z2244⟩,⟨Z2971,(R (R Z6859 u40 40) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z579 12),Z4252,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1507 29),Z5208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),(R Z6064 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3258,(R (R Z7219 u40 40) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R (R Z7609 u40 40) u104 104),(R u65 Z64 65)⟩,⟨(R u84 Z968 84),Z4616,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z3850,(R (R Z7807 u40 40) u104 104),Z286⟩,⟨(R u24 Z1205 24),Z4804,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2151,Z5662,Z2151,Z2151⟩,⟨Z2815,Z6688,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z471 12),Z4148,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1401,Z5093,Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z5847 u60 60) u124 124),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3019,Z6952,Z3019,Z3019⟩⟩,⟨⟨(R u16 Z682 16),Z4364,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1555 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2451 16),(R (R Z6138 u40 40) u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3293,(R (R Z7269 u40 40) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R (R Z7710 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4702,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1868 u98 98),Z5531,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u84 Z2664 84),Z6528,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z321,Z3882,Z321,Z321⟩,⟨(R u93 Z1287 93),Z4831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u98 98),Z5718,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2835,Z6766,Z2835,Z2835⟩⟩,⟨⟨Z510,Z4183,Z510,Z510⟩,⟨(R (R Z1435 u20 20) u60 60),Z5125,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z5954,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7017,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,Z4450,Z776,Z776⟩,⟨(R u93 Z1595 93),Z5278,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z6200,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,(R (R Z7345 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3735,(R (R (R Z7742 u40 40) u98 98) u104 104),(R u84 Z177 84)⟩,⟨(R u24 Z1108 24),(R (R Z4728 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,Z5579,Z1949,Z1949⟩,⟨Z2748,(R (R Z6570 u40 40) u104 104),Z2748,Z2748⟩⟩,⟨⟨Z343,Z4006,Z343,Z343⟩,⟨Z1342,Z4866,Z1342,Z1342⟩,⟨Z2221,(R (R Z5744 u60 60) u124 124),Z2221,Z2221⟩,⟨(R (R Z2891 u88 88) u104 104),Z6834,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z561 u76 76),Z4220,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5161,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6004,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3199,(R (R Z7147 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z793 16),Z4535,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6270,Z2522,Z2522⟩,⟨Z3439,Z7379,Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36297 ok36297)
